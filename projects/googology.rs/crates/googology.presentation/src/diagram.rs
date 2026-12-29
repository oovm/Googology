//! 基于引擎已有规则的确定性图形。
//!
//! 这里的每个节点、边、标签与高亮都由一条规则事实决定：
//! 山图的列条目与父引用，或一次展开的索引与结果
//! 记录。布局是项目本地的适配器。Boost Plotter
//! 只提供图元与 SVG 写出器，它从不接触
//! 记法值。
//!
//! 山图中的高度是所声明的 BMS 列条目，而不是序数
//! 大小或增长强度的断言。缺失的规则在图上是停止
//! 标记，而不是杜撰的边。

use serde::{Deserialize, Serialize};

use plotter_scene::{
    Color, DisplayScene, NodeKind, PathData, Point, Rect, SceneNode, SemanticRole, ShapeStyle, Size, TextAnchor, TextStyle,
};

use googology_rewrite::{abyss, bms, omega_y, one_y, prss, pss, y};
use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError},
    reasoning::RuleReference,
    system::SystemId,
};

/// 构建图形时发生的失败。
///
/// 每个变体拥有自己的稳定传输代码与结构化参数；
/// 过渡性的 [`GogError`] 包装只在边界处产生。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "diagram")]
pub enum DiagramError {
    /// 该记法没有此图族可以绘制的规则。
    #[diagnostic(code = "unsupported")]
    Unsupported {
        /// 记法系统。
        system: String,
        /// 该图族所要求的内容。
        reason: String,
    },
    /// 某个图选项超出其声明范围。
    #[diagnostic(code = "invalid-option")]
    InvalidOption {
        /// 被拒绝的选项或记录字段。
        option: String,
        /// 该图所要求的内容。
        reason: String,
    },
    /// 构建图形时某项底层能力失败。
    #[diagnostic(transparent)]
    Other(GogError),
}

impl DiagramError {
    /// 构造一个图不受支持的失败。
    pub fn unsupported(system: impl Into<String>, reason: impl Into<String>) -> Self {
        Self::Unsupported { system: system.into(), reason: reason.into() }
    }

    /// 构造一个选项无效的失败。
    pub fn invalid_option(option: impl Into<String>, reason: impl Into<String>) -> Self {
        Self::InvalidOption { option: option.into(), reason: reason.into() }
    }

    /// 由过渡性 [`GogError`] 边界携带的旧代码。
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Unsupported { .. } => ErrorCode::DiagramUnsupported,
            Self::InvalidOption { .. } => ErrorCode::DiagramInvalidOption,
            Self::Other(inner) => inner.code,
        }
    }
}

impl From<DiagramError> for GogError {
    fn from(error: DiagramError) -> Self {
        if let DiagramError::Other(inner) = error {
            return inner;
        }
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

impl From<GogError> for DiagramError {
    fn from(error: GogError) -> Self {
        Self::Other(error)
    }
}

const FONT_FAMILY: &str = "ui-sans-serif, system-ui, -apple-system, Segoe UI, sans-serif";
const PAPER: Color = Color::rgb(255, 255, 255);

/// 单个山图中绘制的最大列数。
const MAX_MOUNTAIN_COLUMNS: usize = 32;
/// 单个多切片山图绘制的最大层数（避免 1-Y/ω-Y 展开层数使 SVG 过大）。
const MAX_MOUNTAIN_LAYERS: usize = 24;
/// 单个基本列图中绘制的最大取样数。
const MAX_EXPANSION_SAMPLES: u32 = 8;
/// 单个连续展开图中绘制的最大步数。
const MAX_CONTINUOUS_STEPS: u32 = 6;

/// 实际绘制的观察闭区间。
#[derive(Debug, Clone, Serialize)]
pub struct DiagramRange {
    /// 首个绘制的观察。
    pub from: u64,
    /// 最后一个绘制的观察。
    pub to: u64,
    /// 已绘制的观察数量。
    pub count: u32,
}

/// 图形在请求范围之前停止的原因。
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiagramStop {
    /// 稳定代码，例如 `rule/not-applicable` 或 `budget/exhausted`。
    pub code: String,
    /// 技术性说明。
    pub message: String,
    /// 无法绘制的观察索引。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub at_index: Option<u64>,
}

/// 一条边背后的一条展开记录。
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiagramStep {
    /// 该规则使用的观察索引。
    pub index: u64,
    /// 该步的输入文本。
    pub from: String,
    /// 结果文本，当规则展开了输入时。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<String>,
    /// 产生该结果的规则。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rule: Option<String>,
    /// `expanded`、`not-applicable` 或 `budget-exhausted`。
    pub status: String,
}

/// 选根过程中检查过的一个候选列。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlockCandidate {
    /// 候选列下标。
    pub column: usize,
    /// 该候选在活动行上的值。
    pub value: String,
    /// 是否成为最终父边（块根）；被跳过的候选为 false。
    pub accepted: bool,
    /// 候选值与目标值的大小关系；旧记录缺省为未知，不得臆断为相等。
    #[serde(default)]
    pub relation: y::CandidateRelation,
}

/// 多行展开中被升迁的一个格（坏部列与行）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiagramAscendedCell {
    /// 原始矩阵中的列下标（`root + offset`）。
    pub column: u32,
    /// 行下标。
    pub row: u32,
}

/// 一次块展开的结构化记录；图只读此记录，不再执行展开。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiagramBlock {
    /// 选出的块根（末项父列）；删尾时为空。
    #[serde(default)]
    pub root: Option<usize>,
    /// 活动行。
    #[serde(default)]
    pub active_row: Option<usize>,
    /// 坏部宽度。
    #[serde(default)]
    pub width: Option<usize>,
    /// 保留区列文本。
    #[serde(default)]
    pub good: Vec<String>,
    /// 复制的坏部列文本。
    #[serde(default)]
    pub bad: Vec<String>,
    /// 追加副本总数。
    #[serde(default)]
    pub copies: u64,
    /// 新块头列文本（0-y）。
    #[serde(default)]
    pub head: Option<String>,
    /// 被删去的末项/末列文本。
    #[serde(default)]
    pub removed: Option<String>,
    /// 按顺序追加的列。
    #[serde(default)]
    pub added: Vec<String>,
    /// 各行的升迁偏移。
    #[serde(default)]
    pub delta: Vec<String>,
    /// 规范结果。
    #[serde(default)]
    pub result: String,
    /// 选根候选链；被拒候选只作为标注，不画成父边。
    #[serde(default)]
    pub candidates: Vec<BlockCandidate>,
    /// 产生该记录的规则 id；旧记录缺省为未知，不臆断。
    #[serde(default)]
    pub rule: Option<String>,
    /// 多行展开中被升迁的格；一行展开为空。
    #[serde(default)]
    pub ascended: Vec<DiagramAscendedCell>,
}

/// 一张已渲染图形的机器可读描述。
#[derive(Debug, Clone, Serialize)]
pub struct DiagramSummary {
    /// 图族：`abyss`、`mountain`、`expansion` 或 `block`。
    pub kind: &'static str,
    /// 展开读数，当该图形是一次展开时。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mode: Option<&'static str>,
    /// 记法系统。
    pub system: String,
    /// 固定的规则集，写作 `${system}@${version}`。
    pub ruleset: String,
    /// 按传入原样保留的表面文本。
    pub input: String,
    /// 同一系统中的规范文本。
    pub normalized: String,
    /// 已绘制的节点数。
    pub nodes: usize,
    /// 已绘制的边数。
    pub edges: usize,
    /// 实际绘制的观察。
    pub drawn: DiagramRange,
    /// 请求范围是否被裁到图形的限制。
    pub truncated: bool,
    /// 图形提前停止的原因。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stop: Option<DiagramStop>,
    /// 该图形使用的规则。
    pub rules: Vec<RuleReference>,
    /// 山图的列条目，按列索引；十进制文本，避免宽值被 u32 饱和截断。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub levels: Vec<String>,
    /// 山图的父引用，按列索引。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub parents: Vec<Option<usize>>,
    /// 展开记录，当该图形是一次展开时。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<DiagramStep>,
    /// 已绘制列的完整条目，按列索引（列主序，每列自第 0 行起）。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub cells: Vec<Vec<String>>,
    /// 已绘制列各行的父地址：`parent_rows[column][row]`。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub parent_rows: Vec<Vec<Option<u32>>>,
    /// 展开记录中的活动行。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub active_row: Option<u32>,
    /// 块展开记录，当该图形是块展开图时。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub block: Option<DiagramBlock>,
    /// 深渊图的结构与当前视图，当该图形是深渊图时。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub abyss: Option<AbyssSummary>,
}

/// 已渲染的图形及其机器可读摘要。
#[derive(Debug, Clone, Serialize)]
pub struct DiagramReport {
    /// 确定性的 SVG 文档。
    pub svg: String,
    /// 该图形绘制内容的摘要。
    pub summary: DiagramSummary,
}

/// 单个深渊图绘制的最大列数；超出时直接拒绝，不静默裁剪。
const MAX_ABYSS_COLUMNS: usize = 64;
/// 深渊图正文、弱色与追踪红。
const ABYSS_INK: Color = Color::rgb(21, 25, 31);
const ABYSS_MUTED: Color = Color::rgb(106, 118, 131);
const ABYSS_RED: Color = Color::rgb(188, 53, 29);

/// 深渊图的视图。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AbyssView {
    /// 数值：0-Y 的逐层差，含末层全 1 辅助行。
    Numbers,
    /// 阶数：BMS 矩阵原序；保留末层折角位置，但不写第四个分量。
    Matrix,
    /// 原位置行：1-Y、ω-Y、PSS、PrSS 的层/切片行，缺位留空、数字直接作节点。
    Positions,
}

/// 被红色追踪的一条父关系。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AbyssTrackedLeg {
    /// 深度行号。
    pub depth: usize,
    /// 子列。
    pub child: usize,
    /// 父列。
    pub parent: usize,
    /// 数值视图中的差（若数值读数可用）。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub difference: Option<String>,
}

/// 差值端点在山脉中的稳定地址。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AbyssDifferenceEndpoint {
    /// 切片/层号。
    pub slice: usize,
    /// 切片/层内叶或单元下标。
    pub leaf: usize,
    /// 原始横向位置。
    pub position: isize,
    /// 对齐后的显示列号；端点不在显示窗口内时为空。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub column: Option<usize>,
    /// 十进制数值文本。
    pub value: String,
}

/// 一个差值单元的两个真实来源端点。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AbyssDifferenceEndpoints {
    /// 被减数（较大的一端）。
    pub minuend: AbyssDifferenceEndpoint,
    /// 减数（较小的一端）。
    pub subtrahend: AbyssDifferenceEndpoint,
}

/// 一条跨层/跨片作差来源腿：结果单元与两端。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AbyssDifferenceLeg {
    /// 结果所在深度行。
    pub depth: usize,
    /// 结果所在显示列。
    pub column: usize,
    /// 结果值。
    pub value: String,
    /// 被减数端点。
    pub minuend: AbyssDifferenceEndpoint,
    /// 减数端点。
    pub subtrahend: AbyssDifferenceEndpoint,
}

/// 深渊图中一个带原始位置的行条目。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AbyssLaneCell {
    /// 该行内的原始横向位置（0-Y/BMS 列号或 1-Y/ω-Y 的层/切片内位置）。
    pub position: isize,
    /// 对齐后的显示列号。
    pub column: usize,
    /// 十进制数值文本。
    pub value: String,
    /// 同一行内的父列显示地址；无父项或父项在显示窗口外时为空。
    pub parent: Option<usize>,
    /// 差值单元的两个真实来源端点；普通数字为空。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub difference: Option<AbyssDifferenceEndpoints>,
}

/// 深渊图中的一个层/切片行。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AbyssLaneRow {
    /// 行序号（1-Y 层号、ω-Y 切片号或 PSS 矩阵行号）。
    pub index: usize,
    /// 行种类：`layer`、`slice` 或 `row`。
    pub kind: String,
    /// 图上行标。ω-Y 使用分支坐标，index 仍是切片地址。
    pub label: String,
    /// 该行可见的数字格。
    pub cells: Vec<AbyssLaneCell>,
}

/// 稀疏位置深渊图的全部行。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AbyssLanes {
    /// 显示窗口宽度（列数）。
    pub columns: usize,
    /// 总行数（包含因显示上限未画出的行）。
    pub total_rows: usize,
    /// 是否为原位置稀疏行，而不是 0-Y/BMS 的配对矩阵。
    pub sparse: bool,
    /// 可见行。
    pub rows: Vec<AbyssLaneRow>,
}

/// 深渊图的结构化摘要。
#[derive(Debug, Clone, Serialize)]
pub struct AbyssSummary {
    /// 当前显示的视图。
    pub view: AbyssView,
    /// 规则层结构：数值行、阶数矩阵、父地址与对读可用性。
    pub structure: abyss::Abyss,
    /// 稀疏原位置行；0-Y/BMS 的配对结构为空。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lanes: Option<AbyssLanes>,
    /// 当前视图逐行的数字文本，`cells[行][列]`；矩阵视图没有辅助行。
    pub cells: Vec<Vec<String>>,
    /// 行槽数（含末层辅助槽）；矩阵视图保留同一组行槽位。
    pub row_slots: usize,
    /// 本次红色追踪的列；缺省为末列。
    pub tracked: Option<usize>,
    /// 被红色强化的父关系。
    pub tracked_legs: Vec<AbyssTrackedLeg>,
    /// 被红色强化的数字格 `(行, 列)`。
    pub tracked_cells: Vec<(usize, usize)>,
    /// 图中所有差值单元的真实两端来源腿。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub difference_legs: Vec<AbyssDifferenceLeg>,
    /// 当前视图实际绘制的数字个数。
    pub drawn_numbers: usize,
    /// 有效矩阵格数。
    pub matrix_cells: usize,
    /// 父关系（腿）总数。
    pub legs: usize,
}

/// The mathematical row and column addresses never depend on the drawing direction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayerDirection {
    /// The original word is at the top (default).
    Abyss,
    /// The original word is at the bottom.
    Mountain,
}

impl LayerDirection {
    fn kind(self) -> &'static str {
        match self {
            Self::Abyss => "abyss",
            Self::Mountain => "mountain",
        }
    }
}

/// Mirror the attachment points and the gaps, but keep the glyphs upright.
struct LayerAxis {
    direction: LayerDirection,
    height: f64,
    first: f64,
    pitch: f64,
    font: f64,
}

impl LayerAxis {
    fn project(&self, y: f64) -> f64 {
        match self.direction {
            LayerDirection::Abyss => y,
            LayerDirection::Mountain => self.height - y,
        }
    }

    fn at(&self, row: usize, offset: f64) -> f64 {
        self.project(self.first + row as f64 * self.pitch + offset)
    }

    fn baseline(&self, row: usize) -> f64 {
        // Centre the upright glyph between its reflected attachment points.
        let offset = if self.direction == LayerDirection::Mountain { self.font - 7.5 } else { 0.0 };
        self.at(row, 0.0) + offset
    }
}

/// 渲染某个记法系统的默认深渊图视图。
///
/// 0-Y 默认数值视图，BMS 默认矩阵原序；缺省不指定追踪列。
pub fn abyss(system: SystemId, term: &str) -> std::result::Result<DiagramReport, DiagramError> {
    abyss_with(system, term, None, None)
}

/// 渲染深渊图，可选指定视图与追踪列。
///
/// 同一组行列地址上的数值视图与矩阵视图共用画布、字位、折角与线段；
/// `view` 缺省时 0-Y 取数值、BMS 取矩阵。只有经核验可对读的结构才能切换视图。
pub fn abyss_with(
    system: SystemId,
    term: &str,
    view: Option<AbyssView>,
    track: Option<usize>,
) -> std::result::Result<DiagramReport, DiagramError> {
    layered(system, term, view, track, LayerDirection::Abyss)
}

/// 原词在下，按同一组坐标向上读差。
pub fn mountain(system: SystemId, term: &str) -> std::result::Result<DiagramReport, DiagramError> {
    layered(system, term, None, None, LayerDirection::Mountain)
}

/// 两个方向共用取数、父关系与追踪逻辑。
pub fn layered(
    system: SystemId,
    term: &str,
    view: Option<AbyssView>,
    track: Option<usize>,
    direction: LayerDirection,
) -> std::result::Result<DiagramReport, DiagramError> {
    match system {
        SystemId::ZeroY | SystemId::Bms => abyss_figure(system, term, view, track, direction),
        SystemId::Pss | SystemId::Prss | SystemId::OneY | SystemId::OmegaY => {
            if view.is_some() {
                return Err(DiagramError::invalid_option(
                    "view",
                    "this system has one abyss reading; switchable numbers/matrix views exist only for 0-y and bms",
                ));
            }
            match system {
                SystemId::Pss => pss_abyss(term, track, direction),
                SystemId::Prss => prss_abyss(term, track, direction),
                SystemId::OneY => one_y_abyss(term, track, direction),
                SystemId::OmegaY => omega_y_abyss(term, track, direction),
                _ => unreachable!("the outer match restricts lane systems"),
            }
        }
        other => Err(DiagramError::unsupported(
            other.as_str(),
            "this system has no abyss figure rule; only bms, pss, prss, 0-y, 1-y and w-y define one",
        )),
    }
}

fn abyss_figure(
    system: SystemId,
    term: &str,
    view: Option<AbyssView>,
    track: Option<usize>,
    direction: LayerDirection,
) -> std::result::Result<DiagramReport, DiagramError> {
    let declared_columns = split_columns(term).len();
    if declared_columns > MAX_ABYSS_COLUMNS {
        return Err(DiagramError::invalid_option(
            "columns",
            format!("the abyss figure draws at most {MAX_ABYSS_COLUMNS} columns; the term has {declared_columns}"),
        ));
    }
    let mut budget = Budget::new(1_000_000);
    let structure = abyss::from_system(system, term, &mut budget)?;
    if structure.columns > MAX_ABYSS_COLUMNS {
        return Err(DiagramError::invalid_option(
            "columns",
            format!("the abyss figure draws at most {MAX_ABYSS_COLUMNS} columns; the term has {}", structure.columns),
        ));
    }
    let view = view.unwrap_or(match system {
        SystemId::ZeroY => AbyssView::Numbers,
        _ => AbyssView::Matrix,
    });
    let ruleset_version = if system == SystemId::Bms && structure.depths >= 2 { "2" } else { "1" };
    let ruleset = format!("{}@{ruleset_version}", system.as_str());
    let rules = if system == SystemId::Bms {
        vec![
            notation_rule(&format!("bms/syntax@{ruleset_version}")),
            notation_rule(&format!("bms/fundamental-sequence@{ruleset_version}")),
            notation_rule(&format!("bms/order@{ruleset_version}")),
        ]
    }
    else {
        vec![notation_rule("0-y/syntax@1"), notation_rule("0-y/order@1")]
    };

    let columns = structure.columns;
    if columns == 0 {
        let width = 160.0;
        let height = 80.0;
        let mut scene = DisplayScene::new(Size::new(width, height));
        scene.push(background(width, height));
        let summary = DiagramSummary {
            kind: direction.kind(),
            mode: None,
            system: system.as_str().to_string(),
            ruleset,
            input: term.to_string(),
            normalized: structure.normalized.clone(),
            nodes: 0,
            edges: 0,
            drawn: DiagramRange { from: 0, to: 0, count: 0 },
            truncated: false,
            stop: None,
            rules,
            levels: Vec::new(),
            parents: Vec::new(),
            steps: Vec::new(),
            cells: Vec::new(),
            parent_rows: Vec::new(),
            active_row: None,
            block: None,
            abyss: Some(AbyssSummary {
                view,
                structure,
                lanes: None,
                cells: Vec::new(),
                row_slots: 0,
                tracked: None,
                tracked_legs: Vec::new(),
                tracked_cells: Vec::new(),
                difference_legs: Vec::new(),
                drawn_numbers: 0,
                matrix_cells: 0,
                legs: 0,
            }),
        };
        return render(scene, summary);
    }

    let active_row = if system == SystemId::Bms && structure.depths >= 2 {
        structure.levels.iter().rposition(|row| row.last().copied().unwrap_or(0) > 0).map(|row| row as u32)
    }
    else {
        None
    };
    let numbers_available = structure.values.is_some();
    let matrix_available = structure.matrix.is_some() && structure.depths > 0;
    match view {
        AbyssView::Numbers if !numbers_available => {
            return Err(DiagramError::invalid_option(
                "view",
                "this term has no verified numeric reading; its abyss figure is matrix-only",
            ));
        }
        AbyssView::Matrix if !matrix_available => {
            return Err(DiagramError::invalid_option(
                "view",
                "this term has no verified matrix reading; its abyss figure is numeric-only",
            ));
        }
        _ => {}
    }

    let tracked = match track {
        Some(column) => {
            if column >= columns {
                return Err(DiagramError::invalid_option("track", format!("track column {column} is outside 0..{columns}")));
            }
            Some(column)
        }
        None => None,
    };

    let row_slots = if structure.depths == 0 { 1 } else { structure.depths + 1 };
    let cells: Vec<Vec<String>> = match view {
        AbyssView::Numbers => structure
            .values
            .as_ref()
            .expect("the numbers view availability was checked")
            .iter()
            .map(|row| row.iter().map(|cell| cell.value.clone()).collect())
            .collect(),
        AbyssView::Matrix => structure.levels.iter().map(|row| row.iter().map(u64::to_string).collect()).collect(),
        AbyssView::Positions => unreachable!("positions view is built by the sparse row renderer"),
    };

    let mut tracked_legs = Vec::new();
    let mut tracked_cell_set = std::collections::BTreeSet::new();
    if let Some(column) = tracked {
        for depth in 0..structure.depths {
            if let Some(parent) = structure.parents[depth][column] {
                let difference = if view == AbyssView::Numbers {
                    structure.values.as_ref().and_then(|rows| rows.get(depth + 1)).map(|row| row[column].value.clone())
                }
                else {
                    None
                };
                tracked_cell_set.insert((depth, column));
                tracked_cell_set.insert((depth, parent));
                if view == AbyssView::Numbers {
                    tracked_cell_set.insert((depth + 1, column));
                }
                tracked_legs.push(AbyssTrackedLeg { depth, child: column, parent, difference });
            }
        }
    }
    let tracked_cells: Vec<(usize, usize)> = tracked_cell_set.into_iter().collect();

    // 两档版式取自 08 号样稿：八列以内字大行紧，十列以上字稍小、列距收紧而层距放宽。
    let compact = columns <= 12;
    let font = if compact { 28.0 } else { 26.0 };
    let step = if compact { 87.0 } else { 73.0 };
    let margin_left = if compact { 91.0 } else { 84.0 };
    let margin_right = 45.0;
    let top_baseline = if compact { 47.0 } else { 46.0 };
    let pitch = if compact { 98.0 } else { 118.0 };
    let bottom_pad = if compact { 28.0 } else { 29.0 };
    let label_x = if compact { 42.0 } else { 35.0 };
    let width = margin_left + (columns - 1) as f64 * step + margin_right;
    let height = top_baseline + (row_slots - 1) as f64 * pitch + bottom_pad;
    let column_x = |column: usize| margin_left + column as f64 * step;
    let axis = LayerAxis { direction, height, first: top_baseline, pitch, font };
    let baseline = |row| axis.baseline(row);
    let attach = |row| axis.at(row, 8.0);
    let elbow = |row| axis.at(row + 1, -font);

    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    if let Some(row) = active_row {
        // Mark the row in its own gutter; a corner caption can cover a cell.
        let y = baseline(row as usize);
        scene.push(line(
            "abyss-active-row",
            Point::new(label_x + 8.0, y - 19.0),
            Point::new(label_x + 8.0, y - 3.0),
            ABYSS_MUTED,
            3.0,
            None,
            SemanticRole::Label,
        ));
    }

    let line_width = if compact { 2.1 } else { 1.8 };
    let tracked_width = 3.0;
    for (depth, parents) in structure.parents.iter().take(structure.depths).enumerate() {
        for (column, parent) in parents.iter().copied().enumerate().take(columns) {
            let Some(parent) = parent
            else {
                continue;
            };
            if Some(column) == tracked {
                continue;
            }
            push_abyss_leg(&mut scene, &column_x, &attach, &elbow, depth, column, parent, ABYSS_INK, line_width);
        }
    }
    if let Some(column) = tracked {
        for (depth, parents) in structure.parents.iter().take(structure.depths).enumerate() {
            if let Some(parent) = parents.get(column).copied().flatten() {
                push_abyss_leg(&mut scene, &column_x, &attach, &elbow, depth, column, parent, ABYSS_RED, tracked_width);
            }
        }
    }

    let label_size = 18.0;
    for row in 0..row_slots {
        // 矩阵视图保留末层行槽与空深度标签，与数值视图字位一致。
        let text = if view == AbyssView::Matrix && row >= structure.depths { String::new() } else { row.to_string() };
        let mut node = label(
            &format!("abyss-depth-{row}"),
            label_x,
            baseline(row) - if compact { 4.0 } else { 3.0 },
            text,
            label_size,
            ABYSS_MUTED,
            TextAnchor::End,
            SemanticRole::Tick,
        );
        if let NodeKind::Text { style, .. } = &mut node.kind {
            style.font_weight = Some(400);
        }
        scene.push(node);
    }

    let tracked_lookup: std::collections::BTreeSet<(usize, usize)> = tracked_cells.iter().copied().collect();
    for (row, line) in cells.iter().enumerate() {
        for (column, text) in line.iter().enumerate() {
            let highlighted = tracked_lookup.contains(&(row, column));
            let auxiliary = view == AbyssView::Numbers && row == structure.depths;
            let color = if highlighted {
                ABYSS_RED
            }
            else if auxiliary {
                ABYSS_MUTED
            }
            else {
                ABYSS_INK
            };
            let mut node = label(
                &format!("abyss-cell-{row}-{column}"),
                column_x(column),
                baseline(row),
                text.clone(),
                font,
                color,
                TextAnchor::Middle,
                SemanticRole::Node,
            );
            if let NodeKind::Text { style, .. } = &mut node.kind {
                style.font_weight = Some(if highlighted { 700 } else { 400 });
            }
            scene.push(node);
        }
    }

    let drawn_numbers: usize = cells.iter().map(Vec::len).sum();
    let legs = structure.leg_count();
    let matrix_cells = structure.matrix_cell_count();
    let levels: Vec<String> = cells.first().cloned().unwrap_or_default();
    let parents: Vec<Option<usize>> = structure.parents.first().cloned().unwrap_or_default();
    let column_cells: Vec<Vec<String>> =
        (0..columns).map(|column| (0..cells.len()).map(|row| cells[row][column].clone()).collect()).collect();
    let parent_rows: Vec<Vec<Option<u32>>> = (0..columns)
        .map(|column| (0..structure.depths).map(|row| structure.parents[row][column].map(|parent| parent as u32)).collect())
        .collect();
    let summary = DiagramSummary {
        kind: direction.kind(),
        mode: None,
        system: system.as_str().to_string(),
        ruleset,
        input: term.to_string(),
        normalized: structure.normalized.clone(),
        nodes: drawn_numbers,
        edges: legs,
        drawn: DiagramRange { from: 0, to: (columns - 1) as u64, count: columns as u32 },
        truncated: false,
        stop: None,
        rules,
        levels,
        parents,
        steps: Vec::new(),
        cells: column_cells,
        parent_rows,
        active_row,
        block: None,
        abyss: Some(AbyssSummary {
            view,
            structure,
            lanes: None,
            cells,
            row_slots,
            tracked,
            tracked_legs,
            tracked_cells,
            difference_legs: Vec::new(),
            drawn_numbers,
            matrix_cells,
            legs,
        }),
    };
    render(scene, summary)
}

#[allow(clippy::too_many_arguments)]
fn push_abyss_leg(
    scene: &mut DisplayScene,
    column_x: &impl Fn(usize) -> f64,
    attach: &impl Fn(usize) -> f64,
    elbow: &impl Fn(usize) -> f64,
    depth: usize,
    child: usize,
    parent: usize,
    color: Color,
    width: f64,
) {
    let child_x = column_x(child);
    let parent_x = column_x(parent);
    let path = PathData::new()
        .move_to(Point::new(child_x, attach(depth)))
        .line_to(Point::new(child_x, elbow(depth)))
        .line_to(Point::new(parent_x, attach(depth)));
    scene.push(
        SceneNode::new(NodeKind::Path { path, style: ShapeStyle::stroked(color, width) })
            .with_id(format!("abyss-leg-{depth}-{child}"))
            .with_role(SemanticRole::Edge),
    );
}

/// 渲染已计算好的基本列取样。
///
/// 取样按记录原样绘制，每一份携带自己的观察指标；该函数从不运行展开。
pub fn samples(
    system: SystemId,
    version: &str,
    source: Option<&str>,
    samples: &[String],
    indices: &[u64],
    stop: Option<DiagramStop>,
    rules: &[String],
) -> std::result::Result<DiagramReport, DiagramError> {
    if matches!(system, SystemId::Nat | SystemId::Goodstein) {
        return Err(DiagramError::unsupported(
            system.as_str(),
            "the system has no fundamental-sequence rule, so it has no computed samples to draw",
        ));
    }
    samples_figure(system, version, source, samples, indices, stop, rules)
}

/// 由一份已记录的块展开绘制块展开图；不执行任何展开。
pub fn block(
    system: SystemId,
    version: &str,
    input: Option<&str>,
    record: &DiagramBlock,
) -> std::result::Result<DiagramReport, DiagramError> {
    if !matches!(system, SystemId::Bms | SystemId::Pss | SystemId::Prss | SystemId::ZeroY | SystemId::OneY | SystemId::OmegaY) {
        return Err(DiagramError::unsupported(
            system.as_str(),
            "the block expansion figure is declared for bms, pss, prss, 0-y, 1-y and w-y records",
        ));
    }
    block_figure(system, version, input, record)
}

/// 渲染已记录好的连续展开步。
///
/// 停止记录会变成停止标记。该函数从不运行展开。
pub fn reduction(
    system: SystemId,
    version: &str,
    source: &str,
    steps: &[DiagramStep],
) -> std::result::Result<DiagramReport, DiagramError> {
    if matches!(system, SystemId::Nat) {
        return Err(DiagramError::unsupported(
            system.as_str(),
            "the system has no expansion or step rule, so it has no continuous chain to draw",
        ));
    }
    let mode = match system {
        SystemId::Goodstein => {
            for (position, step) in steps.iter().enumerate() {
                if step.rule.as_deref() != Some("goodstein/step@1") {
                    return Err(DiagramError::invalid_option(
                        format!("steps[{position}].rule"),
                        "a Goodstein step chain must cite goodstein/step@1, not a fundamental-sequence rule",
                    ));
                }
            }
            ChainMode::Steps
        }
        SystemId::Hydra => {
            let mut has_step = false;
            let mut has_fundamental = false;
            for (position, step) in steps.iter().enumerate() {
                match step.rule.as_deref() {
                    Some("hydra/step@1") => has_step = true,
                    Some("hydra/fundamental-sequence@1") | None => has_fundamental = true,
                    Some(other) => {
                        return Err(DiagramError::invalid_option(
                            format!("steps[{position}].rule"),
                            format!("unknown Hydra chain rule `{other}`; use hydra/fundamental-sequence@1 or hydra/step@1"),
                        ));
                    }
                }
            }
            if has_step && has_fundamental {
                return Err(DiagramError::invalid_option(
                    "steps",
                    "a Hydra chain cannot mix fundamental-sequence expansion with chop steps",
                ));
            }
            if has_step { ChainMode::Steps } else { ChainMode::Continuous }
        }
        _ => ChainMode::Continuous,
    };
    match mode {
        ChainMode::Steps => validate_step_chain(system, source, steps)?,
        ChainMode::Continuous => validate_continuous_chain(source, steps)?,
    }
    chain_figure(system, version, source, steps, mode)
}

fn validate_continuous_chain(source: &str, steps: &[DiagramStep]) -> std::result::Result<(), DiagramError> {
    if steps.is_empty() {
        return Err(DiagramError::invalid_option(
            "steps",
            "a continuous expansion chain must contain at least one recorded step",
        ));
    }
    let mut previous = source;
    for (position, step) in steps.iter().enumerate() {
        if step.from != previous {
            return Err(DiagramError::invalid_option(
                format!("steps[{position}].from"),
                "the step input must continue the previous recorded term",
            ));
        }
        if step.status == "expanded" {
            let Some(result) = step.result.as_deref()
            else {
                return Err(DiagramError::invalid_option(
                    format!("steps[{position}].result"),
                    "an expanded step must carry a result",
                ));
            };
            if result.is_empty() {
                return Err(DiagramError::invalid_option(
                    format!("steps[{position}].result"),
                    "an expanded step result must not be empty",
                ));
            }
            previous = result;
        }
    }
    Ok(())
}

fn validate_step_chain(system: SystemId, source: &str, steps: &[DiagramStep]) -> std::result::Result<(), DiagramError> {
    if steps.is_empty() {
        return Err(DiagramError::invalid_option("steps", "a step chain must contain at least one recorded step"));
    }
    let expected_rule = match system {
        SystemId::Goodstein => "goodstein/step@1",
        SystemId::Hydra => "hydra/step@1",
        other => {
            return Err(DiagramError::invalid_option(
                "steps",
                format!("the `{}` system has no step-chain rule", other.as_str()),
            ));
        }
    };
    let mut previous = source;
    for (position, step) in steps.iter().enumerate() {
        let where_index = format!("steps[{position}].index");
        if step.index != position as u64 + 1 {
            return Err(DiagramError::invalid_option(
                where_index,
                format!("step indexes must be contiguous from 1; expected {}", position + 1),
            ));
        }
        let where_from = format!("steps[{position}].from");
        if step.from != previous {
            return Err(DiagramError::invalid_option(where_from, "the step input must continue the previous recorded term"));
        }
        let where_status = format!("steps[{position}].status");
        if step.status != "expanded" {
            return Err(DiagramError::invalid_option(
                where_status,
                "a step chain only accepts expanded steps; stop information belongs to the trace reason",
            ));
        }
        let Some(result) = step.result.as_deref()
        else {
            return Err(DiagramError::invalid_option(
                format!("steps[{position}].result"),
                "an expanded step must carry a result",
            ));
        };
        if result.is_empty() {
            return Err(DiagramError::invalid_option(
                format!("steps[{position}].result"),
                "an expanded step result must not be empty",
            ));
        }
        if step.rule.as_deref() != Some(expected_rule) {
            return Err(DiagramError::invalid_option(
                format!("steps[{position}].rule"),
                format!("a {} step chain must cite {expected_rule}", system.as_str()),
            ));
        }
        previous = result;
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ChainMode {
    Continuous,
    Steps,
}

impl ChainMode {
    fn as_str(self) -> &'static str {
        match self {
            Self::Continuous => "continuous",
            Self::Steps => "steps",
        }
    }

    fn edge_label(self, index: u64) -> String {
        match self {
            Self::Continuous => format!("[{index}]"),
            Self::Steps => format!("#{index}"),
        }
    }
}

fn chain_rules(system: SystemId, steps: &[DiagramStep], mode: ChainMode) -> Vec<RuleReference> {
    let mut rules = match mode {
        ChainMode::Continuous => expansion_rules(system),
        ChainMode::Steps => {
            let syntax = expansion_rules(system).into_iter().next().unwrap_or_else(|| notation_rule("unknown/syntax@1"));
            vec![syntax]
        }
    };
    if mode == ChainMode::Steps {
        let mut pushed = false;
        for step in steps {
            if let Some(rule) = step.rule.as_deref() {
                if !rules.iter().any(|reference| reference.id == rule) {
                    rules.push(notation_rule(rule));
                }
                pushed = true;
            }
        }
        let fallback = match system {
            SystemId::Goodstein => Some("goodstein/step@1"),
            SystemId::Hydra => Some("hydra/step@1"),
            _ => None,
        };
        if !pushed {
            if let Some(rule) = fallback {
                rules.push(notation_rule(rule));
            }
        }
    }
    else {
        for step in steps {
            if let Some(rule) = step.rule.as_deref() {
                if !rules.iter().any(|reference| reference.id == rule) {
                    rules.push(notation_rule(rule));
                }
            }
        }
    }
    rules
}

// -------------------------------------------------------------------------
// 山图
// -------------------------------------------------------------------------

fn pss_abyss(term: &str, track: Option<usize>, direction: LayerDirection) -> std::result::Result<DiagramReport, DiagramError> {
    let parsed = pss::parse(term).map_err(GogError::from)?;
    let normalized = parsed.display();
    let table = pss::parent_table(&parsed);
    let rows = (0..2usize)
        .map(|row| LaneRowData {
            index: row,
            coord: Vec::new(),
            kind: "row",
            cells: parsed
                .columns
                .iter()
                .enumerate()
                .map(|(column, value)| LaneCellData {
                    position: column as isize,
                    value: value[row].to_string(),
                    parent_position: table[row][column].map(|parent| parent as isize),
                    difference: None,
                })
                .collect(),
        })
        .collect();
    sparse_abyss(SparseAbyssInput {
        direction,
        foot: None,
        system: SystemId::Pss.as_str(),
        version: pss::VERSION,
        input: term.to_string(),
        normalized,
        total_rows: 2,
        rows,
        requested_track: track,
        rules: vec![notation_rule("pss/syntax@1"), notation_rule("pss/order@1")],
    })
}

fn prss_abyss(term: &str, track: Option<usize>, direction: LayerDirection) -> std::result::Result<DiagramReport, DiagramError> {
    let parsed = prss::parse(term).map_err(GogError::from)?;
    let normalized = parsed.display();
    let cells = parsed
        .entries
        .iter()
        .enumerate()
        .map(|(column, value)| LaneCellData {
            position: column as isize,
            value: value.to_string(),
            parent_position: parsed.parent(column).map(|parent| parent as isize),
            difference: None,
        })
        .collect();
    sparse_abyss(SparseAbyssInput {
        direction,
        foot: None,
        system: SystemId::Prss.as_str(),
        version: prss::VERSION,
        input: term.to_string(),
        normalized,
        total_rows: 1,
        rows: vec![LaneRowData { index: 0, coord: Vec::new(), kind: "row", cells }],
        requested_track: track,
        rules: vec![notation_rule("prss/syntax@1"), notation_rule("prss/order@1")],
    })
}

/// 稀疏原位置深渊图的一格：原始位置、数值文本与同一行内父项的原始位置。
struct LaneCellData {
    position: isize,
    value: String,
    parent_position: Option<isize>,
    difference: Option<AbyssDifferenceEndpoints>,
}

/// 稀疏原位置深渊图的一行。
struct LaneRowData {
    index: usize,
    coord: Vec<isize>,
    kind: &'static str,
    cells: Vec<LaneCellData>,
}

struct SparseAbyssInput {
    direction: LayerDirection,
    foot: Option<omega_y::OmegaYOrigin>,
    system: &'static str,
    version: &'static str,
    input: String,
    normalized: String,
    total_rows: usize,
    rows: Vec<LaneRowData>,
    requested_track: Option<usize>,
    rules: Vec<RuleReference>,
}

fn one_y_abyss(
    term: &str,
    track: Option<usize>,
    direction: LayerDirection,
) -> std::result::Result<DiagramReport, DiagramError> {
    let view = one_y::mountain_view(term).map_err(GogError::from)?;
    let rows = view
        .layers
        .iter()
        .enumerate()
        .map(|(index, layer)| LaneRowData {
            index,
            coord: Vec::new(),
            kind: "layer",
            cells: layer
                .iter()
                .map(|cell| LaneCellData {
                    position: cell.position,
                    value: cell.value.to_string(),
                    parent_position: cell.parent.map(|parent| layer[parent].position),
                    difference: cell.difference.as_ref().map(|difference| AbyssDifferenceEndpoints {
                        minuend: AbyssDifferenceEndpoint {
                            slice: difference.minuend.layer,
                            leaf: difference.minuend.cell,
                            position: difference.minuend.position,
                            column: None,
                            value: difference.minuend.value.to_string(),
                        },
                        subtrahend: AbyssDifferenceEndpoint {
                            slice: difference.subtrahend.layer,
                            leaf: difference.subtrahend.cell,
                            position: difference.subtrahend.position,
                            column: None,
                            value: difference.subtrahend.value.to_string(),
                        },
                    }),
                })
                .collect(),
        })
        .collect();
    sparse_abyss(SparseAbyssInput {
        direction,
        foot: None,
        system: SystemId::OneY.as_str(),
        version: one_y::VERSION,
        input: term.to_string(),
        normalized: view.normalized,
        total_rows: view.layers.len(),
        rows,
        requested_track: track,
        rules: vec![notation_rule("1-y/syntax@1"), notation_rule("1-y/order@1")],
    })
}

/// Read the nested branch address, never the DFS index. Coordinate 0 is
/// horizontal. Incrementing dimension d resets the lower digits and adds
/// ω^(d−1). The picture starts at 1: 1 + ω = ω, not ω + 1.
fn omega_row_label(coord: &[isize]) -> String {
    let units = coord.get(1).copied().unwrap_or(0);
    let mut terms = Vec::new();
    for (dimension, &count) in coord.iter().enumerate().skip(2).rev() {
        if count == 0 {
            continue;
        }
        let mut term = String::from("ω");
        if dimension > 2 {
            for digit in (dimension - 1).to_string().bytes() {
                term.push(['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'][(digit - b'0') as usize]);
            }
        }
        if count != 1 {
            term.push('×');
            term.push_str(&count.to_string());
        }
        terms.push(term);
    }
    if terms.is_empty() {
        return (units + 1).to_string();
    }
    if units > 0 {
        terms.push(units.to_string());
    }
    terms.join("+")
}

fn omega_y_abyss(
    term: &str,
    track: Option<usize>,
    direction: LayerDirection,
) -> std::result::Result<DiagramReport, DiagramError> {
    let view = omega_y::mountain_view(term).map_err(GogError::from)?;
    let foot = view.bad_root;
    let rows = view
        .slices
        .iter()
        .enumerate()
        .map(|(index, slice)| LaneRowData {
            index,
            coord: slice.coord.clone(),
            kind: "slice",
            cells: slice
                .leaves
                .iter()
                .map(|leaf| LaneCellData {
                    position: leaf.position,
                    value: leaf.value.to_string(),
                    parent_position: leaf.parent.map(|parent| slice.leaves[parent].position),
                    difference: leaf.difference.as_ref().map(|difference| AbyssDifferenceEndpoints {
                        minuend: AbyssDifferenceEndpoint {
                            slice: difference.minuend.slice,
                            leaf: difference.minuend.leaf,
                            position: difference.minuend.position,
                            column: None,
                            value: difference.minuend.value.to_string(),
                        },
                        subtrahend: AbyssDifferenceEndpoint {
                            slice: difference.subtrahend.slice,
                            leaf: difference.subtrahend.leaf,
                            position: difference.subtrahend.position,
                            column: None,
                            value: difference.subtrahend.value.to_string(),
                        },
                    }),
                })
                .collect(),
        })
        .collect();
    sparse_abyss(SparseAbyssInput {
        direction,
        foot,
        system: SystemId::OmegaY.as_str(),
        version: omega_y::VERSION,
        input: term.to_string(),
        normalized: view.normalized,
        total_rows: view.slices.len(),
        rows,
        requested_track: track,
        rules: vec![notation_rule("w-y/syntax@1"), notation_rule("w-y/order@1")],
    })
}

// Each coloured band starts on a row containing the foot of the final
// column's highest difference. The band includes the foot and its same-row
// descendants. A higher row with no foot continues along the minuend legs.
// This is a reading aid, not a classification of the ordinal of the word.
const OMEGA_BANDS: [Color; 6] = [
    Color::rgb(105, 51, 162),
    Color::rgb(0, 121, 174),
    Color::rgb(8, 120, 71),
    Color::rgb(83, 126, 20),
    Color::rgb(176, 100, 6),
    Color::rgb(180, 38, 40),
];

fn omega_bands(lanes: &AbyssLanes, foot: &omega_y::OmegaYOrigin) -> Vec<Vec<Option<Color>>> {
    let mut bands = vec![vec![None; lanes.columns]; lanes.rows.len()];
    let mut next = 0;
    for (row, lane) in lanes.rows.iter().enumerate().take(foot.slice + 1) {
        if let Some(root) = lane.cells.iter().find(|cell| cell.position == foot.position) {
            let color = OMEGA_BANDS[next % OMEGA_BANDS.len()];
            next += 1;
            for cell in &lane.cells {
                if cell.column == root.column || cell.parent.is_some_and(|p| bands[row][p].is_some()) {
                    bands[row][cell.column] = Some(color);
                }
            }
        }
        else {
            for cell in &lane.cells {
                if let Some(diff) = &cell.difference {
                    let source = &diff.minuend;
                    bands[row][cell.column] = source.column.and_then(|column| bands[source.slice][column]);
                }
            }
        }
    }
    bands
}

/// Y 系列用真实差值两端连线；没有差分的 PSS、PrSS 单独画同层父边。
fn sparse_abyss(input: SparseAbyssInput) -> std::result::Result<DiagramReport, DiagramError> {
    let SparseAbyssInput {
        direction,
        foot,
        system,
        version,
        input: term,
        normalized,
        total_rows,
        rows,
        requested_track,
        rules,
    } = input;
    let visible_rows = rows.len().min(MAX_MOUNTAIN_LAYERS);
    let row_truncated = total_rows > visible_rows;
    let rows = &rows[..visible_rows];
    let min_position = rows.iter().flat_map(|row| row.cells.iter().map(|cell| cell.position)).min().unwrap_or(0);
    let max_position = rows.iter().flat_map(|row| row.cells.iter().map(|cell| cell.position)).max().unwrap_or(0);
    let span = (max_position as i128 - min_position as i128 + 1).max(1) as usize;
    let drawn_columns = span.min(MAX_MOUNTAIN_COLUMNS);
    let column_truncated = span > drawn_columns;
    let truncated = column_truncated || row_truncated;
    let column_of = |position: isize| -> Option<usize> {
        let delta = position as i128 - min_position as i128;
        if delta < 0 || delta >= drawn_columns as i128 { None } else { Some(delta as usize) }
    };
    let tracked = match requested_track {
        Some(column) if column >= span => {
            return Err(DiagramError::invalid_option("track", format!("track column {column} is outside 0..{span}")));
        }
        Some(column) if column >= drawn_columns => {
            return Err(DiagramError::invalid_option(
                "track",
                format!("track column {column} is outside the displayed range 0..{drawn_columns}"),
            ));
        }
        Some(column) => Some(column),
        None => None,
    };

    let show_parents = matches!(system, "prss" | "pss");
    let mut lanes = AbyssLanes { columns: drawn_columns, total_rows, sparse: true, rows: Vec::with_capacity(visible_rows) };
    let mut dense_cells = vec![vec![String::new(); drawn_columns]; visible_rows];
    let mut visible_parents: Vec<Vec<Option<usize>>> = vec![vec![None; drawn_columns]; visible_rows];
    let mut tracked_legs = Vec::new();
    let mut difference_legs = Vec::new();
    let mut tracked_cell_set = std::collections::BTreeSet::new();
    let mut nodes = 0usize;
    let mut edges = 0usize;
    let endpoint_column =
        |slice: usize, position: isize| -> Option<usize> { if slice < visible_rows { column_of(position) } else { None } };
    for (visible_row, row) in rows.iter().enumerate() {
        let mut cells = Vec::new();
        for cell in &row.cells {
            let Some(column) = column_of(cell.position)
            else {
                continue;
            };
            let parent = cell.parent_position.and_then(column_of).filter(|parent| *parent < column);
            dense_cells[visible_row][column] = cell.value.clone();
            visible_parents[visible_row][column] = parent;
            nodes += 1;
            if let Some(parent) = parent {
                edges += 1;
                if Some(column) == tracked {
                    tracked_cell_set.insert((visible_row, column));
                    tracked_cell_set.insert((visible_row, parent));
                    tracked_legs.push(AbyssTrackedLeg { depth: row.index, child: column, parent, difference: None });
                }
            }
            let difference = cell.difference.as_ref().map(|difference| {
                let resolve = |endpoint: &AbyssDifferenceEndpoint| AbyssDifferenceEndpoint {
                    column: endpoint_column(endpoint.slice, endpoint.position),
                    ..endpoint.clone()
                };
                AbyssDifferenceEndpoints { minuend: resolve(&difference.minuend), subtrahend: resolve(&difference.subtrahend) }
            });
            if let Some(difference) = &difference {
                difference_legs.push(AbyssDifferenceLeg {
                    depth: visible_row,
                    column,
                    value: cell.value.clone(),
                    minuend: difference.minuend.clone(),
                    subtrahend: difference.subtrahend.clone(),
                });
            }
            cells.push(AbyssLaneCell { position: cell.position, column, value: cell.value.clone(), parent, difference });
        }
        let label = if system == "w-y" { omega_row_label(&row.coord) } else { row.index.to_string() };
        lanes.rows.push(AbyssLaneRow { index: row.index, kind: row.kind.to_string(), label, cells });
    }
    // A 1-Y result can be one position left of the minuend. Track the actual
    // input column and both sources, never a coincident result in that column.
    let follows = |leg: &AbyssDifferenceLeg| tracked.is_some() && leg.minuend.column == tracked;
    for leg in difference_legs.iter().filter(|leg| follows(leg)) {
        tracked_cell_set.insert((leg.depth, leg.column));
        for source in [&leg.minuend, &leg.subtrahend] {
            if let Some(column) = source.column {
                tracked_cell_set.insert((source.slice, column));
            }
        }
    }
    let tracked_cells: Vec<(usize, usize)> = tracked_cell_set.into_iter().collect();
    let edge_levels: Vec<std::collections::BTreeMap<usize, usize>> = lanes
        .rows
        .iter()
        .map(|lane| {
            if !show_parents {
                return std::collections::BTreeMap::new();
            }
            let mut edges: Vec<(usize, usize)> =
                lane.cells.iter().filter_map(|cell| cell.parent.map(|parent| (cell.column, parent))).collect();
            edges.sort_by_key(|&(child, parent)| {
                let (start, end) = (child.min(parent), child.max(parent));
                (std::cmp::Reverse(end - start), start, end, child)
            });
            let mut rails: Vec<Vec<(usize, usize)>> = Vec::new();
            let mut levels = std::collections::BTreeMap::new();
            for (child, parent) in edges {
                let (start, end) = (child.min(parent), child.max(parent));
                let level = (0..=rails.len())
                    .find(|&level| {
                        level == rails.len()
                            || rails[level].iter().all(|&(used_start, used_end)| end < used_start || start > used_end)
                    })
                    .expect("an empty new level is always available");
                if level == rails.len() {
                    rails.push(Vec::new());
                }
                rails[level].push((start, end));
                levels.insert(child, level);
            }
            levels
        })
        .collect();

    let omega = system == "w-y";
    let bands = foot.as_ref().map(|root| omega_bands(&lanes, root));
    let band = |row: usize, col: usize| bands.as_ref().and_then(|b| b[row][col]);
    let boundary = |row: usize| {
        let coord = &rows[row].coord;
        coord.len() > 2 && coord[1] == 0 && coord[2..].iter().any(|&digit| digit != 0)
    };
    let compact = drawn_columns <= 12;
    let (font, base_step, base_pitch): (f64, f64, f64) = match (compact, omega) {
        (true, true) => (29.0, 105.0, 100.0),
        (true, false) => (28.0, 87.0, 98.0),
        (false, _) => (26.0, 73.0, 118.0),
    };
    let label_size = if omega { 23.0 } else { 18.0 };
    let bold_width = 1.08;
    let widest_number = lanes
        .rows
        .iter()
        .flat_map(|lane| lane.cells.iter().map(|cell| text_width(&cell.value, font) * bold_width))
        .fold(0.0f64, f64::max);
    let widest_label = lanes.rows.iter().map(|lane| text_width(&lane.label, label_size) * bold_width).fold(0.0f64, f64::max);
    let step = base_step.max(widest_number + 24.0);
    let label_x = 16.0 + widest_label;
    let margin_left = label_x + 22.0 + widest_number / 2.0;
    let margin_right = widest_number / 2.0 + 24.0;
    let top_baseline = if compact { 47.0 } else { 46.0 };
    let deepest_rail = edge_levels.iter().flat_map(|levels| levels.values().copied()).max().unwrap_or(0);
    let pitch = base_pitch.max(56.0 + deepest_rail as f64 * 10.0 + 22.0);
    let bottom_pad: f64 = (19.0 + deepest_rail as f64 * 10.0 + 14.0).max(if compact { 28.0 } else { 29.0 });
    let width = margin_left + drawn_columns.saturating_sub(1) as f64 * step + margin_right;
    let height = top_baseline + visible_rows.saturating_sub(1) as f64 * pitch + bottom_pad;
    let column_x = |column: usize| margin_left + column as f64 * step;
    let axis = LayerAxis { direction, height, first: top_baseline, pitch, font };
    let baseline = |row| axis.baseline(row);
    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    for row in (1..visible_rows).filter(|&row| boundary(row)) {
        let y = axis.at(row, -(pitch + font - 8.0) / 2.0);
        scene.push(line(
            &format!("abyss-boundary-{row}"),
            Point::new(18.0, y),
            Point::new(width - 18.0, y),
            Color::rgb(162, 213, 233),
            1.6,
            None,
            SemanticRole::Background,
        ));
    }
    let line_width = if omega {
        2.45
    }
    else if compact {
        2.1
    }
    else {
        1.8
    };
    let tracked_width = 3.0;
    // Draw the selected pair last, including its shared vertical stem.
    for highlight in [false, true] {
        let (color, stroke) = if highlight { (ABYSS_RED, tracked_width) } else { (ABYSS_INK, line_width) };
        for (row, levels) in edge_levels.iter().enumerate() {
            for (&child, &level) in levels {
                if (Some(child) == tracked) == highlight {
                    let parent = visible_parents[row][child].expect("each rail has a parent");
                    push_sparse_abyss_edge(&mut scene, &column_x, &axis, row, child, parent, level, color, stroke);
                }
            }
        }
        for leg in difference_legs.iter().filter(|leg| follows(leg) == highlight) {
            // Keep the diagonal in the gap next to the result, even across slices.
            // New ordinal groups can leave the coloured branch at a limit.
            let color = if highlight || (boundary(leg.depth) && band(leg.depth, leg.column).is_none()) {
                color
            }
            else {
                leg.minuend.column.and_then(|c| band(leg.minuend.slice, c)).unwrap_or(color)
            };
            let tip = Point::new(column_x(leg.column), axis.at(leg.depth, -font));
            for (side, source) in [("minuend", &leg.minuend), ("subtrahend", &leg.subtrahend)] {
                let Some(column) = source.column
                else {
                    continue;
                };
                let x = column_x(column);
                let mut path = PathData::new().move_to(Point::new(x, axis.at(source.slice, 8.0)));
                if source.slice + 1 < leg.depth && column != leg.column {
                    path = path.line_to(Point::new(x, axis.at(leg.depth - 1, 8.0)));
                }
                scene.push(
                    SceneNode::new(NodeKind::Path { path: path.line_to(tip), style: ShapeStyle::stroked(color, stroke) })
                        .with_id(format!("abyss-difference-{}-{}-{side}", leg.depth, leg.column))
                        .with_role(SemanticRole::Edge),
                );
            }
        }
    }
    for (row, lane) in lanes.rows.iter().enumerate() {
        let mut node = label(
            &format!("abyss-depth-{row}"),
            label_x,
            baseline(row) - if compact { 4.0 } else { 3.0 },
            &lane.label,
            label_size,
            if omega { ABYSS_INK } else { ABYSS_MUTED },
            TextAnchor::End,
            SemanticRole::Tick,
        );
        if let NodeKind::Text { style, .. } = &mut node.kind {
            style.font_weight = Some(700);
        }
        scene.push(node);
    }
    let tracked_lookup: std::collections::BTreeSet<(usize, usize)> = tracked_cells.iter().copied().collect();
    for (row, lane) in lanes.rows.iter().enumerate() {
        for cell in &lane.cells {
            let highlighted = tracked_lookup.contains(&(row, cell.column));
            let color = if highlighted { ABYSS_RED } else { band(row, cell.column).unwrap_or(ABYSS_INK) };
            let mut node = label(
                &format!("abyss-cell-{row}-{}", cell.column),
                column_x(cell.column),
                baseline(row),
                cell.value.clone(),
                font,
                color,
                TextAnchor::Middle,
                SemanticRole::Node,
            );
            if let NodeKind::Text { style, .. } = &mut node.kind {
                style.font_weight = Some(if highlighted { 700 } else { 400 });
            }
            scene.push(node);
        }
    }
    if truncated {
        scene.push(label(
            "abyss-truncated",
            width - 18.0,
            if direction == LayerDirection::Abyss { 13.0 } else { height - 4.0 },
            "truncated",
            11.0,
            ABYSS_MUTED,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let first_row = lanes.rows.first();
    let levels: Vec<String> = (0..drawn_columns)
        .map(|column| if first_row.is_some() { dense_cells[0][column].clone() } else { String::new() })
        .collect();
    let parents: Vec<Option<usize>> = first_row
        .map(|row| {
            (0..drawn_columns)
                .map(|column| row.cells.iter().find(|cell| cell.column == column).and_then(|cell| cell.parent))
                .collect()
        })
        .unwrap_or_else(|| vec![None; drawn_columns]);
    let column_cells: Vec<Vec<String>> =
        (0..drawn_columns).map(|column| (0..visible_rows).map(|row| dense_cells[row][column].clone()).collect()).collect();
    let parent_rows: Vec<Vec<Option<u32>>> = (0..drawn_columns)
        .map(|column| (0..visible_rows).map(|row| visible_parents[row][column].map(|parent| parent as u32)).collect())
        .collect();
    let structure = abyss::Abyss {
        system: system.to_string(),
        term: term.clone(),
        normalized: normalized.clone(),
        columns: drawn_columns,
        depths: visible_rows,
        values: None,
        levels: Vec::new(),
        parents: visible_parents,
        matrix: None,
        pairable: false,
        pair_block: Some(
            "this system has one abyss reading; only 0-y and bms have switchable numbers and matrix views".to_string(),
        ),
    };
    let mut stop_message = Vec::new();
    if column_truncated {
        stop_message.push(format!("{span} columns exist and the figure draws the first {drawn_columns}"));
    }
    if row_truncated {
        stop_message.push(format!("{total_rows} rows exist and the figure draws the first {visible_rows}"));
    }
    let stop = truncated.then(|| DiagramStop {
        code: "diagram/truncated".to_string(),
        message: stop_message.join("; "),
        at_index: Some(if column_truncated { drawn_columns as u64 } else { visible_rows as u64 }),
    });
    let summary = DiagramSummary {
        kind: direction.kind(),
        mode: None,
        system: system.to_string(),
        ruleset: format!("{system}@{version}"),
        input: term,
        normalized,
        nodes,
        edges,
        drawn: DiagramRange { from: 0, to: drawn_columns.saturating_sub(1) as u64, count: drawn_columns as u32 },
        truncated,
        stop,
        rules,
        levels,
        parents,
        steps: Vec::new(),
        cells: column_cells,
        parent_rows,
        active_row: None,
        block: None,
        abyss: Some(AbyssSummary {
            view: AbyssView::Positions,
            structure,
            lanes: Some(lanes),
            cells: dense_cells,
            row_slots: visible_rows,
            tracked,
            tracked_legs,
            tracked_cells,
            difference_legs,
            drawn_numbers: nodes,
            matrix_cells: 0,
            legs: edges,
        }),
    };
    render(scene, summary)
}

#[allow(clippy::too_many_arguments)]
fn push_sparse_abyss_edge(
    scene: &mut DisplayScene,
    column_x: &impl Fn(usize) -> f64,
    axis: &LayerAxis,
    row: usize,
    child: usize,
    parent: usize,
    level: usize,
    color: Color,
    width: f64,
) {
    let child_x = column_x(child);
    let parent_x = column_x(parent);
    let attach = axis.at(row, 9.0);
    let rail = axis.at(row, 19.0 + level as f64 * 10.0);
    let path = PathData::new()
        .move_to(Point::new(child_x, attach))
        .line_to(Point::new(child_x, rail))
        .line_to(Point::new(parent_x, rail))
        .line_to(Point::new(parent_x, attach));
    scene.push(
        SceneNode::new(NodeKind::Path { path, style: ShapeStyle::stroked(color, width) })
            .with_id(format!("abyss-leg-{row}-{child}"))
            .with_role(SemanticRole::Edge),
    );
}

// -------------------------------------------------------------------------
// 块展开图（只读记录，不执行展开）
// -------------------------------------------------------------------------

fn parse_tuple_components(token: &str) -> Option<Vec<String>> {
    let trimmed = token.trim();
    let inner = trimmed.strip_prefix('(')?.strip_suffix(')')?;
    if inner.trim().is_empty() {
        return Some(Vec::new());
    }
    Some(inner.split(',').map(|part| part.trim().to_string()).collect())
}

// A 0-Y tape column lists its read-back values top first. The empty
// column denotes the implicit unit. This is a projection, not a new step.
fn zero_y_digit(column: &str) -> std::result::Result<String, DiagramError> {
    let invalid = || DiagramError::invalid_option("record", "invalid 0-y tape column");
    let digits = parse_tuple_components(column).ok_or_else(invalid)?;
    if digits.iter().any(|digit| !matches!(digit.parse::<u64>(), Ok(1..))) {
        return Err(invalid());
    }
    Ok(digits.into_iter().next().unwrap_or_else(|| "1".into()))
}

struct BlockRows {
    original: Vec<String>,
    start: usize,
    width: usize,
    generated: Vec<String>,
    pending: Option<String>,
}

fn y_block_rows(
    system: SystemId,
    input: Option<&str>,
    record: &DiagramBlock,
    output: &[String],
) -> std::result::Result<BlockRows, DiagramError> {
    let invalid = |reason| DiagramError::invalid_option("record", reason);
    let source = input.ok_or_else(|| invalid("a Y block requires the original word"))?;
    let original = split_columns(source);
    let start = original.len().checked_sub(1).ok_or_else(|| invalid("missing Y input tail"))?;
    let kept = &original[..start];
    let result = if record.result == "0" { &[][..] } else { output };
    let generated = result.strip_prefix(kept).ok_or_else(|| invalid("the Y result contradicts the retained input"))?;
    let width = record.width.ok_or_else(|| invalid("missing Y block width"))?;
    if (width as u128) * u128::from(record.copies) != generated.len() as u128 {
        return Err(invalid("the Y width and copy count contradict the output length"));
    }
    let pending = if system == SystemId::ZeroY && record.copies > 0 {
        // Only the LAST round is split into good, bad, head and added.
        // Its good part can already include earlier generated rounds.
        let head = record.head.as_ref().ok_or_else(|| invalid("missing 0-y head"))?;
        if record.good.is_empty()
            || record.root != Some(record.good.len() - 1)
            || width != record.bad.len() + 1
            || width != record.added.len() + 1
        {
            return Err(invalid("the 0-y root or last-round width contradicts the tape"));
        }
        let tape = record.good.iter().chain(&record.bad).chain([head]).chain(&record.added);
        let values = tape.map(|col| zero_y_digit(col)).collect::<std::result::Result<Vec<_>, _>>()?;
        if values != result {
            return Err(invalid("the 0-y tape contradicts its result"));
        }
        Some(zero_y_digit(record.removed.as_deref().ok_or_else(|| invalid("missing pending 0-y tail"))?)?)
    }
    else {
        if record.head.is_some()
            || record.removed.as_ref() != original.last()
            || width != record.bad.len()
            || record.root != (width > 0).then_some(record.good.len())
            || record.good.iter().chain(&record.bad).ne(kept)
            || record.added != generated
            || (width == 0 && record.copies != 0)
        {
            return Err(invalid("the Y block contradicts its input, generated columns or removed tail"));
        }
        None
    };
    Ok(BlockRows { original, start, width, generated: generated.to_vec(), pending })
}

fn block_figure(
    system: SystemId,
    version: &str,
    input: Option<&str>,
    record: &DiagramBlock,
) -> std::result::Result<DiagramReport, DiagramError> {
    let label_text = input.unwrap_or("").to_string();
    let normalized = record.result.clone();
    let matrix_system = matches!(system, SystemId::Bms | SystemId::Pss);
    if let Some(rule) = &record.rule {
        if !sampling_rule_allowed(system, rule) {
            return Err(DiagramError::invalid_option("record.rule", "the block rule belongs to another system or version"));
        }
    }

    let final_tokens = split_columns(&normalized);
    let y_word = matches!(system, SystemId::ZeroY | SystemId::OneY | SystemId::OmegaY);
    let good_len = record.good.len();
    let bad_len = record.bad.len();
    let BlockRows { original, start, width: copy_width, generated, pending } = if y_word {
        y_block_rows(system, input, record, &final_tokens)?
    }
    else {
        let mut original: Vec<String> = record.good.iter().chain(&record.bad).cloned().collect();
        if let Some(text) = input {
            let supplied = split_columns(text);
            if supplied.len() != original.len() + 1
                || !supplied.starts_with(&original)
                || record.removed.as_ref().is_some_and(|removed| Some(removed) != supplied.last())
            {
                return Err(DiagramError::invalid_option("input", "the block split contradicts its original term"));
            }
            original = supplied;
        }
        else if let Some(removed) = &record.removed {
            original.push(removed.clone());
        }
        if !record.added.is_empty() || record.copies == 0 {
            let copied = record.good.iter().chain(&record.added);
            let valid = if system == SystemId::Bms {
                let height = original.first().and_then(|col| parse_tuple_components(col)).map_or(0, |rows| rows.len());
                let parts = copied.map(|col| parse_tuple_components(col)).collect::<Option<Vec<_>>>();
                parts.is_some_and(|columns| {
                    let retained =
                        columns.iter().filter_map(|col| col.iter().rposition(|v| v != "0")).max().map_or(0, |r| r + 1);
                    columns.len() == final_tokens.len()
                        && columns.iter().zip(&final_tokens).all(|(col, result)| {
                            col.len() == height && retained <= height && format!("({})", col[..retained].join(",")) == *result
                        })
                })
            }
            else if record.result == "0" {
                record.good.is_empty() && record.added.is_empty()
            }
            else {
                copied.eq(&final_tokens)
            };
            if !valid || bad_len as u128 * u128::from(record.copies) != record.added.len() as u128 {
                return Err(DiagramError::invalid_option("record", "the copies contradict the recorded result"));
            }
        }
        BlockRows { original, start: good_len, width: bad_len.max(1), generated: record.added.clone(), pending: None }
    };
    let max_columns = 16usize;
    let pending_column = start + generated.len();
    let total_columns = original.len().max(pending_column + usize::from(pending.is_some())).max(final_tokens.len());
    let display_columns = total_columns.clamp(1, max_columns);
    let truncated = total_columns > display_columns;
    let missing_added = generated.is_empty() && record.copies > 0;
    let input_shown = &original[..original.len().min(display_columns)];
    let copy_shown = &generated[..generated.len().min(display_columns.saturating_sub(start))];
    let output_shown = &final_tokens[..final_tokens.len().min(display_columns)];

    let component_rows = |token: &str| -> Vec<String> {
        if matrix_system {
            parse_tuple_components(token).filter(|rows| !rows.is_empty()).unwrap_or_else(|| vec![token.to_string()])
        }
        else {
            vec![token.to_string()]
        }
    };
    let matrix_height = if matrix_system {
        input_shown
            .iter()
            .chain(copy_shown.iter())
            .chain(output_shown.iter())
            .map(|token| component_rows(token).len())
            .max()
            .unwrap_or(1)
            .max(1)
    }
    else {
        1
    };

    let size = 22.0;
    let delta_size = 15.0;
    let line_height = 30.0;
    let row_pad_top = 36.0;
    let tape_height = row_pad_top + matrix_height as f64 * line_height + 10.0;
    let has_copy = !generated.is_empty() || missing_added;
    let top_margin = 4.0;
    let row_top = [top_margin, top_margin + tape_height, top_margin + if has_copy { 2.0 } else { 1.0 } * tape_height];
    let atomic_y = |tape: usize| row_top[tape] + row_pad_top + matrix_height.saturating_sub(1) as f64 * line_height / 2.0;
    // Reserve space on the right of the actual cell, including long deltas.
    let mut deltas = Vec::new();
    let mut inset = vec![0.0f64; display_columns];
    if matrix_system {
        for (offset, token) in copy_shown.iter().enumerate().skip(copy_width) {
            let column = start + offset;
            let Some(template) = record.bad.get(offset % copy_width).and_then(|value| parse_tuple_components(value))
            else {
                continue;
            };
            let Some(actual) = parse_tuple_components(token)
            else {
                continue;
            };
            for (row, (before, after)) in template.iter().zip(&actual).enumerate() {
                let (Ok(a), Ok(b)) = (before.parse::<i64>(), after.parse::<i64>())
                else {
                    continue;
                };
                let change = i128::from(b) - i128::from(a);
                if change != 0 {
                    let text = format!("{change:+}");
                    let dx = text_width(after, size) * 0.54 + 4.0;
                    inset[column] = inset[column].max(dx + text_width(&text, delta_size) * 1.12 + 7.0);
                    deltas.push((column, row, text, dx));
                }
            }
        }
    }
    let column_width = (0..display_columns)
        .map(|column| {
            let mut widest = (if matrix_system { 76.0f64 } else { 60.0f64 }).max(2.0 * inset[column]);
            let mut consider = |token: &str| {
                let rows = component_rows(token);
                let inside = rows.iter().map(|part| text_width(part, size)).fold(0.0f64, f64::max);
                widest = widest.max(inside * 1.08 + 26.0);
            };
            if let Some(token) = input_shown.get(column) {
                consider(token);
            }
            if column == pending_column {
                if let Some(token) = &pending {
                    consider(token);
                }
            }
            if column >= start {
                if let Some(token) = copy_shown.get(column - start) {
                    consider(token);
                }
            }
            if let Some(token) = output_shown.get(column) {
                consider(token);
            }
            widest
        })
        .collect::<Vec<_>>();
    let left = 80.0;
    let right = 12.0;
    let width = left + column_width.iter().sum::<f64>() + right;
    let height = row_top[2] + row_pad_top + matrix_height.saturating_sub(1) as f64 * line_height + 22.0;
    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    for (row, name) in ["input", "copy", "output"].iter().enumerate() {
        if row != 1 || has_copy {
            scene.push(label(
                &format!("block-row-{row}"),
                16.0,
                atomic_y(row) - 2.0,
                *name,
                16.0,
                ABYSS_MUTED,
                TextAnchor::Start,
                SemanticRole::Tick,
            ));
        }
    }
    let column_x = |column: usize| left + column_width[..column].iter().sum::<f64>() + column_width[column] / 2.0;
    let cell_y = |tape: usize, row: usize| row_top[tape] + row_pad_top + row as f64 * line_height;

    let mut drawn = 0usize;
    for (column, token) in input_shown.iter().enumerate() {
        let removed = if y_word { pending.is_none() && column == start } else { column >= good_len + bad_len };
        let changed = if pending.is_some() { column == start } else { column >= good_len && column < good_len + bad_len };
        let x = column_x(column);
        let color = if removed { ABYSS_MUTED } else { ABYSS_INK };
        if matrix_system {
            let parts = component_rows(token);
            for (row, part) in parts.iter().enumerate() {
                scene.push(label(
                    &format!("block-input-{column}-r{row}"),
                    x,
                    cell_y(0, row),
                    fit_text(part, column_width[column] - 16.0, size),
                    size,
                    color,
                    TextAnchor::Middle,
                    SemanticRole::Node,
                ));
                drawn += 1;
            }
        }
        else {
            scene.push(label(
                &format!("block-input-{column}"),
                x,
                atomic_y(0),
                fit_text(token, column_width[column] - 16.0, size),
                size,
                color,
                TextAnchor::Middle,
                SemanticRole::Node,
            ));
            drawn += 1;
        }
        if changed && has_copy {
            let half = column_width[column] / 2.0;
            let first = if pending.is_some() { start } else { good_len };
            let end = if pending.is_some() { start + 1 } else { good_len + bad_len };
            let y = row_top[0] + 10.0;
            scene.push(line(
                &format!("block-changed-{column}"),
                Point::new(x - half + if column == first { 12.0 } else { 0.0 }, y),
                Point::new(x + half - if column + 1 == end { 12.0 } else { 0.0 }, y),
                ABYSS_MUTED,
                1.6,
                None,
                SemanticRole::Edge,
            ));
        }
        if removed {
            let half = column_width[column] / 2.0 - 14.0;
            scene.push(line(
                &format!("block-removed-{column}"),
                Point::new(x - half, cell_y(0, 0) - size * 0.35),
                Point::new(x + half, cell_y(0, matrix_height - 1) - size * 0.35),
                ABYSS_MUTED,
                1.6,
                None,
                SemanticRole::Label,
            ));
        }
    }

    for (offset, token) in copy_shown.iter().enumerate() {
        let column = start + offset;
        if copy_width > 0 && offset % copy_width == 0 {
            let copy = offset / copy_width + usize::from(y_word);
            scene.push(label(
                &format!("block-copy-group-{copy}"),
                (column_x(column) + column_x((column + copy_width - 1).min(display_columns - 1))) / 2.0,
                row_top[1] + 9.0,
                format!("k={copy}"),
                14.0,
                ABYSS_MUTED,
                TextAnchor::Middle,
                SemanticRole::Label,
            ));
        }
        let x = column_x(column);
        if matrix_system {
            let parts = component_rows(token);
            for (row, part) in parts.iter().enumerate() {
                scene.push(label(
                    &format!("block-copy-{offset}-r{row}"),
                    x,
                    cell_y(1, row),
                    fit_text(part, column_width[column] - 16.0, size),
                    size,
                    ABYSS_INK,
                    TextAnchor::Middle,
                    SemanticRole::Node,
                ));
                drawn += 1;
            }
        }
        else {
            scene.push(label(
                &format!("block-copy-{offset}"),
                x,
                atomic_y(1),
                fit_text(token, column_width[column] - 16.0, size),
                size,
                ABYSS_INK,
                TextAnchor::Middle,
                SemanticRole::Node,
            ));
            drawn += 1;
        }
    }

    if let Some(tail) = pending.filter(|_| pending_column < display_columns) {
        let x = column_x(pending_column);
        let y = atomic_y(1);
        let half = text_width(&tail, size) / 2.0 + 6.0;
        scene.push(label("block-pending", x, y, tail, size, ABYSS_MUTED, TextAnchor::Middle, SemanticRole::Node));
        scene.push(line(
            "block-removed-pending",
            Point::new(x - half, y - 6.0),
            Point::new(x + half, y - 6.0),
            ABYSS_MUTED,
            1.6,
            None,
            SemanticRole::Label,
        ));
        drawn += 1;
    }

    for (column, row, text, dx) in deltas {
        scene.push(label(
            &format!("block-delta-{column}-{row}"),
            column_x(column) + dx,
            cell_y(1, row) - 5.0,
            text,
            delta_size,
            ABYSS_MUTED,
            TextAnchor::Start,
            SemanticRole::Label,
        ));
    }

    for (column, token) in output_shown.iter().enumerate() {
        let x = column_x(column);
        if matrix_system {
            let parts = component_rows(token);
            for (row, part) in parts.iter().enumerate() {
                scene.push(label(
                    &format!("block-output-{column}-r{row}"),
                    x,
                    cell_y(2, row),
                    fit_text(part, column_width[column] - 16.0, size),
                    size,
                    ABYSS_INK,
                    TextAnchor::Middle,
                    SemanticRole::Node,
                ));
                drawn += 1;
            }
        }
        else {
            scene.push(label(
                &format!("block-output-{column}"),
                x,
                atomic_y(2),
                fit_text(token, column_width[column] - 16.0, size),
                size,
                ABYSS_INK,
                TextAnchor::Middle,
                SemanticRole::Node,
            ));
            drawn += 1;
        }
    }
    if truncated || missing_added {
        scene.push(label(
            "block-truncated",
            width - 18.0,
            20.0,
            "…".to_string(),
            12.0,
            ABYSS_MUTED,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let mut rules = resolve_expansion_rules(system, &[], Some(&label_text), &[]);
    if let Some(rule) = &record.rule {
        if let Some(family) = rule.split('@').next() {
            rules.retain(|reference| reference.id.split('@').next() != Some(family));
        }
        rules.insert(0, notation_rule(rule));
    }
    let mut stop_message = Vec::new();
    if truncated {
        stop_message.push(format!(
            "the block record has {} appended columns and {} result tokens; the figure shows at most {max_columns} columns",
            generated.len(),
            final_tokens.len()
        ));
    }
    if missing_added {
        stop_message.push("the record declares copies but carries no appended columns; no copy cells are invented".to_string());
    }
    let stopped = truncated || missing_added;
    let summary = DiagramSummary {
        kind: "block",
        mode: Some("block"),
        system: system.as_str().to_string(),
        ruleset: format!("{}@{version}", system.as_str()),
        input: label_text,
        normalized,
        nodes: drawn,
        edges: 0,
        drawn: DiagramRange { from: 0, to: display_columns.saturating_sub(1) as u64, count: display_columns as u32 },
        truncated: stopped,
        stop: stopped.then(|| DiagramStop {
            code: "diagram/truncated".to_string(),
            message: stop_message.join("; "),
            at_index: Some(display_columns as u64),
        }),
        rules,
        levels: Vec::new(),
        parents: Vec::new(),
        steps: Vec::new(),
        cells: Vec::new(),
        parent_rows: Vec::new(),
        active_row: record.active_row.map(|value| value as u32),
        block: Some(record.clone()),
        abyss: None,
    };
    render(scene, summary)
}

/// 把矩阵/序列文本拆成列记号：括号组整体成一项，其余按顶层逗号分隔。
fn split_columns(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.trim().chars().collect();
    let mut tokens = Vec::new();
    let mut index = 0usize;
    while index < chars.len() {
        while index < chars.len() && (chars[index] == ',' || chars[index].is_whitespace()) {
            index += 1;
        }
        if index >= chars.len() {
            break;
        }
        let start = index;
        if chars[index] == '(' {
            let mut depth = 0i32;
            while index < chars.len() {
                match chars[index] {
                    '(' => depth += 1,
                    ')' => depth -= 1,
                    _ => {}
                }
                index += 1;
                if depth == 0 {
                    break;
                }
            }
        }
        else {
            while index < chars.len() && chars[index] != ',' {
                index += 1;
            }
        }
        let token: String = chars[start..index].iter().collect::<String>().trim().to_string();
        if !token.is_empty() {
            tokens.push(token);
        }
    }
    tokens
}

fn samples_figure(
    system: SystemId,
    version: &str,
    source: Option<&str>,
    samples: &[String],
    indices: &[u64],
    stop: Option<DiagramStop>,
    request_rules: &[String],
) -> std::result::Result<DiagramReport, DiagramError> {
    if samples.is_empty() && stop.is_none() {
        return Err(DiagramError::invalid_option("expansion", "at least one computed sample is required"));
    }
    if source.is_some_and(str::is_empty) {
        return Err(DiagramError::invalid_option("source", "a recorded sampling source must not be empty"));
    }
    if !indices.is_empty() && indices.len() != samples.len() {
        return Err(DiagramError::invalid_option(
            "indices",
            format!(
                "the sample indices must match the {} recorded samples, but {} were supplied",
                samples.len(),
                indices.len()
            ),
        ));
    }
    for (position, rule) in request_rules.iter().enumerate() {
        if !sampling_rule_allowed(system, rule) {
            return Err(DiagramError::invalid_option(
                format!("rules[{position}]"),
                format!("`{rule}` is not a registered {} fundamental-sequence rule", system.as_str()),
            ));
        }
    }
    if !request_rules.is_empty() && request_rules.len() != samples.len() && request_rules.len() != 1 {
        return Err(DiagramError::invalid_option(
            "rules",
            format!(
                "the sample rules must be one setting or match the {} recorded samples, but {} were supplied",
                samples.len(),
                request_rules.len()
            ),
        ));
    }
    if let Some(first) = request_rules.first() {
        if let Some((position, rule)) = request_rules.iter().enumerate().find(|(_, rule)| *rule != first) {
            return Err(DiagramError::invalid_option(
                format!("rules[{position}]"),
                format!("one sampling record fixes one rule setting; got `{first}` and `{rule}`"),
            ));
        }
    }
    let requested = samples.len();
    let limit = requested.min(MAX_EXPANSION_SAMPLES as usize);
    let drawn_samples = &samples[..limit];
    let drawn_count = drawn_samples.len();
    let input = source.unwrap_or_default().to_string();
    let normalized = source.map(str::to_string).unwrap_or_else(|| "α".to_string());
    let rules = resolve_expansion_rules(system, request_rules, source, samples);
    let fs_rule = resolve_fs_rule(system, request_rules, source, samples);
    let index_of = |position: usize| -> u64 { indices.get(position).copied().unwrap_or(position as u64) };
    let mut steps: Vec<DiagramStep> = drawn_samples
        .iter()
        .enumerate()
        .map(|(position, text)| DiagramStep {
            index: index_of(position),
            from: normalized.clone(),
            result: Some(text.clone()),
            rule: Some(fs_rule.clone()),
            status: "expanded".to_string(),
        })
        .collect();
    let was_truncated = requested > limit;
    let stop = match (was_truncated, stop) {
        (false, stop) => stop,
        (true, None) => Some(DiagramStop {
            code: "diagram/truncated".to_string(),
            message: format!("the figure draws at most {MAX_EXPANSION_SAMPLES} samples; {requested} were supplied"),
            at_index: Some(index_of(limit)),
        }),
        (true, Some(existing)) => Some(DiagramStop {
            message: format!("{}; display clipped to the first {} of {} samples", existing.message, limit, requested),
            ..existing
        }),
    };
    let computational_stop = stop.as_ref().filter(|stop| stop.code != "diagram/truncated").cloned();
    if let Some(stop) = &computational_stop {
        let step_status = match stop.code.as_str() {
            "budget/exhausted" => "budget-exhausted",
            "rule/not-applicable" => "not-applicable",
            "operation/aborted" => "cancelled",
            "resource/output-limit" => "resource-limit",
            _ => "",
        };
        if !step_status.is_empty() {
            steps.push(DiagramStep {
                index: stop.at_index.unwrap_or(drawn_count as u64),
                from: normalized.clone(),
                result: None,
                rule: None,
                status: step_status.to_string(),
            });
        }
    }
    let clipped = was_truncated || stop.as_ref().is_some_and(|stop| stop.code == "diagram/truncated");
    let stop_short = |code: &str| -> &'static str {
        match code {
            "budget/exhausted" => "× budget",
            "rule/not-applicable" => "× n/a",
            "operation/aborted" => "× cancelled",
            "resource/output-limit" => "× limit",
            _ => "× stop",
        }
    };

    let slots = drawn_count + usize::from(computational_stop.is_some());
    let slots = slots.max(1);
    let width = 440.0f64.max(92.0 + slots as f64 * 126.0 + (slots - 1) as f64 * 28.0);
    let height = 250.0;
    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    let root = normalized.clone();
    scene.push(label(
        "term-root",
        width / 2.0,
        46.0,
        fit_text(&root, width - 72.0, 17.0),
        17.0,
        ABYSS_INK,
        TextAnchor::Middle,
        SemanticRole::Node,
    ));
    let first = 48.0_f64;
    let last = width - 48.0;
    let sample_limit = (width / slots as f64 - 22.0).clamp(82.0, 140.0);
    let fitted_samples: Vec<String> = drawn_samples.iter().map(|text| fit_text(text, sample_limit, 14.0)).collect();
    let widest_sample = fitted_samples.iter().map(|text| text_width(text, 14.0)).fold(0.0_f64, f64::max);
    let side_margin = (widest_sample / 2.0 + 8.0).max(48.0);
    let first = first.max(side_margin);
    let last = last.min(width - side_margin);
    let child_y = 168.0;
    for (offset, fitted) in fitted_samples.iter().enumerate() {
        let center = child_center(offset, slots, first, last);
        let index = index_of(offset);
        scene.push(line(
            &format!("edge-{offset}"),
            Point::new(width / 2.0, 58.0),
            Point::new(center, child_y - 26.0),
            ABYSS_MUTED,
            1.3,
            None,
            SemanticRole::Edge,
        ));
        let midpoint_x = width / 2.0 + (center - width / 2.0) * 0.45;
        scene.push(label(
            &format!("edge-{offset}-label"),
            midpoint_x,
            106.0 + (offset % 3) as f64 * 13.0,
            format!("[{index}]"),
            10.0,
            ABYSS_MUTED,
            TextAnchor::Middle,
            SemanticRole::EdgeLabel,
        ));
        scene.push(label(
            &format!("sample-{offset}"),
            center,
            child_y,
            fitted.clone(),
            14.0,
            ABYSS_INK,
            TextAnchor::Middle,
            SemanticRole::Node,
        ));
    }
    if let Some(stop) = &computational_stop {
        let offset = drawn_count;
        let center = child_center(offset, slots, first, last);
        scene.push(line(
            &format!("edge-{offset}"),
            Point::new(width / 2.0, 58.0),
            Point::new(center, child_y - 26.0),
            ABYSS_RED,
            1.3,
            Some([4.0, 3.0]),
            SemanticRole::Edge,
        ));
        scene.push(label(
            &format!("sample-{offset}-stop"),
            center,
            child_y,
            stop_short(&stop.code).to_string(),
            13.0,
            ABYSS_RED,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }
    if clipped {
        let remaining = requested.saturating_sub(limit);
        scene.push(label(
            "truncated",
            width - 22.0,
            226.0,
            if remaining > 0 { format!("… +{remaining} clipped") } else { "… clipped".to_string() },
            11.0,
            ABYSS_MUTED,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let from = steps.first().map(|step| step.index).unwrap_or(0);
    let to = steps.iter().rfind(|step| step.status == "expanded").map(|step| step.index).unwrap_or(from);
    let summary = DiagramSummary {
        kind: "expansion",
        mode: Some("fundamental-sequence"),
        system: system.as_str().to_string(),
        ruleset: format!("{system_id}@{version}", system_id = system.as_str()),
        input,
        normalized,
        nodes: 1 + drawn_count + usize::from(computational_stop.is_some()),
        edges: drawn_count + usize::from(computational_stop.is_some()),
        drawn: DiagramRange { from, to, count: drawn_count as u32 },
        truncated: was_truncated,
        stop,
        rules,
        levels: Vec::new(),
        parents: Vec::new(),
        steps,
        cells: Vec::new(),
        parent_rows: Vec::new(),
        active_row: None,
        block: None,
        abyss: None,
    };
    render(scene, summary)
}

fn chain_figure(
    system: SystemId,
    version: &str,
    source: &str,
    steps: &[DiagramStep],
    mode: ChainMode,
) -> std::result::Result<DiagramReport, DiagramError> {
    for (position, step) in steps.iter().enumerate() {
        match step.status.as_str() {
            "expanded" => {
                if step.result.is_none() {
                    return Err(DiagramError::invalid_option(
                        format!("steps[{position}].result"),
                        "an expanded step must carry a result",
                    ));
                }
            }
            "not-applicable" | "budget-exhausted" | "cancelled" | "resource-limit" => {
                if position + 1 != steps.len() {
                    return Err(DiagramError::invalid_option(
                        format!("steps[{position}].status"),
                        "a stop record must be the last step of a reduction trace",
                    ));
                }
            }
            other => {
                return Err(DiagramError::invalid_option(
                    format!("steps[{position}].status"),
                    format!(
                        "unknown step status `{other}`; use expanded, not-applicable, budget-exhausted, cancelled or resource-limit"
                    ),
                ));
            }
        }
    }
    let requested = steps.len();
    let limit = requested.min(MAX_CONTINUOUS_STEPS as usize);
    let drawn_steps = &steps[..limit];
    let normalized = source.to_string();
    let mut chain: Vec<(String, bool)> = vec![(normalized.clone(), false)];
    for step in drawn_steps {
        match step.status.as_str() {
            "expanded" => chain.push((step.result.clone().unwrap_or_default(), false)),
            "budget-exhausted" => chain.push(("× budget".to_string(), true)),
            "cancelled" => chain.push(("× cancelled".to_string(), true)),
            "resource-limit" => chain.push(("× limit".to_string(), true)),
            _ => chain.push(("× n/a".to_string(), true)),
        }
    }
    let computational_stop = steps.last().and_then(|step| match step.status.as_str() {
        "expanded" => None,
        status => Some(DiagramStop {
            code: match status {
                "budget-exhausted" => "budget/exhausted",
                "cancelled" => "operation/aborted",
                "resource-limit" => "resource/output-limit",
                _ => "rule/not-applicable",
            }
            .to_string(),
            message: step.result.clone().unwrap_or_else(|| match status {
                "cancelled" => "the operation was aborted before the next step".to_string(),
                "resource-limit" => "the output recorded limit was reached".to_string(),
                _ => "the rule stopped before this step".to_string(),
            }),
            at_index: Some(step.index),
        }),
    });
    let truncated = requested > limit;
    let stop = match (truncated, computational_stop) {
        (false, stop) => stop,
        (true, None) => Some(DiagramStop {
            code: "diagram/truncated".to_string(),
            message: format!("the figure draws at most {MAX_CONTINUOUS_STEPS} steps; {requested} were supplied"),
            at_index: Some(steps[limit].index),
        }),
        (true, Some(existing)) => Some(DiagramStop {
            message: format!("{}; display clipped to the first {} of {} steps", existing.message, drawn_steps.len(), requested),
            ..existing
        }),
    };
    let clipped = truncated || stop.as_ref().is_some_and(|stop| stop.code == "diagram/truncated");

    let count = chain.len();
    let width = 440.0f64.max(76.0 + count as f64 * 144.0 + (count - 1) as f64 * 22.0);
    let height = 210.0;
    let row_y = 104.0;
    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    let first = 48.0;
    let last = width - 48.0;
    let slot_width = ((width - 96.0 - (count - 1) as f64 * 22.0) / count as f64).clamp(78.0, 136.0);
    for (offset, (text, is_stop)) in chain.iter().enumerate() {
        let center = child_center(offset, count, first, last);
        if offset > 0 {
            let previous = child_center(offset - 1, count, first, last);
            scene.push(line(
                &format!("edge-{offset}"),
                Point::new(previous + slot_width / 2.0, row_y),
                Point::new(center - slot_width / 2.0, row_y),
                ABYSS_MUTED,
                1.3,
                None,
                SemanticRole::Edge,
            ));
            let index = drawn_steps.get(offset - 1).map(|step| step.index).unwrap_or(0);
            scene.push(label(
                &format!("edge-{offset}-label"),
                (previous + center) / 2.0,
                row_y - 18.0 - if offset % 2 == 0 { 0.0 } else { 12.0 },
                mode.edge_label(index),
                10.0,
                ABYSS_MUTED,
                TextAnchor::Middle,
                SemanticRole::EdgeLabel,
            ));
        }
        let id = if *is_stop { format!("chain-{offset}-stop") } else { format!("chain-{offset}") };
        scene.push(label(
            &id,
            center,
            row_y,
            fit_text(text, slot_width, 14.0),
            14.0,
            if *is_stop { ABYSS_RED } else { ABYSS_INK },
            TextAnchor::Middle,
            SemanticRole::Node,
        ));
    }
    if clipped {
        let remaining = requested.saturating_sub(limit);
        scene.push(label(
            "truncated",
            width - 22.0,
            186.0,
            if remaining > 0 { format!("… +{remaining} clipped") } else { "… clipped".to_string() },
            11.0,
            ABYSS_MUTED,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let drawn_from = drawn_steps.first().map_or(0, |step| step.index);
    let drawn_to = drawn_steps.last().map_or(drawn_from, |step| step.index);
    let summary = DiagramSummary {
        kind: "expansion",
        mode: Some(mode.as_str()),
        system: system.as_str().to_string(),
        ruleset: format!("{system_id}@{version}", system_id = system.as_str()),
        input: source.to_string(),
        normalized,
        nodes: count,
        edges: count.saturating_sub(1),
        drawn: DiagramRange { from: drawn_from, to: drawn_to, count: drawn_steps.len() as u32 },
        truncated,
        stop,
        rules: chain_rules(system, drawn_steps, mode),
        levels: Vec::new(),
        parents: Vec::new(),
        steps: drawn_steps.to_vec(),
        cells: Vec::new(),
        parent_rows: Vec::new(),
        active_row: None,
        block: None,
        abyss: None,
    };
    render(scene, summary)
}

fn expansion_rules(system: SystemId) -> Vec<RuleReference> {
    let syntax = match system {
        SystemId::Nat => "nat/decimal@1",
        SystemId::Cnf => "cnf/syntax@1",
        SystemId::Bms => "bms/syntax@1",
        SystemId::Veblen => "veblen/syntax@1",
        SystemId::Bocf => "bocf/syntax@1",
        SystemId::Mocf => "mocf/syntax@1",
        SystemId::Hydra => "hydra/syntax@1",
        SystemId::Goodstein => "goodstein/syntax@1",
        SystemId::Pss => "pss/syntax@1",
        SystemId::Prss => "prss/syntax@1",
        SystemId::ZeroY => "0-y/syntax@1",
        SystemId::OneY => "1-y/syntax@1",
        SystemId::OmegaY => "w-y/syntax@1",
    };
    let mut rules = vec![notation_rule(syntax)];
    if !matches!(system, SystemId::Nat | SystemId::Goodstein) {
        rules.push(notation_rule(fundamental_sequence_rule(system)));
    }
    rules
}

/// 解析源文本（取样图回退到首条样本）的 BMS 矩阵高度。
fn bms_matrix_height(source: Option<&str>, samples: &[String]) -> Option<usize> {
    let text = source.or_else(|| samples.first().map(String::as_str))?;
    bms::parse(text).ok().map(|matrix| matrix.height())
}

/// 源文本是否为多行（高度 ≥ 2）BMS 矩阵；解析不出时按一行处理。
fn bms_multi(source: Option<&str>, samples: &[String]) -> bool {
    bms_matrix_height(source, samples).map(|height| height >= 2).unwrap_or(false)
}

/// 取样图实际使用的 fs 规则：优先请求给定规则，否则按系统与源文本推断。
fn resolve_fs_rule(system: SystemId, provided: &[String], source: Option<&str>, samples: &[String]) -> String {
    if let Some(rule) = provided.iter().find(|id| id.contains("fundamental-sequence")) {
        return rule.clone();
    }
    match system {
        SystemId::Bms => {
            if bms_multi(source, samples) { "bms/fundamental-sequence@2" } else { "bms/fundamental-sequence@1" }.to_string()
        }
        other => fundamental_sequence_rule(other).to_string(),
    }
}

/// 展开/取样图规则集：优先请求给定规则；缺省时按系统与源文本推断 BMS 版本。
fn resolve_expansion_rules(
    system: SystemId,
    provided: &[String],
    source: Option<&str>,
    samples: &[String],
) -> Vec<RuleReference> {
    if !provided.is_empty() {
        if system == SystemId::Bms {
            // 请求里只带实际执行的 fs 规则；BMS 图的规则集始终按同一版本补齐。
            let version = provided
                .iter()
                .find_map(|id| {
                    id.strip_prefix("bms/fundamental-sequence@")
                        .or_else(|| id.strip_prefix("bms/order@"))
                        .or_else(|| id.strip_prefix("bms/syntax@"))
                })
                .filter(|version| *version == "1" || *version == "2")
                .map(str::to_string)
                .unwrap_or_else(|| if bms_multi(source, samples) { "2".into() } else { "1".into() });
            return vec![
                notation_rule(&format!("bms/syntax@{version}")),
                notation_rule(&format!("bms/fundamental-sequence@{version}")),
                notation_rule(&format!("bms/order@{version}")),
            ];
        }
        let mut rules = Vec::new();
        for id in provided {
            if !rules.iter().any(|rule: &RuleReference| rule.id == *id) {
                rules.push(notation_rule(id));
            }
        }
        return rules;
    }
    match system {
        SystemId::Bms => {
            let version = if bms_multi(source, samples) { "2" } else { "1" };
            vec![
                notation_rule(&format!("bms/syntax@{version}")),
                notation_rule(&format!("bms/fundamental-sequence@{version}")),
                notation_rule(&format!("bms/order@{version}")),
            ]
        }
        other => expansion_rules(other),
    }
}

/// 取样记录允许引用的基本列规则集合；随规则版本显式列出，不接受未知后缀。
fn sampling_rule_allowed(system: SystemId, rule: &str) -> bool {
    match system {
        SystemId::Nat | SystemId::Goodstein => false,
        SystemId::Bms => matches!(rule, "bms/fundamental-sequence@1" | "bms/fundamental-sequence@2"),
        SystemId::Bocf => rule == "bocf/fundamental-sequence@2",
        SystemId::OmegaY => matches!(rule, "w-y/fundamental-sequence@1" | "w-y/fundamental-sequence@2"),
        other => rule == fundamental_sequence_rule(other),
    }
}

fn fundamental_sequence_rule(system: SystemId) -> &'static str {
    match system {
        SystemId::Nat | SystemId::Goodstein => "rule/not-applicable",
        SystemId::Bocf => "bocf/fundamental-sequence@2",
        SystemId::Mocf => "mocf/fundamental-sequence@1",
        SystemId::Hydra => "hydra/fundamental-sequence@1",
        SystemId::Cnf => "cnf/fundamental-sequence@1",
        SystemId::Bms => "bms/fundamental-sequence@1",
        SystemId::Veblen => "veblen/fundamental-sequence@1",
        SystemId::Pss => "pss/fundamental-sequence@1",
        SystemId::Prss => "prss/fundamental-sequence@1",
        SystemId::ZeroY => "0-y/fundamental-sequence@1",
        SystemId::OneY => "1-y/fundamental-sequence@1",
        SystemId::OmegaY => "w-y/fundamental-sequence@1",
    }
}

fn notation_rule(id: &str) -> RuleReference {
    googology_ordinal::rules::RULES
        .iter()
        .chain(googology_rewrite::rules::RULES)
        .find(|rule| rule.id == id)
        .unwrap_or_else(|| panic!("unknown static notation rule {id}"))
        .reference()
}
// -------------------------------------------------------------------------
// 场景辅助函数
// -------------------------------------------------------------------------

fn render(scene: DisplayScene, summary: DiagramSummary) -> std::result::Result<DiagramReport, DiagramError> {
    let svg = scene.to_svg().map_err(|error| {
        DiagramError::Other(GogError::new(ErrorCode::Internal, format!("scene serialization failed: {error}")))
    })?;
    Ok(DiagramReport { svg, summary })
}

fn background(width: f64, height: f64) -> SceneNode {
    SceneNode::new(NodeKind::Rect { rect: Rect::new(0.0, 0.0, width, height), style: ShapeStyle::filled(PAPER) })
        .with_id("background")
        .with_role(SemanticRole::Background)
}

#[allow(clippy::too_many_arguments)]
fn label(
    id: &str,
    x: f64,
    y: f64,
    content: impl Into<String>,
    size: f64,
    color: Color,
    anchor: TextAnchor,
    role: SemanticRole,
) -> SceneNode {
    SceneNode::new(NodeKind::Text {
        position: Point::new(x, y),
        text: content.into(),
        style: TextStyle {
            fill: Some(color),
            opacity: 1.0,
            font_family: Some(FONT_FAMILY.to_string()),
            font_size: size,
            font_weight: None,
            text_anchor: anchor,
        },
    })
    .with_id(id)
    .with_role(role)
}

fn line(id: &str, from: Point, to: Point, color: Color, width: f64, dash: Option<[f64; 2]>, role: SemanticRole) -> SceneNode {
    let mut style = ShapeStyle::stroked(color, width);
    style.dash = dash;
    SceneNode::new(NodeKind::Line { from, to, style }).with_id(id).with_role(role)
}

fn child_center(index: usize, count: usize, first: f64, last: f64) -> f64 {
    if count <= 1 { (first + last) / 2.0 } else { first + index as f64 * (last - first) / (count - 1) as f64 }
}

fn text_width(text: &str, size: f64) -> f64 {
    text.chars().map(|ch| if ch.is_ascii() { 0.56 } else { 0.92 }).sum::<f64>() * size
}

fn fit_text(text: &str, max_width: f64, size: f64) -> String {
    if text_width(text, size) <= max_width {
        return text.to_string();
    }
    let ellipsis = "…";
    let budget = (max_width - text_width(ellipsis, size)).max(0.0);
    let mut output = String::new();
    let mut used = 0.0;
    for ch in text.chars() {
        let width = text_width(&ch.to_string(), size);
        if used + width > budget {
            break;
        }
        output.push(ch);
        used += width;
    }
    output.push('…');
    output
}

#[cfg(test)]
mod tests {
    use super::*;
    use googology_types::diagnostic::Diagnostic as _;

    fn step(index: u64, from: &str, result: Option<&str>, status: &str) -> DiagramStep {
        DiagramStep {
            index,
            from: from.to_string(),
            result: result.map(str::to_string),
            rule: (status == "expanded").then(|| "cnf/fundamental-sequence@1".to_string()),
            status: status.to_string(),
        }
    }

    #[test]
    fn mountain_records_parents_and_draws_an_svg() {
        let report = abyss(SystemId::Bms, "(0)(1)(2)(1)").unwrap();
        assert_eq!(report.summary.parents, vec![None, Some(0), Some(1), Some(0)]);
        assert_eq!(report.summary.levels, vec!["0".to_string(), "1".to_string(), "2".to_string(), "1".to_string()]);
        assert_eq!(report.summary.system, "bms");
        assert_eq!(report.summary.nodes, 4);
        assert_eq!(report.summary.edges, 3);
        assert!(report.svg.contains("abyss-cell-0-3"));
        assert!(report.svg.starts_with("<svg"));
    }

    #[test]
    fn mountain_requires_a_matrix() {
        let error = GogError::from(abyss(SystemId::Bms, "omega^2").unwrap_err());
        assert_eq!(error.code, ErrorCode::BmsInvalidTerm);
    }

    #[test]
    fn samples_are_drawn_as_supplied() {
        let inputs = vec!["ω".to_string(), "ω·2".to_string(), "ω·3".to_string(), "ω·4".to_string()];
        let report = samples(SystemId::Cnf, googology_ordinal::cnf::VERSION, Some("ω^2"), &inputs, &[], None, &[]).unwrap();
        assert_eq!(report.summary.mode, Some("fundamental-sequence"));
        let results: Vec<_> = report.summary.steps.iter().map(|step| step.result.clone().unwrap()).collect();
        assert_eq!(results, inputs);
        assert_eq!(report.summary.nodes, 5);
        assert_eq!(report.summary.drawn.count, 4);
    }

    #[test]
    fn empty_samples_are_rejected() {
        let error = samples(SystemId::Cnf, googology_ordinal::cnf::VERSION, Some("ω^2"), &[], &[], None, &[]).unwrap_err();
        assert_eq!(error.code(), "diagram/invalid-option");
        assert_eq!(error.params()["option"], serde_json::json!("expansion"));

        let unsupported = samples(SystemId::Nat, "1", Some("1"), &[], &[], None, &[]).unwrap_err();
        assert_eq!(unsupported.code(), "diagram/unsupported");
        assert_eq!(unsupported.params()["system"], serde_json::json!("nat"));
        let unsupported = samples(SystemId::Goodstein, "1", Some("1"), &[], &[], None, &[]).unwrap_err();
        assert_eq!(unsupported.code(), "diagram/unsupported");
        let unsupported = reduction(SystemId::Nat, "1", "1", &[]).unwrap_err();
        assert_eq!(unsupported.code(), "diagram/unsupported");
    }

    #[test]
    fn sample_inputs_reject_empty_source_mismatched_indices_and_unknown_rules() {
        let sample = vec!["ω".to_string()];
        let empty_source =
            samples(SystemId::Cnf, googology_ordinal::cnf::VERSION, Some(""), &sample, &[0], None, &[]).unwrap_err();
        assert_eq!(empty_source.code(), "diagram/invalid-option");
        assert_eq!(empty_source.params()["option"], serde_json::json!("source"));

        let mismatched =
            samples(SystemId::Cnf, googology_ordinal::cnf::VERSION, Some("ω^2"), &sample, &[0, 1], None, &[]).unwrap_err();
        assert_eq!(mismatched.code(), "diagram/invalid-option");
        assert_eq!(mismatched.params()["option"], serde_json::json!("indices"));

        let bad_rule = samples(
            SystemId::Cnf,
            googology_ordinal::cnf::VERSION,
            Some("ω^2"),
            &sample,
            &[0],
            None,
            &["cnf/fundamental-sequence@2".to_string()],
        )
        .unwrap_err();
        assert_eq!(bad_rule.code(), "diagram/invalid-option");
        assert_eq!(bad_rule.params()["option"], serde_json::json!("rules[0]"));

        let foreign_rule = samples(
            SystemId::Bms,
            bms::VERSION,
            Some("(0)(1)(2)"),
            &sample,
            &[0],
            None,
            &["cnf/fundamental-sequence@1".to_string()],
        )
        .unwrap_err();
        assert_eq!(foreign_rule.code(), "diagram/invalid-option");

        let bms = samples(
            SystemId::Bms,
            bms::VERSION,
            Some("(0)(1)(2)"),
            &["(0)(1)(1)(1)".to_string()],
            &[4],
            None,
            &["bms/fundamental-sequence@2".to_string()],
        )
        .unwrap();
        assert_eq!(bms.summary.steps[0].rule.as_deref(), Some("bms/fundamental-sequence@2"));

        let omega_y =
            samples(SystemId::OmegaY, "1", Some("1,2,4,5,4"), &sample, &[0], None, &["w-y/fundamental-sequence@2".to_string()])
                .unwrap();
        assert_eq!(omega_y.summary.steps[0].rule.as_deref(), Some("w-y/fundamental-sequence@2"));
    }

    #[test]
    fn goodstein_step_chain_uses_step_mode_with_hash_labels() {
        let steps = vec![
            DiagramStep {
                index: 1,
                from: "g[2](ω)".to_string(),
                result: Some("g[3](2)".to_string()),
                rule: Some("goodstein/step@1".to_string()),
                status: "expanded".to_string(),
            },
            DiagramStep {
                index: 2,
                from: "g[3](2)".to_string(),
                result: Some("g[4](1)".to_string()),
                rule: Some("goodstein/step@1".to_string()),
                status: "expanded".to_string(),
            },
        ];
        let report = reduction(SystemId::Goodstein, "1", "g[2](ω)", &steps).unwrap();
        assert_eq!(report.summary.kind, "expansion");
        assert_eq!(report.summary.mode, Some("steps"));
        assert_eq!(report.summary.nodes, 3);
        assert_eq!(report.summary.edges, 2);
        assert!(report.summary.stop.is_none());
        assert_eq!(
            report.summary.rules.iter().map(|rule| rule.id.as_str()).collect::<Vec<_>>(),
            vec!["goodstein/syntax@1", "goodstein/step@1"]
        );
        assert!(report.svg.contains("#1") && report.svg.contains("#2"));
        assert!(!report.svg.contains("[1]"));
        assert!(!report.svg.contains("chain-2-stop"));
    }

    #[test]
    fn goodstein_chain_rejects_a_fundamental_sequence_rule() {
        let steps = vec![DiagramStep {
            index: 1,
            from: "g[2](ω)".to_string(),
            result: Some("g[3](2)".to_string()),
            rule: Some("goodstein/fundamental-sequence@1".to_string()),
            status: "expanded".to_string(),
        }];
        let error = GogError::from(reduction(SystemId::Goodstein, "1", "g[2](ω)", &steps).unwrap_err());
        assert_eq!(error.code(), "diagram/invalid-option");
    }

    #[test]
    fn hydra_step_and_fundamental_chains_keep_distinct_modes() {
        let step_chain = vec![DiagramStep {
            index: 1,
            from: "((()))".to_string(),
            result: Some("(()())".to_string()),
            rule: Some("hydra/step@1".to_string()),
            status: "expanded".to_string(),
        }];
        let report = reduction(SystemId::Hydra, "1", "((()))", &step_chain).unwrap();
        assert_eq!(report.summary.mode, Some("steps"));
        assert_eq!(
            report.summary.rules.iter().map(|rule| rule.id.as_str()).collect::<Vec<_>>(),
            vec!["hydra/syntax@1", "hydra/step@1"]
        );
        assert!(report.svg.contains("#1"));
        assert!(!report.svg.contains("[1]"));

        let fs_chain = vec![DiagramStep {
            index: 2,
            from: "((()))".to_string(),
            result: Some("(()())".to_string()),
            rule: Some("hydra/fundamental-sequence@1".to_string()),
            status: "expanded".to_string(),
        }];
        let report = reduction(SystemId::Hydra, "1", "((()))", &fs_chain).unwrap();
        assert_eq!(report.summary.mode, Some("continuous"));
        assert_eq!(
            report.summary.rules.iter().map(|rule| rule.id.as_str()).collect::<Vec<_>>(),
            vec!["hydra/syntax@1", "hydra/fundamental-sequence@1"]
        );
        assert!(report.svg.contains("[2]"));
        assert!(!report.svg.contains("#2"));

        let mixed = vec![
            fs_chain[0].clone(),
            DiagramStep {
                index: 3,
                from: "(()())".to_string(),
                result: Some("(())".to_string()),
                rule: Some("hydra/step@1".to_string()),
                status: "expanded".to_string(),
            },
        ];
        let error = GogError::from(reduction(SystemId::Hydra, "1", "((()))", &mixed).unwrap_err());
        assert_eq!(error.code(), "diagram/invalid-option");
    }

    #[test]
    fn step_chains_reject_empty_skipped_broken_and_stop_steps() {
        let step = |index: u64, from: &str, result: &str, status: &str| DiagramStep {
            index,
            from: from.to_string(),
            result: Some(result.to_string()),
            rule: Some("goodstein/step@1".to_string()),
            status: status.to_string(),
        };

        let empty = GogError::from(reduction(SystemId::Goodstein, "1", "g[2](ω)", &[]).unwrap_err());
        assert_eq!(empty.code(), "diagram/invalid-option");
        assert_eq!(empty.params()["option"], serde_json::json!("steps"));

        let skipped = vec![step(2, "g[2](ω)", "g[3](2)", "expanded")];
        let error = GogError::from(reduction(SystemId::Goodstein, "1", "g[2](ω)", &skipped).unwrap_err());
        assert_eq!(error.code(), "diagram/invalid-option");
        assert_eq!(error.params()["option"], serde_json::json!("steps[0].index"));

        let first = step(1, "g[2](ω)", "g[3](2)", "expanded");
        let broken = vec![first.clone(), step(2, "g[99](ω)", "g[4](1)", "expanded")];
        let error = GogError::from(reduction(SystemId::Goodstein, "1", "g[2](ω)", &broken).unwrap_err());
        assert_eq!(error.code(), "diagram/invalid-option");
        assert_eq!(error.params()["option"], serde_json::json!("steps[1].from"));

        let stop = vec![step(1, "g[2](ω)", "g[3](2)", "not-applicable")];
        let error = GogError::from(reduction(SystemId::Goodstein, "1", "g[2](ω)", &stop).unwrap_err());
        assert_eq!(error.code(), "diagram/invalid-option");
        assert_eq!(error.params()["option"], serde_json::json!("steps[0].status"));

        let hydra_step = vec![DiagramStep {
            index: 1,
            from: "(()())".to_string(),
            result: Some("(())".to_string()),
            rule: Some("hydra/step@1".to_string()),
            status: "expanded".to_string(),
        }];
        let error = GogError::from(reduction(SystemId::Hydra, "1", "((()))", &hydra_step).unwrap_err());
        assert_eq!(error.code(), "diagram/invalid-option");
        assert_eq!(error.params()["option"], serde_json::json!("steps[0].from"));
    }

    #[test]
    fn a_sample_stop_is_drawn_without_marking_the_range_truncated() {
        let stop = DiagramStop {
            code: "rule/not-applicable".to_string(),
            message: "the last term is a successor".to_string(),
            at_index: Some(0),
        };
        let report = samples(SystemId::Cnf, googology_ordinal::cnf::VERSION, Some("ω+1"), &[], &[], Some(stop), &[]).unwrap();
        assert!(!report.summary.truncated);
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "rule/not-applicable");
        assert_eq!(report.summary.nodes, 2);
        assert!(report.svg.contains("sample-0-stop"));
        assert!(report.svg.contains("× n/a"));
        assert!(!report.svg.contains("stopped at index"));
        assert!(!report.svg.contains("legend-"));
    }

    #[test]
    fn custom_indices_and_wide_integers_survive_samples_and_chain_figures() {
        let wide = 9_007_199_254_740_993u64;
        let inputs = vec!["α".to_string(), "β".to_string()];
        let report =
            samples(SystemId::Cnf, googology_ordinal::cnf::VERSION, Some("ω^2"), &inputs, &[2, wide], None, &[]).unwrap();
        assert_eq!(report.summary.steps[0].index, 2);
        assert_eq!(report.summary.steps[1].index, wide);
        assert_eq!(report.summary.drawn.from, 2);
        assert_eq!(report.summary.drawn.to, wide);
        assert_eq!(report.summary.drawn.count, 2);
        assert!(report.svg.contains("[2]") && report.svg.contains(&format!("[{wide}]")));

        let steps = vec![step(wide, "ω^2", Some("ω"), "expanded")];
        let chain = reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap();
        assert_eq!(chain.summary.drawn.from, wide);
        assert_eq!(chain.summary.drawn.to, wide);
        assert_eq!(chain.summary.drawn.count, 1);
        assert_eq!(chain.summary.steps[0].index, wide);
        assert!(chain.svg.contains(&format!("[{wide}]")));
    }

    #[test]
    fn wide_sample_labels_keep_their_full_estimated_width_inside_the_canvas() {
        let inputs = vec!["ω·9007199254740994".to_string(), "ω·3".to_string(), "ω·3".to_string()];
        let report = samples(
            SystemId::Cnf,
            googology_ordinal::cnf::VERSION,
            Some("ω^2"),
            &inputs,
            &[9_007_199_254_740_993, 2, 2],
            None,
            &[],
        )
        .unwrap();
        let line = report.svg.lines().find(|line| line.contains("id=\"sample-0\"")).unwrap();
        let x: f64 = line.split("x=\"").nth(1).unwrap().split('"').next().unwrap().parse().unwrap();
        let text = line.split_once('>').unwrap().1.split("</text>").next().unwrap();
        assert!(x >= text_width(text, 14.0) / 2.0 + 6.0, "sample-0 starts outside the left margin: x={x}, text={text}");
    }

    #[test]
    fn a_cancelled_stop_is_distinct_from_budget_and_truncation() {
        let stop = DiagramStop {
            code: "operation/aborted".to_string(),
            message: "cancelled before the next attempt".to_string(),
            at_index: Some(4),
        };
        let report =
            samples(SystemId::Cnf, googology_ordinal::cnf::VERSION, Some("ω^2"), &["ω".to_string()], &[4], Some(stop), &[])
                .unwrap();
        assert!(!report.summary.truncated);
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "operation/aborted");
        assert_eq!(report.summary.steps.last().unwrap().status, "cancelled");
        assert!(report.svg.contains("cancelled"));

        let steps = vec![step(4, "ω^2", Some("ω"), "expanded"), step(4, "ω", None, "cancelled")];
        let chain = reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap();
        assert!(!chain.summary.truncated);
        assert_eq!(chain.summary.stop.as_ref().unwrap().code, "operation/aborted");
        assert_eq!(chain.summary.steps.last().unwrap().status, "cancelled");
        assert_eq!(chain.summary.edges, 2);
        assert!(chain.svg.contains("chain-2-stop"));
    }

    #[test]
    fn reduction_records_stop_markers_without_expanding() {
        let steps = vec![
            step(0, "ω^2", Some("ω"), "expanded"),
            step(0, "ω", Some("1"), "expanded"),
            step(0, "1", None, "not-applicable"),
        ];
        let report = reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap();
        assert_eq!(report.summary.mode, Some("continuous"));
        assert_eq!(report.summary.steps.len(), 3);
        assert_eq!(report.summary.steps[2].status, "not-applicable");
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "rule/not-applicable");
        assert_eq!(report.summary.nodes, 4);
    }

    #[test]
    fn budget_stop_is_marked_on_the_figure() {
        let steps = vec![step(0, "ω^2", None, "budget-exhausted")];
        let report = reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap();
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "budget/exhausted");
        assert_eq!(report.summary.steps[0].status, "budget-exhausted");
    }

    #[test]
    fn a_stop_must_end_the_trace() {
        let steps = vec![step(0, "ω", None, "not-applicable"), step(0, "ω", Some("1"), "expanded")];
        let error = GogError::from(reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
    }

    #[test]
    fn unknown_step_status_is_rejected() {
        let steps = vec![step(0, "ω^2", None, "surprise")];
        let error = GogError::from(reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
    }

    #[test]
    fn too_many_samples_are_truncated_and_marked() {
        let inputs: Vec<String> = (0..20).map(|value| format!("s{value}")).collect();
        let report = samples(SystemId::Cnf, googology_ordinal::cnf::VERSION, Some("ω^2"), &inputs, &[], None, &[]).unwrap();
        assert!(report.summary.truncated);
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "diagram/truncated");
        assert_eq!(report.summary.steps.len(), MAX_EXPANSION_SAMPLES as usize);
        assert!(report.svg.contains("id=\"truncated\""));
        assert!(report.svg.contains("clipped"));
        assert!(!report.svg.contains("×"), "display clipping must not be drawn as a mathematical stop");
        assert!(!report.svg.contains("stop-note"));
    }

    #[test]
    fn too_many_steps_are_truncated_and_marked() {
        let steps: Vec<DiagramStep> = (0..20)
            .map(|value| {
                let from = if value == 0 { "ω^2".to_string() } else { format!("t{value}") };
                let result = format!("t{}", value + 1);
                step(value, &from, Some(&result), "expanded")
            })
            .collect();
        let report = reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap();
        assert!(report.summary.truncated);
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "diagram/truncated");
        assert_eq!(report.summary.steps.len(), MAX_CONTINUOUS_STEPS as usize);
        assert_eq!(report.summary.stop.as_ref().unwrap().at_index, Some(MAX_CONTINUOUS_STEPS as u64));
    }

    #[test]
    fn continuous_chains_reject_empty_broken_and_nonterminal_steps() {
        let empty = GogError::from(reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &[]).unwrap_err());
        assert_eq!(empty.code(), "diagram/invalid-option");
        assert_eq!(empty.params()["option"], serde_json::json!("steps"));

        let wrong_source = vec![step(0, "ω", Some("1"), "expanded")];
        let error =
            GogError::from(reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &wrong_source).unwrap_err());
        assert_eq!(error.code(), "diagram/invalid-option");
        assert_eq!(error.params()["option"], serde_json::json!("steps[0].from"));

        let broken = vec![step(0, "ω^2", Some("ω"), "expanded"), step(0, "ω + 1", Some("1"), "expanded")];
        let error = GogError::from(reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &broken).unwrap_err());
        assert_eq!(error.code(), "diagram/invalid-option");
        assert_eq!(error.params()["option"], serde_json::json!("steps[1].from"));

        let empty_result = vec![step(0, "ω^2", Some(""), "expanded")];
        let error =
            GogError::from(reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &empty_result).unwrap_err());
        assert_eq!(error.code(), "diagram/invalid-option");
        assert_eq!(error.params()["option"], serde_json::json!("steps[0].result"));
    }

    #[test]
    fn a_stop_after_cancelled_is_rejected_and_no_successor_is_drawn() {
        let steps = vec![step(0, "ω^2", None, "cancelled"), step(0, "ω", Some("1"), "expanded")];
        let error = GogError::from(reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
    }

    #[test]
    fn a_long_lane_abyss_is_truncated_without_calling_the_window_end_the_real_end() {
        let term: String = (1..=33).map(|value| value.to_string()).collect::<Vec<_>>().join(",");
        let report = abyss(SystemId::Prss, &term).unwrap();
        assert!(report.summary.truncated);
        assert_eq!(report.summary.kind, "abyss");
        assert_eq!(report.summary.nodes, MAX_MOUNTAIN_COLUMNS);
        assert_eq!(report.summary.drawn.to, (MAX_MOUNTAIN_COLUMNS - 1) as u64);
        assert!(report.svg.contains("id=\"abyss-truncated\""));
        let figure = report.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.view, AbyssView::Positions);
        assert_eq!(figure.tracked, None, "a clipped window must not mark its last visible column as the true last column");
        let lanes = figure.lanes.as_ref().unwrap();
        assert_eq!(lanes.columns, MAX_MOUNTAIN_COLUMNS);
        assert!(report.svg.contains("id=\"abyss-cell-0-31\""));
        assert!(!report.svg.contains("id=\"abyss-cell-0-32\""));
        assert!(!report.svg.contains("display window"));
    }

    #[test]
    fn abyss_rejects_terms_wider_than_its_hard_limit() {
        let term: String = (0..65).map(|value| format!("({value})")).collect();
        let error = GogError::from(abyss(SystemId::Bms, &term).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
        assert!(error.message.contains("at most 64 columns"), "{}", error.message);
    }

    #[test]
    fn a_prss_mountain_points_out_parents_and_rows() {
        let report = abyss(SystemId::Prss, "1,2,3,3").unwrap();
        assert_eq!(report.summary.system, "prss");
        assert_eq!(report.summary.cells.len(), 4);
        let parents: Vec<Option<u32>> = report.summary.parent_rows.iter().map(|line| line[0]).collect();
        assert_eq!(parents, vec![None, Some(0), Some(1), Some(1)]);
        assert!(report.svg.contains("id=\"abyss-cell-0-3\""));
        assert!(report.svg.contains("id=\"abyss-leg-0-3\""));
        assert!(!report.svg.contains("column-3-name"));
    }

    #[test]
    fn a_pss_mountain_shows_both_row_parent_tables_and_a_nonzero_shift() {
        let report = abyss(SystemId::Pss, "(0,0)(1,1)(2,1)").unwrap();
        assert_eq!(report.summary.system, "pss");
        assert_eq!(report.summary.cells[2], vec!["2".to_string(), "1".to_string()]);
        assert_eq!(report.summary.parent_rows[2], vec![Some(1), Some(0)]);
        assert_eq!(text_of(svg_line(&report.svg, "abyss-depth-0")), "0");
        assert_eq!(text_of(svg_line(&report.svg, "abyss-depth-1")), "1");
        assert!(report.svg.contains("id=\"abyss-leg-0-2\""));
        assert!(report.svg.contains("id=\"abyss-leg-1-2\""));
        assert!(!report.svg.contains("row 0"));
    }

    #[test]
    fn a_zero_y_abyss_uses_the_executable_numeric_word_without_claiming_the_standard_domain() {
        let report = abyss(SystemId::ZeroY, "1,3,5").unwrap();
        assert_eq!(report.summary.kind, "abyss");
        assert_eq!(report.summary.system, "0-y");
        assert_eq!(report.summary.cells[2][0], "5");
        assert_eq!(report.summary.parent_rows[2][0], Some(1));
        let figure = report.summary.abyss.expect("0-y abyss carries structured summary");
        assert_eq!(figure.view, AbyssView::Numbers);
        assert!(report.summary.rules.iter().all(|rule| rule.id.starts_with("0-y/")));
    }

    #[test]
    fn a_block_figure_does_not_draw_a_rejected_equal_candidate_as_a_parent_edge() {
        let record = DiagramBlock {
            root: Some(0),
            active_row: Some(1),
            width: Some(1),
            good: vec!["(0,0)".to_string()],
            bad: vec!["(1,1)".to_string()],
            copies: 2,
            head: None,
            removed: Some("(2,1)".to_string()),
            added: vec!["(1,1)".to_string(), "(2,1)".to_string()],
            delta: vec!["2".to_string(), "0".to_string()],
            result: "(0,0)(1,1)(2,1)".to_string(),
            candidates: vec![
                BlockCandidate {
                    column: 1,
                    value: "(1,1)".to_string(),
                    accepted: false,
                    relation: y::CandidateRelation::Equal,
                },
                BlockCandidate { column: 0, value: "(0,0)".to_string(), accepted: true, relation: y::CandidateRelation::Less },
            ],
            rule: None,
            ascended: Vec::new(),
        };
        let report = block(SystemId::Pss, googology_rewrite::pss::VERSION, Some("(0,0)(1,1)(2,1)"), &record).unwrap();
        assert_eq!(report.summary.active_row, Some(1));
        assert_eq!(report.summary.edges, 0, "block diagrams draw the aligned three rows, not candidate lists");
        assert!(report.svg.contains("block-row-0") && report.svg.contains("block-row-2"));
        assert!(report.svg.contains("block-input-0"));
        assert!(report.svg.contains("block-copy-0"));
        assert!(report.svg.contains("block-output-2"));
        assert!(!report.svg.contains("candidate-"));
        assert!(!report.svg.contains("equal to target"));
        assert!(!report.svg.contains("not drawn as a parent edge"));
        assert!(!report.svg.contains("final read-back:"));
    }

    #[test]
    fn zero_y_mountain_keeps_the_height_zero_first_column_node() {
        let report = abyss(SystemId::ZeroY, "1,2").unwrap();
        assert_eq!(report.summary.nodes, 4, "two columns each carry the explicit value and its auxiliary read-back 1");
        assert_eq!(report.summary.edges, 1);
        assert_eq!(report.summary.cells, vec![vec!["1".to_string(), "1".to_string()], vec!["2".to_string(), "1".to_string()]]);
        assert_eq!(report.summary.parent_rows, vec![vec![None], vec![Some(0)]]);
        assert_eq!(report.summary.parents, vec![None, Some(0)]);
        assert_eq!(report.summary.levels, vec!["1".to_string(), "2".to_string()]);
    }

    #[test]
    fn one_y_mountain_preserves_gaps_and_aligns_by_position() {
        let report = abyss(SystemId::OneY, "1,2,1,3").unwrap();
        assert_eq!(report.summary.cells.len(), 4);
        assert_eq!(report.summary.nodes, 6);
        assert_eq!(report.summary.edges, 2);
        // Layer 1 keeps its original positions: the middle seam is a gap, the second
        // leaf stays at position 2 instead of being compressed to 1.
        assert!(report.summary.cells[1][1].is_empty());
        assert_eq!(report.summary.cells[2][1], "2");
        assert_eq!(report.summary.levels, vec!["1".to_string(), "2".to_string(), "1".to_string(), "3".to_string()]);
        let figure = report.summary.abyss.as_ref().expect("an abyss figure carries its abyss summary");
        assert_eq!(figure.view, AbyssView::Positions);
        let lanes = figure.lanes.as_ref().expect("sparse rows carry the original positions");
        assert_eq!(lanes.rows[1].cells[1].position, 2);
        assert_eq!(lanes.rows[1].cells[1].parent, None);
        assert_eq!(lanes.rows[0].cells[3].parent, Some(2));
        assert!(!report.svg.contains("abyss-leg-"));
        assert_eq!(svg_lines(&report.svg, "abyss-difference-").len(), 4);
        assert!(!report.svg.contains("official whY"));
        assert!(!report.svg.contains("each row is a lane"));
    }

    #[test]
    fn omega_y_mountain_counts_and_aligns_leaves() {
        let report = abyss(SystemId::OmegaY, "1,4,16").unwrap();
        assert_eq!(report.summary.nodes, 12);
        assert_eq!(report.summary.edges, 4);
        assert_eq!(report.summary.cells.len(), 3);
        assert_eq!(report.summary.levels, vec!["1".to_string(), "4".to_string(), "16".to_string()]);
        assert_eq!(report.summary.parent_rows[2][0], Some(1));
        let figure = report.summary.abyss.as_ref().expect("an abyss figure carries its abyss summary");
        let lanes = figure.lanes.as_ref().unwrap();
        assert_eq!(lanes.rows.len(), 7);
        assert_eq!(lanes.rows[2].cells.len(), 1);
        assert_eq!(lanes.rows[2].cells[0].value, "9");
        assert_eq!(lanes.rows[2].cells[0].column, 2);
        assert_eq!(
            lanes.rows[3].cells.iter().map(|cell| (cell.column, cell.value.as_str())).collect::<Vec<_>>(),
            vec![(1, "2"), (2, "6")]
        );
        assert_eq!(lanes.rows[3].cells[1].parent, Some(1));
        assert_eq!(lanes.rows[6].cells.len(), 2);
        assert_eq!(
            lanes.rows[6].cells.iter().map(|cell| (cell.column, cell.value.as_str())).collect::<Vec<_>>(),
            vec![(1, "1"), (2, "1")]
        );
        assert!(!report.svg.contains("dim-1 contour slices"));
        assert!(!report.svg.contains("id=\"cell-r2-c2-value\""));
    }

    #[test]
    fn omega_rows_use_branch_coordinates_and_preserve_the_coloured_difference_groups() {
        let term = "1,6,30,155,575,1046,867";
        let down = abyss(SystemId::OmegaY, term).unwrap();
        let up = mountain(SystemId::OmegaY, term).unwrap();
        let labels = [
            "1", "2", "3", "4", "5", "ω", "ω+1", "ω+2", "ω×2", "ω×2+1", "ω×3", "ω²", "ω²+1", "ω²+ω", "ω²×2", "ω³", "ω³+1",
            "ω³+ω", "ω⁴",
        ];
        for report in [&down, &up] {
            let rows = &report.summary.abyss.as_ref().unwrap().lanes.as_ref().unwrap().rows;
            assert_eq!(rows.len(), labels.len());
            for (index, expected) in labels.iter().enumerate() {
                assert_eq!(rows[index].index, index);
                assert_eq!(rows[index].label, *expected);
                assert_eq!(text_of(svg_line(&report.svg, &format!("abyss-depth-{index}"))), *expected);
            }
            // The reference changes colour within a row: 13 and 47 are distinct branches.
            for (column, ink, edge) in [(5, "#15191f", "#15191f"), (6, "#537e14", "#087847")] {
                assert_eq!(attr(svg_line(&report.svg, &format!("abyss-cell-5-{column}")), "fill"), ink);
                for side in ["minuend", "subtrahend"] {
                    assert_eq!(attr(svg_line(&report.svg, &format!("abyss-difference-5-{column}-{side}")), "stroke"), edge);
                }
            }
            assert!(svg_line(&report.svg, "abyss-boundary-5").contains("#a2d5e9"));
        }
        let short = abyss(SystemId::OmegaY, "1,4,16").unwrap();
        assert_eq!(text_of(svg_line(&short.svg, "abyss-depth-3")), "ω");
        assert_eq!(text_of(svg_line(&short.svg, "abyss-depth-5")), "ω×2");
    }

    #[test]
    fn mountain_preserves_addresses_and_reflects_every_segment_including_cross_slice_bends() {
        for (system, term) in [
            (SystemId::OmegaY, "1,6,30,155,575,1046,867"),
            (SystemId::OneY, "1,2,1,3"),
            (SystemId::ZeroY, ABYSS_FIFTEEN),
            (SystemId::Bms, ABYSS_EIGHT),
            (SystemId::Pss, "(0,0)(1,1)(2,1)"),
            (SystemId::Prss, "1,2,3,2"),
        ] {
            let down = abyss_with(system, term, None, Some(1)).unwrap();
            let up = layered(system, term, None, Some(1), LayerDirection::Mountain).unwrap();
            assert_eq!(up.summary.kind, "mountain");
            assert_eq!(serde_json::to_value(&up.summary.abyss).unwrap(), serde_json::to_value(&down.summary.abyss).unwrap());
            let height: f64 = attr(down.svg.lines().next().unwrap(), "height").parse().unwrap();
            let paths = svg_lines(&down.svg, "<path");
            assert!(!paths.is_empty());
            assert_eq!(paths.len(), svg_lines(&up.svg, "<path").len());
            for path in paths {
                let reverse = svg_line(&up.svg, attr(path, "id"));
                let coords = |line: &str| {
                    attr(line, "d")
                        .split_whitespace()
                        .map(|s| s.trim_start_matches(['M', 'L']).parse::<f64>().unwrap())
                        .collect::<Vec<_>>()
                };
                let original = coords(path);
                let reflected = coords(reverse);
                assert_eq!(original.len(), reflected.len());
                for (i, (a, b)) in original.iter().zip(reflected).enumerate() {
                    let expected = if i % 2 == 0 { *a } else { height - a };
                    assert!((expected - b).abs() < 0.001, "{system:?} {path} {reverse}");
                }
            }
        }
    }

    #[test]
    fn omega_y_seven_column_difference_legs_keep_their_real_endpoints() {
        let report = abyss(SystemId::OmegaY, "1,6,30,155,575,1046,867").unwrap();
        assert_eq!(report.summary.nodes, 60);
        assert_eq!(report.summary.edges, 28);
        let figure = report.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.tracked, None, "the default figure has no tracking override");
        assert_eq!(svg_lines(&report.svg, "stroke=\"#bc351d\"").len(), 0);
        let lanes = figure.lanes.as_ref().unwrap();
        assert_eq!(lanes.rows.len(), 19);
        assert_eq!(figure.difference_legs.len(), 53);
        let r5: Vec<_> = figure.difference_legs.iter().filter(|leg| leg.depth == 5).collect();
        assert_eq!(r5.len(), 6);
        let values: Vec<_> = r5.iter().map(|leg| leg.value.as_str()).collect();
        assert_eq!(values, vec!["4", "14", "63", "30", "13", "47"]);
        let leg47 = r5[5];
        assert_eq!(leg47.column, 6);
        assert_eq!(
            (leg47.minuend.slice, leg47.minuend.leaf, leg47.minuend.column, leg47.minuend.value.as_str()),
            (3, 3, Some(6), "66")
        );
        assert_eq!(
            (leg47.subtrahend.slice, leg47.subtrahend.leaf, leg47.subtrahend.column, leg47.subtrahend.value.as_str()),
            (2, 0, Some(2), "19")
        );
        assert!(report.svg.contains("id=\"abyss-difference-5-6-minuend\""));
        assert!(report.svg.contains("id=\"abyss-difference-5-6-subtrahend\""));
        let r8: Vec<_> = figure.difference_legs.iter().filter(|leg| leg.depth == 8).collect();
        assert_eq!(r8.iter().map(|leg| leg.value.as_str()).collect::<Vec<_>>(), vec!["6", "29", "2", "5", "13"]);
        let r10: Vec<_> = figure.difference_legs.iter().filter(|leg| leg.depth == 10).collect();
        assert_eq!(r10.iter().map(|leg| leg.value.as_str()).collect::<Vec<_>>(), vec!["17", "1"]);
        let tracked = abyss_with(SystemId::OmegaY, "1,6,30,155,575,1046,867", None, Some(6)).unwrap();
        let selected = tracked.summary.abyss.as_ref().unwrap();
        assert_eq!(selected.tracked, Some(6));
        for address in [(2, 2), (3, 6), (5, 6), (8, 2), (10, 6)] {
            assert!(selected.tracked_cells.contains(&address));
        }
        assert!(!report.svg.contains("abyss-leg-"));
        assert!(!report.svg.contains("stroke-dasharray"));
        assert_eq!(svg_lines(&report.svg, "abyss-difference-").len(), 106);
        // The leg from 19 stays vertical past 82 and only turns below 112.
        let path = attr(svg_line(&report.svg, "abyss-difference-5-6-subtrahend"), "d");
        let points: Vec<_> =
            path.split_whitespace().map(|s| s.trim_start_matches(['M', 'L']).parse::<f64>().unwrap()).collect();
        let coord = |cell, axis| attr(svg_line(&report.svg, cell), axis).parse::<f64>().unwrap();
        assert_eq!(points.len(), 6);
        assert_eq!(points[0], coord("abyss-cell-2-2", "x"));
        assert_eq!(points[0], points[2]);
        assert!(points[3] > coord("abyss-cell-4-4", "y"));
        assert_eq!(points[4], coord("abyss-cell-5-6", "x"));
        assert!(points[5] < coord("abyss-cell-5-6", "y"));
    }

    #[test]
    fn wide_one_y_levels_are_kept_as_decimal_strings() {
        let report = abyss(SystemId::OneY, "1,4294967297").unwrap();
        assert_eq!(report.summary.cells.len(), 2);
        assert_eq!(report.summary.levels, vec!["1".to_string(), "4294967297".to_string()]);
        assert_eq!(report.summary.cells[1][0], "4294967297");
    }

    #[test]
    fn zero_y_block_marks_candidate_relation_and_tape_moments() {
        let record = DiagramBlock {
            root: Some(1),
            active_row: Some(0),
            width: Some(2),
            good: vec!["()".to_string(), "(2)".to_string()],
            bad: vec!["(5,3,2)".to_string()],
            copies: 1,
            head: Some("(2)".to_string()),
            removed: Some("(3)".to_string()),
            added: vec!["(5,3,2)".to_string()],
            delta: Vec::new(),
            result: "1,2,5,2,5".to_string(),
            candidates: vec![
                BlockCandidate { column: 4, value: "5".to_string(), accepted: false, relation: y::CandidateRelation::Greater },
                BlockCandidate { column: 3, value: "2".to_string(), accepted: true, relation: y::CandidateRelation::Less },
            ],
            rule: None,
            ascended: Vec::new(),
        };
        let report = block(SystemId::ZeroY, googology_rewrite::y::VERSION, Some("1,2,5,3"), &record).unwrap();
        assert_eq!(text_of(svg_line(&report.svg, "block-row-0")), "input");
        assert_eq!(text_of(svg_line(&report.svg, "block-row-1")), "copy");
        assert_eq!(text_of(svg_line(&report.svg, "block-row-2")), "output");
        for (column, value) in ["1", "2", "5", "3"].iter().enumerate() {
            assert_eq!(text_of(svg_line(&report.svg, &format!("block-input-{column}"))), *value);
        }
        for (offset, value) in ["2", "5"].iter().enumerate() {
            let copied = svg_line(&report.svg, &format!("block-copy-{offset}"));
            let output = svg_line(&report.svg, &format!("block-output-{}", 3 + offset));
            assert_eq!(text_of(copied), *value);
            assert_eq!(attr(copied, "x"), attr(output, "x"));
        }
        assert_eq!(text_of(svg_line(&report.svg, "block-pending")), "3");
        assert!(report.svg.contains("block-removed-pending"));
        assert!(!report.svg.contains("block-removed-3"));
        assert!(!report.svg.contains("greater than target"));
        assert!(!report.svg.contains("smaller than target"));
        assert!(!report.svg.contains("before the last copy"));
        assert!(!report.svg.contains("post-copy tape"));
        assert!(!report.svg.contains("final read-back:"));
    }

    #[test]
    fn bms_block_figure_keeps_rule_and_ascended_cells_with_the_record() {
        let record = DiagramBlock {
            root: Some(1),
            active_row: Some(1),
            width: Some(1),
            good: vec!["(0,0)".to_string()],
            bad: vec!["(1,1)".to_string()],
            copies: 3,
            head: None,
            removed: None,
            added: vec!["(1,1)".to_string(), "(2,1)".to_string(), "(3,1)".to_string()],
            delta: vec!["1".to_string(), "0".to_string()],
            result: "(0,0)(1,1)(2,1)(3,1)".to_string(),
            candidates: Vec::new(),
            rule: Some("bms/fundamental-sequence@2".to_string()),
            ascended: vec![DiagramAscendedCell { column: 1, row: 0 }, DiagramAscendedCell { column: 1, row: 1 }],
        };
        let report = block(SystemId::Bms, bms::VERSION, Some("(0,0)(1,1)(2,2)"), &record).unwrap();
        let block = report.summary.block.as_ref().expect("the block figure carries the record");
        assert_eq!(block.root, Some(1));
        assert_eq!(block.active_row, Some(1));
        assert_eq!(block.copies, 3);
        assert_eq!(block.added, record.added);
        assert_eq!(block.delta, record.delta);
        assert_eq!(block.ascended, record.ascended);
        assert_eq!(block.rule, Some("bms/fundamental-sequence@2".to_string()));
        let ids: Vec<_> = report.summary.rules.iter().map(|rule| rule.id.as_str()).collect();
        assert!(ids.contains(&"bms/syntax@2"));
        assert!(ids.contains(&"bms/fundamental-sequence@2"));
        assert!(ids.contains(&"bms/order@2"));
        assert!(!ids.contains(&"bms/order@1"));
        assert_eq!(text_of(svg_line(&report.svg, "block-delta-2-0")), "+1");
        assert!(!report.svg.contains("block-delta-2-1"));
        assert!(svg_line(&report.svg, "block-input-0-r1").contains(">0<"));
        assert!(svg_line(&report.svg, "block-copy-2-r0").contains(">3<"));
        assert!(!report.svg.contains("rule: bms/fundamental-sequence@2"));
        assert!(!report.svg.contains("Delta per row"));
    }

    #[test]
    fn bms_samples_infer_rule_version_from_matrix_height() {
        let multi = samples(
            SystemId::Bms,
            bms::VERSION,
            Some("(0,0)(1,1)(2,2)"),
            &["(0,0)(1,1)(2,1)(3,1)".to_string()],
            &[],
            None,
            &[],
        )
        .unwrap();
        assert_eq!(multi.summary.steps[0].rule, Some("bms/fundamental-sequence@2".to_string()));
        let ids: Vec<_> = multi.summary.rules.iter().map(|rule| rule.id.as_str()).collect();
        assert!(ids.contains(&"bms/syntax@2"));
        assert!(ids.contains(&"bms/fundamental-sequence@2"));
        assert!(ids.contains(&"bms/order@2"));

        let provided = vec!["bms/fundamental-sequence@2".to_string()];
        let requested = samples(
            SystemId::Bms,
            bms::VERSION,
            Some("(0,0)(1,1)(2,2)"),
            &["(0,0)(1,1)(2,1)(3,1)".to_string()],
            &[],
            None,
            &provided,
        )
        .unwrap();
        assert_eq!(requested.summary.steps[0].rule, Some("bms/fundamental-sequence@2".to_string()));
        let requested_ids: Vec<_> = requested.summary.rules.iter().map(|rule| rule.id.as_str()).collect();
        assert_eq!(requested_ids, vec!["bms/syntax@2", "bms/fundamental-sequence@2", "bms/order@2"]);

        let one =
            samples(SystemId::Bms, bms::VERSION, Some("(0)(1)(2)"), &["(0)(1)(1)(1)".to_string()], &[], None, &[]).unwrap();
        assert_eq!(one.summary.steps[0].rule, Some("bms/fundamental-sequence@1".to_string()));
    }

    const ABYSS_FIFTEEN: &str = "1,4,7,10,7,9,4,7,9,13,17,21,17,19,5";
    const ABYSS_EIGHT: &str = "(0,0,0)(1,1,1)(2,2,2)(2,2,0)(3,3,1)(4,2,0)(5,3,1)(3,3,1)";

    fn svg_line<'a>(svg: &'a str, id: &str) -> &'a str {
        let needle = format!("id=\"{id}\"");
        svg.lines().find(|line| line.contains(&needle)).unwrap_or_else(|| panic!("the figure has no node {id}"))
    }

    fn attr<'a>(line: &'a str, name: &str) -> &'a str {
        let needle = format!(" {name}=\"");
        let start = line.find(&needle).unwrap_or_else(|| panic!("the line has no attribute {name}: {line}")) + needle.len();
        let tail = &line[start..];
        let end = tail.find('"').expect("the attribute value is closed");
        &tail[..end]
    }

    fn text_of(line: &str) -> &str {
        let end = line.find("</text>").expect("the line is a text element");
        let start = line[..end].rfind('>').expect("the text element has an opening tag") + 1;
        &line[start..end]
    }

    fn svg_lines<'a>(svg: &'a str, needle: &str) -> Vec<&'a str> {
        svg.lines().filter(|line| line.contains(needle)).collect()
    }

    #[test]
    fn abyss_fixed_cases_keep_their_counts_and_last_column_parents() {
        let plain = abyss(SystemId::ZeroY, ABYSS_FIFTEEN).unwrap();
        let plain_figure = plain.summary.abyss.as_ref().unwrap();
        assert_eq!(plain_figure.tracked, None);
        assert!(plain_figure.tracked_legs.is_empty());
        assert_eq!(svg_lines(&plain.svg, "stroke=\"#bc351d\"").len(), 0);
        let report = abyss_with(SystemId::ZeroY, ABYSS_FIFTEEN, None, Some(14)).unwrap();
        let report_bms = abyss_with(SystemId::Bms, ABYSS_EIGHT, None, Some(7)).unwrap();
        assert_eq!(report.summary.kind, "abyss");
        assert_eq!(report.summary.system, "0-y");
        assert_eq!(report.summary.ruleset, "0-y@1");
        assert_eq!(report.summary.nodes, 60);
        assert_eq!(report.summary.edges, 37);
        assert_eq!(report.summary.cells.len(), 15);
        assert_eq!(report.summary.cells[14].len(), 4);
        assert_eq!(report.summary.parent_rows[14], vec![Some(6), None, None]);
        assert_eq!(report.summary.parent_rows[0], vec![None; 3]);
        let rules: Vec<_> = report.summary.rules.iter().map(|rule| rule.id.as_str()).collect();
        assert_eq!(rules, vec!["0-y/syntax@1", "0-y/order@1"]);
        let figure = report.summary.abyss.as_ref().expect("an abyss figure carries its abyss summary");
        assert_eq!(figure.view, AbyssView::Numbers);
        assert_eq!(figure.row_slots, 4);
        assert_eq!(figure.drawn_numbers, 60);
        assert_eq!(figure.matrix_cells, 45);
        assert_eq!(figure.legs, 37);
        assert_eq!(figure.cells.len(), 4);
        assert!(figure.cells.iter().all(|row| row.len() == 15));
        assert_eq!(figure.cells[3], vec!["1"; 15]);
        assert_eq!(
            figure.tracked_legs,
            vec![AbyssTrackedLeg { depth: 0, child: 14, parent: 6, difference: Some("1".to_string()) }]
        );
        assert_eq!(figure.tracked_cells, vec![(0, 6), (0, 14), (1, 14)]);
        assert!(report.svg.starts_with("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"1151\" height=\"429\""));
        assert_eq!(svg_lines(&report.svg, "data-role=\"edge\"").len(), 37);
        assert_eq!(svg_lines(&report.svg, "data-role=\"node\"").len(), 60);
        assert_eq!(svg_lines(&report.svg, "data-role=\"tick\"").len(), 4);
        let parent_leg = svg_line(&report.svg, "abyss-leg-0-14");
        assert_eq!(attr(parent_leg, "stroke"), "#bc351d");
        assert_eq!(attr(parent_leg, "d"), "M1106 54 L1106 138 L522 54");
        assert_eq!(attr(svg_line(&report.svg, "abyss-cell-1-14"), "fill"), "#bc351d");
        assert_eq!(attr(svg_line(&report.svg, "abyss-cell-1-14"), "font-weight"), "700");
        assert_eq!(attr(svg_line(&report.svg, "abyss-cell-3-14"), "fill"), "#6a7683");
        assert_eq!(attr(svg_line(&report.svg, "abyss-cell-3-14"), "font-weight"), "400");
        assert_eq!(attr(svg_line(&report.svg, "abyss-cell-3-13"), "fill"), "#6a7683");
        assert_eq!(attr(svg_line(&report.svg, "abyss-cell-3-13"), "font-weight"), "400");

        let report = report_bms;
        assert_eq!(report.summary.kind, "abyss");
        assert_eq!(report.summary.system, "bms");
        assert_eq!(report.summary.ruleset, "bms@2");
        assert_eq!(report.summary.nodes, 24);
        assert_eq!(report.summary.edges, 19);
        let rules: Vec<_> = report.summary.rules.iter().map(|rule| rule.id.as_str()).collect();
        assert_eq!(rules, vec!["bms/syntax@2", "bms/fundamental-sequence@2", "bms/order@2"]);
        let figure = report.summary.abyss.as_ref().expect("an abyss figure carries its abyss summary");
        assert_eq!(figure.view, AbyssView::Matrix);
        assert_eq!(figure.row_slots, 4);
        assert_eq!(figure.drawn_numbers, 24);
        assert_eq!(figure.matrix_cells, 24);
        assert_eq!(figure.legs, 19);
        assert_eq!(figure.cells.len(), 3);
        assert_eq!(figure.cells[0], vec!["0", "1", "2", "2", "3", "4", "5", "3"]);
        assert_eq!(figure.cells[1], vec!["0", "1", "2", "2", "3", "2", "3", "3"]);
        assert_eq!(figure.cells[2], vec!["0", "1", "2", "0", "1", "0", "1", "1"]);
        assert_eq!(report.summary.parent_rows[7], vec![Some(3), Some(3), Some(3)]);
        assert_eq!(figure.tracked_legs.len(), 3);
        assert!(figure.tracked_legs.iter().all(|leg| leg.child == 7 && leg.parent == 3 && leg.difference.is_none()));
        assert_eq!(figure.tracked_cells, vec![(0, 3), (0, 7), (1, 3), (1, 7), (2, 3), (2, 7)]);
        assert!(report.svg.starts_with("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"745\" height=\"369\""));
        assert_eq!(svg_lines(&report.svg, "data-role=\"edge\"").len(), 19);
        assert_eq!(svg_lines(&report.svg, "data-role=\"node\"").len(), 24);
        assert_eq!(svg_lines(&report.svg, "data-role=\"tick\"").len(), 4);
        assert_eq!(text_of(svg_line(&report.svg, "abyss-depth-3")), "");
        assert_eq!(text_of(svg_line(&report.svg, "abyss-depth-2")), "2");
        assert!(!report.svg.contains("id=\"abyss-cell-3-7\""));
    }

    #[test]
    fn abyss_paired_views_share_canvas_paths_and_cell_positions() {
        // (system, term, first view, second view, first nodes, second nodes, legs)
        let pairs = [
            (SystemId::ZeroY, ABYSS_FIFTEEN, AbyssView::Numbers, AbyssView::Matrix, 60usize, 45usize, 37usize),
            (SystemId::Bms, ABYSS_EIGHT, AbyssView::Matrix, AbyssView::Numbers, 24, 32, 19),
        ];
        for (system, term, first_view, second_view, first_nodes, second_nodes, legs) in pairs {
            let first = abyss_with(system, term, Some(first_view), None).unwrap();
            let second = abyss_with(system, term, Some(second_view), None).unwrap();
            assert_eq!(first.summary.nodes, first_nodes);
            assert_eq!(second.summary.nodes, second_nodes);
            assert_eq!(first.summary.edges, legs);
            assert_eq!(second.summary.edges, legs);
            assert_eq!(first.svg.lines().next(), second.svg.lines().next());
            assert_eq!(svg_lines(&first.svg, "<path"), svg_lines(&second.svg, "<path"));

            let first_figure = first.summary.abyss.as_ref().unwrap();
            let second_figure = second.summary.abyss.as_ref().unwrap();
            let (numbers, matrix, numbers_svg, matrix_svg) = if first_view == AbyssView::Numbers {
                (first_figure, second_figure, first.svg.as_str(), second.svg.as_str())
            }
            else {
                (second_figure, first_figure, second.svg.as_str(), first.svg.as_str())
            };
            assert_eq!(numbers.cells.len(), matrix.cells.len() + 1);
            assert_eq!(numbers.row_slots, matrix.row_slots);
            assert_eq!(numbers.tracked, matrix.tracked);
            assert_eq!(numbers.structure.parents, matrix.structure.parents);
            for (row, cells) in matrix.cells.iter().enumerate() {
                for column in 0..cells.len() {
                    let number = svg_line(numbers_svg, &format!("abyss-cell-{row}-{column}"));
                    let level = svg_line(matrix_svg, &format!("abyss-cell-{row}-{column}"));
                    for key in ["x", "y", "font-size", "text-anchor"] {
                        assert_eq!(attr(number, key), attr(level, key), "cell ({row},{column}) attribute {key}");
                    }
                }
                let number_label = svg_line(numbers_svg, &format!("abyss-depth-{row}"));
                let level_label = svg_line(matrix_svg, &format!("abyss-depth-{row}"));
                assert_eq!(number_label, level_label);
            }
            let auxiliary = matrix.cells.len();
            assert_eq!(text_of(svg_line(numbers_svg, &format!("abyss-depth-{auxiliary}"))), auxiliary.to_string());
            assert_eq!(text_of(svg_line(matrix_svg, &format!("abyss-depth-{auxiliary}"))), "");
            assert_eq!(svg_lines(numbers_svg, "data-role=\"node\"").len(), numbers.drawn_numbers);
            assert_eq!(svg_lines(matrix_svg, "data-role=\"node\"").len(), matrix.drawn_numbers);
        }
    }

    #[test]
    fn abyss_tracking_marks_the_last_parent_chain() {
        let report = abyss_with(SystemId::Bms, ABYSS_EIGHT, Some(AbyssView::Numbers), Some(7)).unwrap();
        let figure = report.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.view, AbyssView::Numbers);
        assert_eq!(figure.tracked, Some(7));
        let differences: Vec<_> = figure.tracked_legs.iter().map(|leg| leg.difference.clone().unwrap()).collect();
        assert_eq!(differences, vec!["6", "2", "1"]);
        assert!(figure.tracked_legs.iter().all(|leg| leg.child == 7 && leg.parent == 3));
        assert_eq!(figure.tracked_cells.len(), 7);
        assert_eq!(svg_lines(&report.svg, "fill=\"#bc351d\"").len(), 7);
        let red_edges: Vec<_> = svg_lines(&report.svg, "stroke=\"#bc351d\"");
        assert_eq!(red_edges.len(), 3);
        let paths: Vec<_> = red_edges.iter().map(|line| attr(line, "d")).collect();
        assert_eq!(paths, vec!["M700 55 L700 117 L352 55", "M700 153 L700 215 L352 153", "M700 251 L700 313 L352 251"]);
        assert!(red_edges.iter().all(|line| attr(line, "stroke-width") == "3"));

        let matrix = abyss_with(SystemId::Bms, ABYSS_EIGHT, Some(AbyssView::Matrix), Some(7)).unwrap();
        assert_eq!(matrix.summary.abyss.as_ref().unwrap().tracked_cells.len(), 6);
        assert_eq!(svg_lines(&matrix.svg, "fill=\"#bc351d\"").len(), 6);
        let red_edges = svg_lines(&matrix.svg, "stroke=\"#bc351d\"");
        assert_eq!(red_edges.len(), 3);
        let paths: Vec<_> = red_edges.iter().map(|line| attr(line, "d")).collect();
        assert_eq!(paths, vec!["M700 55 L700 117 L352 55", "M700 153 L700 215 L352 153", "M700 251 L700 313 L352 251"]);

        let numbers = abyss_with(SystemId::ZeroY, ABYSS_FIFTEEN, Some(AbyssView::Numbers), Some(14)).unwrap();
        let figure = numbers.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.tracked_legs.len(), 1);
        assert_eq!(figure.tracked_legs[0].difference.as_deref(), Some("1"));
        assert_eq!(figure.tracked_cells.len(), 3);
        assert_eq!(svg_lines(&numbers.svg, "fill=\"#bc351d\"").len(), 3);
        assert_eq!(svg_lines(&numbers.svg, "stroke=\"#bc351d\"").len(), 1);
        assert_eq!(attr(svg_line(&numbers.svg, "abyss-leg-0-14"), "d"), "M1106 54 L1106 138 L522 54");

        let matrix = abyss_with(SystemId::ZeroY, ABYSS_FIFTEEN, Some(AbyssView::Matrix), Some(14)).unwrap();
        let figure = matrix.summary.abyss.as_ref().unwrap();
        assert!(figure.tracked_legs.iter().all(|leg| leg.difference.is_none()));
        assert_eq!(figure.tracked_cells.len(), 2);
        assert_eq!(svg_lines(&matrix.svg, "fill=\"#bc351d\"").len(), 2);
        assert_eq!(svg_lines(&matrix.svg, "stroke=\"#bc351d\"").len(), 1);
    }

    #[test]
    fn abyss_minimal_and_all_ones_words_keep_their_own_shapes() {
        let report = abyss_with(SystemId::ZeroY, "1,2", None, Some(1)).unwrap();
        let figure = report.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.view, AbyssView::Numbers);
        assert_eq!(figure.cells, vec![vec!["1", "2"], vec!["1", "1"]]);
        assert_eq!(figure.row_slots, 2);
        assert_eq!(figure.drawn_numbers, 4);
        assert_eq!(figure.matrix_cells, 2);
        assert_eq!(figure.legs, 1);
        assert_eq!(figure.tracked_legs, vec![AbyssTrackedLeg { depth: 0, child: 1, parent: 0, difference: Some("1".into()) }]);
        assert_eq!(figure.tracked_cells, vec![(0, 0), (0, 1), (1, 1)]);
        assert_eq!((report.summary.nodes, report.summary.edges), (4, 1));
        assert!(report.svg.starts_with("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"223\" height=\"173\""));
        assert_eq!(svg_lines(&report.svg, "data-role=\"edge\"").len(), 1);
        assert_eq!(text_of(svg_line(&report.svg, "abyss-depth-1")), "1");

        let matrix = abyss_with(SystemId::ZeroY, "1,2", Some(AbyssView::Matrix), Some(1)).unwrap();
        let figure = matrix.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.view, AbyssView::Matrix);
        assert_eq!(figure.cells, vec![vec!["0", "1"]]);
        assert_eq!((matrix.summary.nodes, matrix.summary.edges), (2, 1));
        assert_eq!(matrix.svg.lines().next(), report.svg.lines().next());
        assert_eq!(svg_lines(&matrix.svg, "<path"), svg_lines(&report.svg, "<path"));
        assert_eq!(text_of(svg_line(&matrix.svg, "abyss-depth-1")), "");

        let report = abyss(SystemId::ZeroY, "1").unwrap();
        let figure = report.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.view, AbyssView::Numbers);
        assert_eq!(figure.cells, vec![vec!["1"]]);
        assert_eq!(figure.row_slots, 1);
        assert_eq!(figure.legs, 0);
        assert_eq!(figure.matrix_cells, 0);
        assert!(figure.structure.matrix.is_none());
        assert!(!figure.structure.pairable);
        assert_eq!((report.summary.nodes, report.summary.edges), (1, 0));
        assert_eq!(svg_lines(&report.svg, "<path").len(), 0);
        assert_eq!(text_of(svg_line(&report.svg, "abyss-depth-0")), "0");
        let error = GogError::from(abyss_with(SystemId::ZeroY, "1", Some(AbyssView::Matrix), None).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
        assert_eq!(error.params()["option"], serde_json::json!("view"));
    }

    #[test]
    fn abyss_switches_views_only_when_both_readings_exist() {
        let report = abyss(SystemId::Bms, "(0,0,0)(1,0,0)(2,2,2)").unwrap();
        let figure = report.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.view, AbyssView::Matrix);
        assert!(figure.structure.values.is_none());
        assert!(!figure.structure.pairable);
        assert!(figure.structure.pair_block.as_deref().unwrap().contains("k-1"));
        assert_eq!(figure.matrix_cells, 9);
        assert_eq!(figure.legs, 4);
        assert_eq!((report.summary.nodes, report.summary.edges), (9, 4));
        let error =
            GogError::from(abyss_with(SystemId::Bms, "(0,0,0)(1,0,0)(2,2,2)", Some(AbyssView::Numbers), None).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
        assert_eq!(error.params()["option"], serde_json::json!("view"));

        let explicit = abyss_with(SystemId::Bms, ABYSS_EIGHT, None, Some(0)).unwrap();
        let figure = explicit.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.tracked, Some(0));
        assert!(figure.tracked_legs.is_empty());
        assert_eq!(svg_lines(&explicit.svg, "stroke=\"#bc351d\"").len(), 0);
        assert_eq!(svg_lines(&explicit.svg, "fill=\"#bc351d\"").len(), 0);

        let error = GogError::from(abyss_with(SystemId::ZeroY, "1,2", None, Some(2)).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
        assert_eq!(error.params()["option"], serde_json::json!("track"));

        let error = GogError::from(abyss(SystemId::Cnf, "ω").unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramUnsupported);
        assert_eq!(error.params()["system"], serde_json::json!("cnf"));

        let columns = vec!["1"; 65].join(",");
        let error = GogError::from(abyss(SystemId::ZeroY, &columns).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
        assert_eq!(error.params()["option"], serde_json::json!("columns"));
    }

    #[test]
    fn lane_abyss_rejects_a_view_switch_and_tracks_a_visible_column() {
        let error = GogError::from(abyss_with(SystemId::OneY, "1,2,1,3", Some(AbyssView::Matrix), None).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
        assert_eq!(error.params()["option"], serde_json::json!("view"));
        let report = abyss_with(SystemId::OneY, "1,2,1,3", None, Some(3)).unwrap();
        assert_eq!(report.summary.kind, "abyss");
        let figure = report.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.tracked, Some(3));
        assert_eq!(figure.tracked_legs.len(), 1);
        assert_eq!(figure.tracked_legs[0].parent, 2);
        assert!(figure.tracked_cells.contains(&(1, 2)));
        for side in ["minuend", "subtrahend"] {
            assert_eq!(attr(svg_line(&report.svg, &format!("abyss-difference-1-2-{side}")), "stroke"), "#bc351d");
        }
        assert_eq!(figure.difference_legs.len(), 2);
        let tracked_difference =
            figure.difference_legs.iter().find(|leg| leg.depth == 1 && leg.column == 2).expect("the visible difference cell");
        assert_eq!(tracked_difference.minuend.column, Some(3));
        assert_eq!(tracked_difference.subtrahend.column, Some(2));
        assert_eq!(svg_lines(&report.svg, "stroke=\"#bc351d\"").len(), 2);
        assert!(!report.svg.contains("boundary-last"));
        let error = GogError::from(abyss_with(SystemId::OneY, "1,2,1,3", None, Some(99)).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
        assert_eq!(error.params()["option"], serde_json::json!("track"));
    }

    #[test]
    fn lane_abyss_reports_row_truncation_without_losing_the_true_row_count() {
        let rows: Vec<LaneRowData> = (0..26)
            .map(|row| LaneRowData {
                index: row,
                coord: Vec::new(),
                kind: "layer",
                cells: vec![LaneCellData { position: 0, value: format!("v{row}"), parent_position: None, difference: None }],
            })
            .collect();
        let report = sparse_abyss(SparseAbyssInput {
            direction: LayerDirection::Abyss,
            foot: None,
            system: "1-y",
            version: "1",
            input: "1".to_string(),
            normalized: "1".to_string(),
            total_rows: 26,
            rows,
            requested_track: None,
            rules: Vec::new(),
        })
        .unwrap();
        assert!(report.summary.truncated);
        assert_eq!(report.summary.nodes, MAX_MOUNTAIN_LAYERS);
        assert!(report.summary.stop.as_ref().unwrap().message.contains("26 rows exist"));
        assert!(report.svg.contains("abyss-truncated"));
        assert!(!report.svg.contains("v24"));
    }

    #[test]
    fn a_budget_stop_survives_simultaneous_sample_truncation() {
        let inputs: Vec<String> = (0..20).map(|value| format!("s{value}")).collect();
        let stop = DiagramStop {
            code: "budget/exhausted".to_string(),
            message: "budget limit reached after 3 samples".to_string(),
            at_index: Some(3),
        };
        let report =
            samples(SystemId::Cnf, googology_ordinal::cnf::VERSION, Some("ω^2"), &inputs, &[], Some(stop), &[]).unwrap();
        assert!(report.summary.truncated);
        let preserved = report.summary.stop.as_ref().unwrap();
        assert_eq!(preserved.code, "budget/exhausted");
        assert!(preserved.message.contains("budget limit reached"));
        assert!(preserved.message.contains("display clipped"));
        assert!(report.svg.contains("id=\"truncated\""));
        assert!(report.svg.contains("clipped"));
        assert!(report.svg.contains("sample-8-stop"));
        assert!(report.svg.contains("× budget"));
    }

    #[test]
    fn a_continuous_chain_keeps_its_budget_stop_when_display_is_truncated() {
        let mut steps: Vec<DiagramStep> = (0..MAX_CONTINUOUS_STEPS as u64)
            .map(|value| {
                let from = if value == 0 { "ω^2".to_string() } else { format!("t{value}") };
                let result = format!("t{}", value + 1);
                step(value, &from, Some(&result), "expanded")
            })
            .collect();
        steps.push(step(
            MAX_CONTINUOUS_STEPS as u64,
            &format!("t{MAX_CONTINUOUS_STEPS}"),
            Some("budget reached"),
            "budget-exhausted",
        ));
        let report = reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap();
        assert!(report.summary.truncated);
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "budget/exhausted");
        assert_eq!(report.summary.steps.len(), MAX_CONTINUOUS_STEPS as usize);
        assert!(report.svg.contains("id=\"truncated\""));
        assert!(report.svg.contains("clipped"));
    }

    #[test]
    fn bms_block_figure_is_layered_and_never_claims_a_nonzero_delta_is_verbatim() {
        let record = DiagramBlock {
            root: Some(1),
            good: vec!["(0,0)".to_string()],
            bad: vec!["(1,1)".to_string()],
            copies: 3,
            head: None,
            removed: Some("(2,2)".to_string()),
            added: vec!["(1,1)".to_string(), "(2,1)".to_string(), "(3,1)".to_string()],
            delta: vec!["1".to_string(), "0".to_string()],
            result: "(0,0)(1,1)(2,1)(3,1)".to_string(),
            active_row: Some(1),
            width: Some(1),
            candidates: Vec::new(),
            rule: Some("bms/fundamental-sequence@2".to_string()),
            ascended: vec![DiagramAscendedCell { column: 1, row: 0 }],
        };
        let report = block(SystemId::Bms, "2", Some("(0,0)(1,1)(2,2)"), &record).unwrap();
        assert_eq!(report.summary.kind, "block");
        assert_eq!(report.summary.active_row, Some(1));
        assert!(report.summary.rules.iter().any(|rule| rule.id == "bms/fundamental-sequence@2"));
        assert_eq!(text_of(svg_line(&report.svg, "block-delta-2-0")), "+1");
        assert!(!report.svg.contains("block-delta-2-1"));
        assert!(report.svg.contains("block-copy-group-0"));
        assert!(report.svg.contains("block-copy-group-1"));
        assert!(report.svg.contains("block-copy-group-2"));
        assert_eq!(text_of(svg_line(&report.svg, "block-copy-group-1")), "k=1");
        assert_eq!(text_of(svg_line(&report.svg, "block-input-2-r0")), "2");
        assert_eq!(text_of(svg_line(&report.svg, "block-input-2-r1")), "2");
        assert_eq!(text_of(svg_line(&report.svg, "block-output-3-r0")), "3");
        assert_eq!(text_of(svg_line(&report.svg, "block-output-3-r1")), "1");
        assert!(report.svg.contains("block-removed-2"));
        assert!(!report.svg.contains("bms/fundamental-sequence@2"));
        assert!(!report.svg.contains("copy 0"));
        assert!(!report.svg.contains("Delta per row"));
        assert!(!report.svg.contains("nonzero lift"));
        assert!(!report.svg.contains("copied verbatim"));
        assert!(!report.svg.contains("removed tail:"));
        assert!(!report.svg.contains("final read-back:"));
    }

    #[test]
    fn pss_block_marks_each_second_copy_change_and_does_not_invent_missing_columns() {
        let record = DiagramBlock {
            root: Some(0),
            good: vec![],
            bad: vec!["(0,0)".to_string(), "(1,1)".to_string()],
            copies: 2,
            width: Some(2),
            head: None,
            removed: None,
            added: vec!["(0,0)".to_string(), "(1,1)".to_string(), "(2,0)".to_string(), "(3,1)".to_string()],
            delta: vec!["2".to_string(), "0".to_string()],
            result: "(0,0)(1,1)(2,0)(3,1)".to_string(),
            active_row: Some(0),
            candidates: Vec::new(),
            rule: Some("pss/fundamental-sequence@1".to_string()),
            ascended: vec![],
        };
        let report = block(SystemId::Pss, "1", Some("(0,0)(1,1)(2,1)"), &record).unwrap();
        assert_eq!(text_of(svg_line(&report.svg, "block-delta-2-0")), "+2");
        assert_eq!(text_of(svg_line(&report.svg, "block-delta-3-0")), "+2");
        assert!(!report.svg.contains("block-delta-2-1"));
        assert!(!report.svg.contains("block-delta-3-1"));
        assert_eq!(text_of(svg_line(&report.svg, "block-copy-group-0")), "k=0");
        assert_eq!(text_of(svg_line(&report.svg, "block-copy-group-1")), "k=1");
        let mut missing = record.clone();
        missing.added.clear();
        missing.copies = 2;
        let report = block(SystemId::Pss, "1", Some("(0,0)(1,1)(2,1)"), &missing).unwrap();
        assert!(report.summary.truncated);
        assert!(report.summary.stop.as_ref().unwrap().message.contains("no copy cells are invented"));
        assert!(!report.svg.contains("block-copy-0-r0"));
    }

    #[test]
    fn prss_keeps_independent_parents_and_splits_nested_rails() {
        let report = abyss(SystemId::Prss, "1,2,3,2").unwrap();
        let figure = report.summary.abyss.as_ref().unwrap();
        assert!(figure.difference_legs.is_empty());
        let lanes = figure.lanes.as_ref().unwrap();
        let cell = |column: usize| lanes.rows[0].cells.iter().find(|cell| cell.column == column).unwrap();
        assert_eq!(cell(1).parent, Some(0));
        assert_eq!(cell(2).parent, Some(1));
        assert_eq!(cell(3).parent, Some(0));
        let one = attr(svg_line(&report.svg, "abyss-leg-0-1"), "d");
        let two = attr(svg_line(&report.svg, "abyss-leg-0-2"), "d");
        let three = attr(svg_line(&report.svg, "abyss-leg-0-3"), "d");
        assert_ne!(one, two);
        assert_ne!(two, three);
        assert_ne!(one, three);
    }

    #[test]
    fn r6_wide_integers_do_not_overlap_or_leave_the_canvas() {
        let report = abyss(SystemId::OneY, "1,1000001,1000002").unwrap();
        let width: f64 = attr(report.svg.lines().next().unwrap(), "width").parse().unwrap();
        let x = |id: &str| attr(svg_line(&report.svg, id), "x").parse::<f64>().unwrap();
        let text = |id: &str| text_of(svg_line(&report.svg, id)).to_string();
        let half = |value: &str| text_width(value, 28.0) * 1.08 / 2.0;
        let cells = [text("abyss-cell-0-0"), text("abyss-cell-0-1"), text("abyss-cell-0-2")];
        let centers = [x("abyss-cell-0-0"), x("abyss-cell-0-1"), x("abyss-cell-0-2")];
        for pair in 0..2 {
            assert!(centers[pair + 1] - centers[pair] >= half(&cells[pair]) + half(&cells[pair + 1]) + 8.0);
        }
        assert!(centers[2] + half(&cells[2]) + 8.0 <= width);
        let label = text("abyss-depth-0");
        let label_right = x("abyss-depth-0") + text_width(&label, 18.0) * 1.08;
        assert!(centers[0] - half(&cells[0]) - label_right >= 16.0);
    }
}
