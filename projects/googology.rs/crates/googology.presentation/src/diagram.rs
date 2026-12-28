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
const INK: Color = Color::rgb(17, 24, 39);
const MUTED: Color = Color::rgb(100, 116, 139);
const GRID: Color = Color::rgb(226, 232, 240);
const EDGE: Color = Color::rgb(100, 116, 139);
const NODE: Color = Color::rgb(37, 99, 235);
const LAST: Color = Color::rgb(185, 28, 28);
const ACCENT: Color = Color::rgb(13, 116, 144);
const PAPER: Color = Color::rgb(255, 255, 255);
const WASH: Color = Color::rgb(241, 245, 249);
const NODE_WASH: Color = Color::rgb(239, 246, 255);
const STOP_WASH: Color = Color::rgb(254, 242, 242);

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

/// 深渊图的结构化摘要。
#[derive(Debug, Clone, Serialize)]
pub struct AbyssSummary {
    /// 当前显示的视图。
    pub view: AbyssView,
    /// 规则层结构：数值行、阶数矩阵、父地址与对读可用性。
    pub structure: abyss::Abyss,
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
    /// 当前视图实际绘制的数字个数。
    pub drawn_numbers: usize,
    /// 有效矩阵格数。
    pub matrix_cells: usize,
    /// 父关系（腿）总数。
    pub legs: usize,
}

/// 渲染某个记法系统的默认深渊图视图。
///
/// 0-Y 默认数值视图，BMS 默认矩阵原序；`track` 缺省追踪末列。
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
    match system {
        SystemId::ZeroY | SystemId::Bms => abyss_figure(system, term, view, track),
        SystemId::Pss | SystemId::Prss | SystemId::OneY | SystemId::OmegaY => {
            if view.is_some() {
                return Err(DiagramError::invalid_option(
                    "view",
                    "this system has one abyss reading; switchable numbers/matrix views exist only for 0-y and bms",
                ));
            }
            match system {
                SystemId::Pss => pss_abyss(term, track),
                SystemId::Prss => prss_abyss(term, track),
                SystemId::OneY => one_y_abyss(term, track),
                SystemId::OmegaY => omega_y_abyss(term, track),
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
) -> std::result::Result<DiagramReport, DiagramError> {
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
            kind: "abyss",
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
                cells: Vec::new(),
                row_slots: 0,
                tracked: None,
                tracked_legs: Vec::new(),
                tracked_cells: Vec::new(),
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

    let tracked = {
        let column = track.unwrap_or(columns - 1);
        if column >= columns {
            return Err(DiagramError::invalid_option("track", format!("track column {column} is outside 0..{columns}")));
        }
        Some(column)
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
    let baseline = |row: usize| top_baseline + row as f64 * pitch;
    let attach = |row: usize| baseline(row) + 8.0;
    let elbow = |row: usize| baseline(row + 1) - font;

    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    if let Some(row) = active_row {
        scene.push(label(
            "abyss-active-row",
            width - 20.0,
            26.0,
            format!("active row {row}"),
            12.0,
            ABYSS_MUTED,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let line_width = if compact { 2.1 } else { 1.8 };
    let tracked_width = 3.0;
    for depth in 0..structure.depths {
        for column in 0..columns {
            let Some(parent) = structure.parents[depth][column]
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
        for depth in 0..structure.depths {
            if let Some(parent) = structure.parents[depth][column] {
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
        kind: "abyss",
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
            cells,
            row_slots,
            tracked,
            tracked_legs,
            tracked_cells,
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
    if !matches!(system, SystemId::Bms | SystemId::Pss | SystemId::Prss | SystemId::ZeroY) {
        return Err(DiagramError::unsupported(
            system.as_str(),
            "the block expansion figure is declared for bms, pss, prss and 0-y records",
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
    if matches!(system, SystemId::Nat | SystemId::Goodstein) {
        return Err(DiagramError::unsupported(
            system.as_str(),
            "the system has no fundamental-sequence rule, so it has no continuous expansion to draw",
        ));
    }
    chain_figure(system, version, source, steps)
}

// -------------------------------------------------------------------------
// 山图
// -------------------------------------------------------------------------

fn pss_abyss(term: &str, track: Option<usize>) -> std::result::Result<DiagramReport, DiagramError> {
    let parsed = pss::parse(term).map_err(GogError::from)?;
    let normalized = parsed.display();
    let total = parsed.columns.len();
    let drawn = total.min(MAX_MOUNTAIN_COLUMNS);
    let table = pss::parent_table(&parsed);
    let cells: Vec<Vec<String>> =
        parsed.columns.iter().take(drawn).map(|column| vec![column[0].to_string(), column[1].to_string()]).collect();
    let parent_rows: Vec<Vec<Option<u32>>> =
        (0..drawn).map(|column| (0..2).map(|row| table[row][column].map(|p| p as u32)).collect()).collect();
    let levels: Vec<String> = parsed.columns.iter().take(drawn).map(|column| column[0].to_string()).collect();
    let parents: Vec<Option<usize>> = table[0].iter().take(drawn).copied().collect();
    draw_lanes(LaneFigure {
        system: SystemId::Pss.as_str(),
        version: pss::VERSION,
        heading: "Abyss view · PSS",
        subtitle_kind: "pair sequence system · two rows".to_string(),
        input: term.to_string(),
        normalized,
        cells: &cells,
        parent_rows: &parent_rows,
        row_count: 2,
        total_rows: 2,
        active_row: None,
        total_columns: total,
        requested_track: track,
        rules: vec![notation_rule("pss/syntax@1"), notation_rule("pss/order@1")],
        levels,
        parents,
        note: None,
    })
}

fn prss_abyss(term: &str, track: Option<usize>) -> std::result::Result<DiagramReport, DiagramError> {
    let parsed = prss::parse(term).map_err(GogError::from)?;
    let normalized = parsed.display();
    let total = parsed.entries.len();
    let drawn = total.min(MAX_MOUNTAIN_COLUMNS);
    let cells: Vec<Vec<String>> = parsed.entries.iter().take(drawn).map(|value| vec![value.to_string()]).collect();
    let parents: Vec<Option<usize>> = (0..drawn).map(|column| parsed.parent(column)).collect();
    let parent_rows: Vec<Vec<Option<u32>>> = parents.iter().map(|parent| vec![parent.map(|value| value as u32)]).collect();
    let levels: Vec<String> = parsed.entries.iter().take(drawn).map(|value| value.to_string()).collect();
    draw_lanes(LaneFigure {
        system: SystemId::Prss.as_str(),
        version: prss::VERSION,
        heading: "Abyss view · PrSS",
        subtitle_kind: "primitive sequence system · one row".to_string(),
        input: term.to_string(),
        normalized,
        cells: &cells,
        parent_rows: &parent_rows,
        row_count: 1,
        total_rows: 1,
        active_row: None,
        total_columns: total,
        requested_track: track,
        rules: vec![notation_rule("prss/syntax@1"), notation_rule("prss/order@1")],
        levels,
        parents,
        note: None,
    })
}

/// 稀疏车道里的一个节点：原始位置、文本值与车道内父下标。
struct SparseCell {
    position: isize,
    value: String,
    parent: Option<usize>,
}

/// 稀疏车道排布结果：格子、各行父址、首层条目、首层父引用、总列数与可见列数。
type SparseLayout = (Vec<Vec<String>>, Vec<Vec<Option<u32>>>, Vec<String>, Vec<Option<usize>>, usize, usize);

/// 按原始位置把多条车道排布到全局列：缺位保留，跨层对齐按原位置；
/// 父下标是车道内局部序号，这里只按原位置映射到全局列，不回推父链。
/// 超过 `max_columns` 时只保留按原始位置排序后的前若干列，同时返回真实总列数。
fn sparse_lane_layout(lanes: &[Vec<SparseCell>], max_columns: usize) -> SparseLayout {
    let lane_count = lanes.len();
    let mut positions: Vec<isize> = lanes.iter().flat_map(|lane| lane.iter().map(|cell| cell.position)).collect();
    positions.sort_unstable();
    positions.dedup();
    let total_columns = positions.len();
    let drawn = total_columns.min(max_columns);
    let visible = &positions[..drawn];
    let col_of = |position: isize| visible.binary_search(&position).ok();
    let mut cells: Vec<Vec<String>> = (0..drawn).map(|_| vec![String::new(); lane_count]).collect();
    let mut parent_rows: Vec<Vec<Option<u32>>> = (0..drawn).map(|_| vec![None; lane_count]).collect();
    for (lane_index, lane) in lanes.iter().enumerate() {
        for cell in lane {
            let Some(col) = col_of(cell.position)
            else {
                continue;
            };
            cells[col][lane_index] = cell.value.clone();
            let parent_col = cell.parent.and_then(|parent| col_of(lane[parent].position));
            parent_rows[col][lane_index] = parent_col.map(|parent| parent as u32);
        }
    }
    let levels: Vec<String> = lanes
        .first()
        .map(|lane| {
            visible
                .iter()
                .map(|&position| {
                    lane.iter().find(|cell| cell.position == position).map(|cell| cell.value.clone()).unwrap_or_default()
                })
                .collect()
        })
        .unwrap_or_default();
    let parents: Vec<Option<usize>> = lanes
        .first()
        .map(|lane| {
            visible
                .iter()
                .map(|&position| lane.iter().find(|cell| cell.position == position).and_then(|cell| cell.parent))
                .collect()
        })
        .unwrap_or_default();
    (cells, parent_rows, levels, parents, total_columns, drawn)
}

fn one_y_abyss(term: &str, track: Option<usize>) -> std::result::Result<DiagramReport, DiagramError> {
    let view = one_y::mountain_view(term).map_err(GogError::from)?;
    let total_layers = view.layers.len();
    let layer_count = total_layers.min(MAX_MOUNTAIN_LAYERS);
    let lanes: Vec<Vec<SparseCell>> = view
        .layers
        .iter()
        .take(layer_count)
        .map(|layer| {
            layer
                .iter()
                .map(|cell| SparseCell { position: cell.position, value: cell.value.to_string(), parent: cell.parent })
                .collect()
        })
        .collect();
    let (cells, parent_rows, levels, parents, total_columns, drawn_columns) = sparse_lane_layout(&lanes, MAX_MOUNTAIN_COLUMNS);
    let mut note = "1-Y abyss: lanes are drawn top to bottom, layer 0 is the input word (the bottom of the mountain); an edge joins a cell to its parent in the same layer".to_string();
    if total_layers > layer_count {
        note.push_str(&format!(" (showing first {layer_count} of {total_layers} layers)"));
    }
    if total_columns > drawn_columns {
        note.push_str(&format!(" (showing first {drawn_columns} of {total_columns} columns)"));
    }
    draw_lanes(LaneFigure {
        system: SystemId::OneY.as_str(),
        version: one_y::VERSION,
        heading: "Abyss view · 1-y",
        subtitle_kind: "official whY mountain construction · layers listed top to bottom".to_string(),
        input: term.to_string(),
        normalized: view.normalized,
        cells: &cells,
        parent_rows: &parent_rows,
        row_count: layer_count,
        total_rows: total_layers,
        active_row: None,
        total_columns,
        requested_track: track,
        rules: vec![notation_rule("1-y/syntax@1"), notation_rule("1-y/order@1")],
        levels,
        parents,
        note: Some(note),
    })
}

fn omega_y_abyss(term: &str, track: Option<usize>) -> std::result::Result<DiagramReport, DiagramError> {
    let view = omega_y::mountain_view(term).map_err(GogError::from)?;
    let total_slices = view.slices.len();
    let slice_count = total_slices.min(MAX_MOUNTAIN_LAYERS);
    let lanes: Vec<Vec<SparseCell>> = view
        .slices
        .iter()
        .take(slice_count)
        .map(|slice| {
            slice
                .leaves
                .iter()
                .map(|leaf| SparseCell { position: leaf.position, value: leaf.value.to_string(), parent: leaf.parent })
                .collect()
        })
        .collect();
    let (cells, parent_rows, levels, parents, total_columns, drawn_columns) = sparse_lane_layout(&lanes, MAX_MOUNTAIN_COLUMNS);
    let mut note = format!(
        "w-y abyss: {} dim-1 contour slices in reference DFS order (outer dimension {}); lanes are drawn top to bottom; only within-slice parent links whose both endpoints are in the visible window are drawn",
        total_slices, view.dimension
    );
    if total_slices > slice_count {
        note.push_str(&format!(" (showing first {slice_count} of {total_slices} slices)"));
    }
    if total_columns > drawn_columns {
        note.push_str(&format!(" (showing first {drawn_columns} of {total_columns} columns)"));
    }
    draw_lanes(LaneFigure {
        system: SystemId::OmegaY.as_str(),
        version: omega_y::VERSION,
        heading: "Abyss view · w-y",
        subtitle_kind: "official StudyAndExpandSequence nested mountain · dim-1 contour slices".to_string(),
        input: term.to_string(),
        normalized: view.normalized,
        cells: &cells,
        parent_rows: &parent_rows,
        row_count: slice_count,
        total_rows: total_slices,
        active_row: None,
        total_columns,
        requested_track: track,
        rules: vec![notation_rule("w-y/syntax@1"), notation_rule("w-y/order@1")],
        levels,
        parents,
        note: Some(note),
    })
}

struct LaneFigure<'a> {
    system: &'a str,
    version: &'a str,
    heading: &'a str,
    subtitle_kind: String,
    input: String,
    normalized: String,
    cells: &'a [Vec<String>],
    parent_rows: &'a [Vec<Option<u32>>],
    row_count: usize,
    total_rows: usize,
    active_row: Option<u32>,
    total_columns: usize,
    requested_track: Option<usize>,
    rules: Vec<RuleReference>,
    levels: Vec<String>,
    parents: Vec<Option<usize>>,
    note: Option<String>,
}

fn draw_lanes(input: LaneFigure<'_>) -> std::result::Result<DiagramReport, DiagramError> {
    let LaneFigure {
        system,
        version,
        heading,
        subtitle_kind,
        input: term,
        normalized,
        cells,
        parent_rows,
        row_count,
        total_rows,
        active_row,
        total_columns,
        requested_track,
        rules,
        levels,
        parents,
        note,
    } = input;
    let rows = row_count.max(1);
    let drawn = cells.len();
    let column_truncated = total_columns > drawn;
    let row_truncated = total_rows > rows;
    let truncated = column_truncated || row_truncated;
    let tracked = match requested_track {
        Some(column) if column >= total_columns => {
            return Err(DiagramError::invalid_option("track", format!("track column {column} is outside 0..{total_columns}")));
        }
        Some(column) if column >= drawn => {
            return Err(DiagramError::invalid_option(
                "track",
                format!("track column {column} is outside the displayed range 0..{drawn}"),
            ));
        }
        Some(column) => Some(column),
        None if !column_truncated => total_columns.checked_sub(1),
        None => None,
    };
    let width = 760.0f64.max(128.0 + drawn.saturating_sub(1) as f64 * 84.0);
    let lane = 92.0f64;
    let top = 112.0f64;
    let left = 70.0f64;
    let right = 28.0f64;
    let plot_width = width - left - right;
    let plot_height = rows as f64 * lane;
    let height = top + plot_height + 152.0;

    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    scene.push(title("title", 32.0, 36.0, heading));
    scene.push(label(
        "subtitle",
        32.0,
        58.0,
        format!("{system}@{version} · {subtitle_kind} · {normalized} · {drawn} columns"),
        12.0,
        MUTED,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    if let Some(note) = &note {
        scene.push(label(
            "note",
            32.0,
            78.0,
            fit_text(note, width - 64.0, 10.0),
            10.0,
            ACCENT,
            TextAnchor::Start,
            SemanticRole::Label,
        ));
    }
    if truncated {
        let mut parts = Vec::new();
        if column_truncated {
            parts.push(format!("{drawn} of {total_columns} columns"));
        }
        if row_truncated {
            parts.push(format!("{rows} of {total_rows} rows"));
        }
        scene.push(label(
            "truncated",
            width - 28.0,
            36.0,
            format!("truncated: {} drawn", parts.join(", ")),
            10.0,
            LAST,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }
    let x_of = |index: usize| column_x(index, drawn, left, plot_width);

    for row in 0..rows {
        let lane_top = top + row as f64 * lane;
        let baseline = lane_top + 78.0;
        scene.push(line(
            &format!("grid-row-{row}"),
            Point::new(left - 8.0, baseline),
            Point::new(left + plot_width + 8.0, baseline),
            GRID,
            1.0,
            None,
            SemanticRole::Axis,
        ));
        scene.push(label(
            &format!("row-{row}-label"),
            left - 14.0,
            lane_top + lane / 2.0 + 4.0,
            format!("row {row}"),
            10.0,
            MUTED,
            TextAnchor::End,
            SemanticRole::Tick,
        ));
        if active_row == Some(row as u32) {
            scene.push(box_node(
                &format!("active-row-{row}"),
                left - 6.0,
                lane_top + 4.0,
                plot_width + 12.0,
                lane - 6.0,
                Some(WASH),
                Some(ACCENT),
                Some([5.0, 4.0]),
                8.0,
                SemanticRole::Cluster,
            ));
            scene.push(label(
                &format!("active-row-{row}-label"),
                left + plot_width,
                lane_top + 14.0,
                format!("active row {row}"),
                10.0,
                ACCENT,
                TextAnchor::End,
                SemanticRole::Label,
            ));
        }
        let max_value = (0..drawn)
            .filter_map(|column| cells[column].get(row))
            .filter_map(|text| text.parse::<f64>().ok())
            .fold(0.0f64, f64::max)
            .max(1.0);
        let y_of = |column: usize| -> f64 {
            let value =
                cells.get(column).and_then(|cell| cell.get(row)).and_then(|text| text.parse::<f64>().ok()).unwrap_or(0.0);
            lane_top + 74.0 - (value / max_value).clamp(0.0, 1.0) * 46.0
        };
        for (column, cell) in cells.iter().enumerate().take(drawn) {
            let Some(_) = cell.get(row).filter(|text| !text.is_empty())
            else {
                continue;
            };
            let Some(parent) = parent_rows.get(column).and_then(|line| line.get(row)).copied().flatten()
            else {
                continue;
            };
            let parent = parent as usize;
            if parent >= drawn || parent >= column {
                continue;
            }
            let tracked_edge = Some(column) == tracked;
            scene.push(line(
                &format!("edge-r{row}-c{column}"),
                Point::new(x_of(parent), y_of(parent)),
                Point::new(x_of(column), y_of(column)),
                if tracked_edge { LAST } else { EDGE },
                if tracked_edge { 2.0 } else { 1.5 },
                None,
                SemanticRole::Edge,
            ));
        }
    }

    if let Some(column) = tracked {
        if column > 0 {
            let boundary = x_of(column) - 30.0;
            scene.push(line(
                "boundary-last",
                Point::new(boundary, top - 8.0),
                Point::new(boundary, top + plot_height - 4.0),
                ACCENT,
                1.2,
                Some([4.0, 4.0]),
                SemanticRole::Cluster,
            ));
        }
    }
    else if column_truncated {
        let cutoff = left + plot_width + 20.0;
        scene.push(line(
            "display-cutoff",
            Point::new(cutoff, top - 8.0),
            Point::new(cutoff, top + plot_height - 4.0),
            MUTED,
            1.2,
            Some([4.0, 4.0]),
            SemanticRole::Cluster,
        ));
        scene.push(label(
            "display-cutoff-label",
            cutoff,
            top - 14.0,
            "display window (not the end)",
            9.0,
            MUTED,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let mut edges = 0usize;
    let mut nodes = 0usize;
    for column in 0..drawn {
        let is_tracked = Some(column) == tracked;
        for row in 0..rows {
            let Some(value) = cells[column].get(row).filter(|text| !text.is_empty())
            else {
                continue;
            };
            nodes += 1;
            let max_value = (0..drawn)
                .filter_map(|other| cells[other].get(row))
                .filter_map(|text| text.parse::<f64>().ok())
                .fold(0.0f64, f64::max)
                .max(1.0);
            let lane_top = top + row as f64 * lane;
            let y = lane_top + 74.0 - (value.parse::<f64>().unwrap_or(0.0) / max_value).clamp(0.0, 1.0) * 46.0;
            let x = x_of(column);
            let fill = if is_tracked { LAST } else { NODE };
            scene.push(
                SceneNode::new(NodeKind::Ellipse {
                    center: Point::new(x, y),
                    radii: Size::new(12.0, 12.0),
                    style: ShapeStyle::filled(fill),
                })
                .with_id(format!("cell-r{row}-c{column}"))
                .with_role(SemanticRole::Node),
            );
            scene.push(label(
                &format!("cell-r{row}-c{column}-value"),
                x,
                y + 3.5,
                fit_text(value, 22.0, 9.0),
                9.0,
                PAPER,
                TextAnchor::Middle,
                SemanticRole::Label,
            ));
            if let Some(parent) = parent_rows.get(column).and_then(|line| line.get(row)).copied().flatten() {
                let parent = parent as usize;
                if parent < drawn && parent < column {
                    edges += 1;
                }
            }
        }
        scene.push(label(
            &format!("column-{column}-name"),
            x_of(column),
            top + plot_height + 12.0,
            format!("c{column}"),
            10.0,
            INK,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
        let parent_text = parent_rows
            .get(column)
            .map(|line| {
                let parts: Vec<String> = line
                    .iter()
                    .enumerate()
                    .filter_map(|(row, parent)| parent.map(|value| format!("r{row}:p={value}")))
                    .collect();
                if parts.is_empty() { "p=—".to_string() } else { parts.join(" ") }
            })
            .unwrap_or_else(|| "p=—".to_string());
        let column_step = if drawn > 1 { plot_width / (drawn - 1) as f64 } else { plot_width };
        scene.push(label(
            &format!("column-{column}-parent"),
            x_of(column),
            top + plot_height + 27.0,
            fit_text(&parent_text, (column_step - 6.0).max(30.0), 9.0),
            9.0,
            MUTED,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }

    legend(
        &mut scene,
        height,
        &[
            (
                LegendMark::Dot(NODE),
                "each row is a lane: nodes show that row's entry, vertical position is relative within the lane; height is not ordinal size",
            ),
            (
                LegendMark::Line,
                "edge within a row: parent = rightmost earlier column (per that row's rule) with a smaller entry; each row has its own parent chain",
            ),
            (
                LegendMark::Dot(LAST),
                "red column: the tracked column (default: the true last column when fully shown); per-column labels list parents in every row",
            ),
        ],
    );

    let mut stop_message = Vec::new();
    if column_truncated {
        stop_message.push(format!("{total_columns} columns exist and the figure draws the first {drawn}"));
    }
    if row_truncated {
        stop_message.push(format!("{total_rows} rows exist and the figure draws the first {rows}"));
    }
    let stop = truncated.then(|| DiagramStop {
        code: "diagram/truncated".to_string(),
        message: stop_message.join("; "),
        at_index: Some(if column_truncated { drawn as u64 } else { rows as u64 }),
    });
    let summary = DiagramSummary {
        kind: "abyss",
        mode: None,
        system: system.to_string(),
        ruleset: format!("{system}@{version}"),
        input: term,
        normalized,
        nodes,
        edges,
        drawn: DiagramRange { from: 0, to: drawn.saturating_sub(1) as u64, count: drawn as u32 },
        truncated,
        stop,
        rules,
        levels,
        parents,
        steps: Vec::new(),
        cells: cells.to_vec(),
        parent_rows: parent_rows.to_vec(),
        active_row,
        block: None,
        abyss: None,
    };
    render(scene, summary)
}

// -------------------------------------------------------------------------
// 块展开图（只读记录，不执行展开）
// -------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn block_figure(
    system: SystemId,
    version: &str,
    input: Option<&str>,
    record: &DiagramBlock,
) -> std::result::Result<DiagramReport, DiagramError> {
    let heading = "Block expansion view";
    let system_id = system.as_str();
    let label_text = input.unwrap_or("").to_string();
    let block_rule = record.rule.clone().unwrap_or_else(|| resolve_fs_rule(system, &[], Some(&label_text), &[]));
    let normalized = record.result.clone();

    let mut original: Vec<String> = record.good.iter().chain(record.bad.iter()).cloned().collect();
    if let Some(removed) = &record.removed {
        original.extend(split_columns(removed));
    }
    else if let Some(text) = input {
        // Legacy BMS records did not carry the removed tail; the supplied input can
        // still name it when the recorded good+bad prefix matches the input columns.
        let supplied = split_columns(text);
        if supplied.len() > original.len() && supplied.starts_with(&original) {
            original = supplied;
        }
    }
    let good_len = record.good.len();
    let bad_len = record.bad.len();
    let copy_width = if bad_len == 0 { 1 } else { bad_len };
    let max_added = 12usize;
    let added_shown = record.added.len().min(max_added);
    let added_truncated = record.added.len() > added_shown;
    let final_tokens = split_columns(&normalized);
    let max_final = 12usize;
    let final_shown = final_tokens.len().min(max_final);
    let final_truncated = final_tokens.len() > final_shown;
    let truncated = added_truncated || final_truncated;

    let box_w = 82.0f64;
    let box_h = 46.0f64;
    let gap = 10.0f64;
    let group_gap = 24.0f64;
    let label_x = 32.0f64;
    let content_x = 164.0f64;
    let max_cols = original.len().max(added_shown).max(final_shown).max(1);
    let row_width = max_cols as f64 * (box_w + gap) - gap + if original.len() > good_len + bad_len { group_gap } else { 0.0 };
    let longest_candidate =
        record.candidates.iter().map(|candidate| text_width(&candidate_text(candidate), 11.0)).fold(0.0f64, f64::max);
    let width = 760.0f64.max(content_x + row_width + 44.0).max((longest_candidate + 132.0).min(1400.0));

    let original_top = 120.0f64;
    let rule_top = 208.0f64;
    let rule_h = 80.0f64;
    let copies_top = rule_top + rule_h + 44.0;
    let final_top = copies_top + box_h + 72.0;
    let facts_top = final_top + box_h + 48.0;
    let candidate_step = 28.0f64;
    let facts_end = facts_top + 40.0 + record.candidates.len() as f64 * candidate_step;
    let height = (facts_end + 112.0).max(560.0);

    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    scene.push(title("title", 32.0, 36.0, heading));
    scene.push(label(
        "subtitle",
        32.0,
        58.0,
        fit_text(
            &format!(
                "{system_id}@{version} · {} · root={} active_row={} width={} copies={}",
                if label_text.is_empty() { record.result.clone() } else { label_text.clone() },
                record.root.map_or_else(|| "—".to_string(), |value| value.to_string()),
                record.active_row.map_or_else(|| "—".to_string(), |value| value.to_string()),
                record.width.map_or_else(|| "—".to_string(), |value| value.to_string()),
                record.copies
            ),
            width - 64.0,
            12.0,
        ),
        12.0,
        MUTED,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    if truncated {
        scene.push(label(
            "truncated",
            width - 28.0,
            36.0,
            "truncated: block columns clipped to the drawn range".to_string(),
            10.0,
            LAST,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let mut drawn_boxes = 0usize;
    let draw_token_box = |scene: &mut DisplayScene,
                          id: &str,
                          token: &str,
                          x: f64,
                          y: f64,
                          width: f64,
                          fill: Color,
                          stroke: Color,
                          dash: Option<[f64; 2]>,
                          sublabel: Option<String>,
                          sublabel_color: Color| {
        scene.push(box_node(id, x, y, width, box_h, Some(fill), Some(stroke), dash, 8.0, SemanticRole::Node));
        scene.push(label(
            &format!("{id}-text"),
            x + width / 2.0,
            y + box_h / 2.0 + 4.0,
            fit_text(token, width - 10.0, 11.0),
            11.0,
            INK,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
        if let Some(sublabel) = sublabel {
            scene.push(label(
                &format!("{id}-name"),
                x + width / 2.0,
                y - 7.0,
                sublabel,
                9.0,
                sublabel_color,
                TextAnchor::Middle,
                SemanticRole::Label,
            ));
        }
    };

    // 1. Original matrix: good / bad / removed tail.
    scene.push(label(
        "original-label",
        label_x,
        original_top + 28.0,
        "original matrix",
        12.0,
        INK,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    scene.push(label(
        "good-label",
        content_x,
        original_top - 10.0,
        format!("good ({good_len})"),
        9.0,
        MUTED,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    if bad_len > 0 {
        let bad_x = content_x + (good_len as f64) * (box_w + gap);
        scene.push(label(
            "bad-label",
            bad_x,
            original_top - 10.0,
            format!("bad / copy template ({bad_len})"),
            9.0,
            ACCENT,
            TextAnchor::Start,
            SemanticRole::Label,
        ));
    }
    let mut cursor = content_x;
    for (index, token) in original.iter().enumerate() {
        let (fill, stroke, dash, sub, sub_color) = if index < good_len {
            (WASH, EDGE, None, Some("good".to_string()), MUTED)
        }
        else if index < good_len + bad_len {
            (NODE_WASH, ACCENT, None, Some("bad".to_string()), ACCENT)
        }
        else {
            (STOP_WASH, LAST, Some([5.0, 4.0]), Some("removed".to_string()), LAST)
        };
        if index == good_len + bad_len {
            cursor += group_gap;
        }
        draw_token_box(
            &mut scene,
            &format!("original-{index}"),
            token,
            cursor,
            original_top,
            box_w,
            fill,
            stroke,
            dash,
            sub,
            sub_color,
        );
        drawn_boxes += 1;
        cursor += box_w + gap;
    }
    if original.is_empty() {
        scene.push(label(
            "original-empty",
            content_x,
            original_top + 28.0,
            "no columns recorded".to_string(),
            11.0,
            MUTED,
            TextAnchor::Start,
            SemanticRole::Label,
        ));
    }
    if let Some(root) = record.root {
        if good_len > 0 && root >= good_len && root < good_len + bad_len {
            let root_x = content_x + (root as f64) * (box_w + gap) - gap * 0.5;
            scene.push(line(
                "root-divider",
                Point::new(root_x, original_top - 18.0),
                Point::new(root_x, original_top + box_h + 8.0),
                ACCENT,
                1.6,
                Some([4.0, 3.0]),
                SemanticRole::Cluster,
            ));
            scene.push(label(
                "root-label",
                root_x,
                original_top - 34.0,
                format!("root c{root}"),
                10.0,
                ACCENT,
                TextAnchor::Middle,
                SemanticRole::Label,
            ));
        }
    }
    if let Some(removed) = &record.removed {
        scene.push(label(
            "removed-note",
            width - 32.0,
            original_top - 34.0,
            format!("removed tail: {removed}"),
            10.0,
            LAST,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    // 2. Copy rule and ascension delta.
    scene.push(label(
        "rule-section-label",
        label_x,
        rule_top + 34.0,
        "copy rule",
        12.0,
        INK,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    scene.push(box_node(
        "rule-card",
        content_x,
        rule_top,
        width - content_x - 32.0,
        rule_h,
        Some(WASH),
        Some(EDGE),
        None,
        10.0,
        SemanticRole::Cluster,
    ));
    let rule_text_w = width - content_x - 56.0;
    let facts = format!(
        "rule: {block_rule} · root c{} · active row {} · width {} · copies {}",
        record.root.map_or_else(|| "—".to_string(), |value| value.to_string()),
        record.active_row.map_or_else(|| "—".to_string(), |value| value.to_string()),
        record.width.map_or_else(|| "—".to_string(), |value| value.to_string()),
        record.copies
    );
    scene.push(label(
        "rule-label",
        content_x + 12.0,
        rule_top + 22.0,
        fit_text(&facts, rule_text_w, 11.0),
        11.0,
        INK,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    if !record.delta.is_empty() {
        let delta_text = format!("Delta per row = ({})", record.delta.join(", "));
        let nonzero = record.delta.iter().any(|value| value.trim() != "0");
        let ascension = if record.ascended.is_empty() {
            String::new()
        }
        else {
            let mut cells: Vec<String> = record.ascended.iter().map(|cell| format!("c{}r{}", cell.column, cell.row)).collect();
            cells.sort();
            format!(" · ascension cells: {}", cells.join(" "))
        };
        scene.push(label(
            "delta-label",
            content_x + 12.0,
            rule_top + 42.0,
            fit_text(
                &format!(
                    "{delta_text} · {} · {}",
                    if nonzero { "nonzero lift applied only at ascension cells" } else { "zero lift" },
                    if record.ascended.is_empty() {
                        "no ascension cells recorded".to_string()
                    }
                    else {
                        ascension.trim_start_matches(" · ").to_string()
                    }
                ),
                rule_text_w,
                10.0,
            ),
            10.0,
            ACCENT,
            TextAnchor::Start,
            SemanticRole::Label,
        ));
    }
    else {
        scene.push(label(
            "delta-label",
            content_x + 12.0,
            rule_top + 42.0,
            "Delta per row: not recorded; the figure does not claim the copies are verbatim".to_string(),
            10.0,
            MUTED,
            TextAnchor::Start,
            SemanticRole::Label,
        ));
    }
    let mut detail_parts = Vec::new();
    if let Some(head) = &record.head {
        detail_parts.push(format!("new block head {head}"));
    }
    if !record.good.is_empty() {
        detail_parts.push(format!("good = {}", record.good.join("")));
    }
    if !record.bad.is_empty() {
        detail_parts.push(format!("copy template = {}", record.bad.join("")));
    }
    if detail_parts.is_empty() {
        detail_parts.push("good = (empty)".to_string());
    }
    scene.push(label(
        "template-label",
        content_x + 12.0,
        rule_top + 62.0,
        fit_text(&detail_parts.join(" · "), rule_text_w, 10.0),
        10.0,
        MUTED,
        TextAnchor::Start,
        SemanticRole::Label,
    ));

    // 3. Copies with their own copy number.
    scene.push(label("copies-label", label_x, copies_top + 28.0, "copies", 12.0, INK, TextAnchor::Start, SemanticRole::Label));
    if record.added.is_empty() {
        scene.push(label(
            "copies-empty",
            content_x,
            copies_top + 28.0,
            "no appended columns (copies = 0)".to_string(),
            11.0,
            MUTED,
            TextAnchor::Start,
            SemanticRole::Label,
        ));
    }
    else {
        // One connector from the rule card to the copy row.
        let connector_x = content_x + box_w / 2.0;
        scene.push(line(
            "rule-to-copies",
            Point::new(connector_x, rule_top + rule_h),
            Point::new(connector_x, copies_top - 18.0),
            EDGE,
            1.5,
            None,
            SemanticRole::Edge,
        ));
        let mut groups_marked = std::collections::BTreeSet::new();
        let mut cursor = content_x;
        for (index, token) in record.added.iter().take(added_shown).enumerate() {
            let copy_index = index / copy_width;
            let copy_end = ((copy_index + 1) * copy_width).min(added_shown);
            if groups_marked.insert(copy_index) {
                let group_start = content_x + (copy_index * copy_width) as f64 * (box_w + gap);
                let group_span = (copy_end - copy_index * copy_width) as f64 * (box_w + gap) - gap;
                scene.push(label(
                    &format!("copy-{copy_index}-label"),
                    group_start + group_span / 2.0,
                    copies_top - 8.0,
                    format!("copy {copy_index}"),
                    9.0,
                    ACCENT,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
            }
            draw_token_box(
                &mut scene,
                &format!("added-{index}"),
                token,
                cursor,
                copies_top,
                box_w,
                NODE_WASH,
                NODE,
                None,
                None,
                ACCENT,
            );
            drawn_boxes += 1;
            cursor += box_w + gap;
        }
        if added_truncated {
            scene.push(label(
                "added-truncated",
                width - 32.0,
                copies_top + 28.0,
                format!("… +{} more appended columns (record total {})", record.added.len() - added_shown, record.added.len()),
                10.0,
                LAST,
                TextAnchor::End,
                SemanticRole::Label,
            ));
        }
        let groups_total = if record.added.is_empty() { 0 } else { record.added.len().div_ceil(copy_width) };
        if groups_total as u64 != record.copies {
            scene.push(label(
                "copies-count-note",
                content_x,
                copies_top + box_h + 16.0,
                format!(
                    "record copies = {}; appended columns in record = {} ({} copy group(s)); both are shown as recorded",
                    record.copies,
                    record.added.len(),
                    groups_total
                ),
                9.0,
                MUTED,
                TextAnchor::Start,
                SemanticRole::Label,
            ));
        }
    }

    // 4. Final read-back matrix.
    scene.push(label(
        "final-label",
        label_x,
        final_top + 28.0,
        "final result",
        12.0,
        INK,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    scene.push(line(
        "copies-to-final",
        Point::new(content_x + box_w / 2.0, copies_top + box_h + 24.0),
        Point::new(content_x + box_w / 2.0, final_top - 14.0),
        EDGE,
        1.5,
        None,
        SemanticRole::Edge,
    ));
    if final_tokens.is_empty() {
        draw_token_box(
            &mut scene,
            "final-0",
            &normalized,
            content_x,
            final_top,
            (width - content_x - 44.0).min(360.0),
            WASH,
            EDGE,
            None,
            None,
            MUTED,
        );
        drawn_boxes += 1;
    }
    else if final_tokens.len() <= max_final {
        for (index, token) in final_tokens.iter().enumerate() {
            draw_token_box(
                &mut scene,
                &format!("final-{index}"),
                token,
                content_x + index as f64 * (box_w + gap),
                final_top,
                box_w,
                WASH,
                EDGE,
                None,
                None,
                MUTED,
            );
            drawn_boxes += 1;
        }
    }
    else {
        draw_token_box(
            &mut scene,
            "final-0",
            &normalized,
            content_x,
            final_top,
            width - content_x - 44.0,
            WASH,
            EDGE,
            None,
            Some(format!("first {final_shown} of {} tokens recorded; full text shown", final_tokens.len())),
            MUTED,
        );
        drawn_boxes += 1;
    }
    scene.push(label(
        "result-label",
        content_x,
        final_top + box_h + 24.0,
        fit_text(&format!("final read-back: {normalized}"), width - content_x - 40.0, 12.0),
        12.0,
        INK,
        TextAnchor::Start,
        SemanticRole::Label,
    ));

    // 5. Candidate chain (evaluated on the post-copy tape, before tail removal).
    let mut facts_y = facts_top;
    scene.push(label("tape-label", label_x, facts_y, "candidate columns", 12.0, INK, TextAnchor::Start, SemanticRole::Label));
    facts_y += 22.0;
    if record.candidates.is_empty() {
        scene.push(label(
            "candidates-empty",
            label_x,
            facts_y,
            "no candidate chain recorded for this block".to_string(),
            10.0,
            MUTED,
            TextAnchor::Start,
            SemanticRole::Label,
        ));
    }
    for (index, candidate) in record.candidates.iter().enumerate() {
        let y = facts_y + index as f64 * candidate_step;
        let color = if candidate.accepted { ACCENT } else { LAST };
        let verdict = candidate_text(candidate);
        scene.push(line(
            &format!("candidate-{index}-mark"),
            Point::new(38.0, y - 4.0),
            Point::new(58.0, y - 4.0),
            color,
            1.6,
            if candidate.accepted { None } else { Some([4.0, 3.0]) },
            if candidate.accepted { SemanticRole::Edge } else { SemanticRole::Cluster },
        ));
        scene.push(label(
            &format!("candidate-{index}-text"),
            68.0,
            y,
            verdict,
            11.0,
            color,
            TextAnchor::Start,
            SemanticRole::Label,
        ));
        if candidate.accepted {
            scene.push(label(
                "parent-edge",
                68.0,
                y + 14.0,
                format!("parent edge: c{} → tail", candidate.column),
                9.0,
                ACCENT,
                TextAnchor::Start,
                SemanticRole::EdgeLabel,
            ));
        }
    }

    legend(
        &mut scene,
        height,
        &[
            (
                LegendMark::Dot(NODE),
                "top to bottom: original (good / bad / removed) → copy rule, delta and ascension → numbered copies → final result",
            ),
            (
                LegendMark::Dot(LAST),
                "dashed red: removed tail or a rejected candidate; accepted candidates are the only parent edges",
            ),
            (LegendMark::Line, "the figure draws only this supplied record; no expansion is executed while drawing"),
        ],
    );

    let mut rules = resolve_expansion_rules(system, &[], Some(&label_text), &[]);
    if let Some(rule) = &record.rule {
        if !rules.iter().any(|reference| &reference.id == rule) {
            rules.insert(0, notation_rule(rule));
        }
    }
    let summary = DiagramSummary {
        kind: "block",
        mode: Some("block"),
        system: system.as_str().to_string(),
        ruleset: format!("{system_id}@{version}", system_id = system.as_str()),
        input: label_text,
        normalized,
        nodes: drawn_boxes + record.candidates.len(),
        edges: usize::from(record.root.is_some()) + record.candidates.iter().filter(|candidate| candidate.accepted).count(),
        drawn: DiagramRange { from: 0, to: 0, count: 0 },
        truncated,
        stop: truncated.then(|| DiagramStop {
            code: "diagram/truncated".to_string(),
            message: format!(
                "the block record has {} appended columns and {} result tokens; the figure clips long rows",
                record.added.len(),
                final_tokens.len()
            ),
            at_index: Some(added_shown.max(final_shown) as u64),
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

fn relation_label(relation: y::CandidateRelation) -> &'static str {
    match relation {
        y::CandidateRelation::Less => "smaller than target",
        y::CandidateRelation::Equal => "equal to target",
        y::CandidateRelation::Greater => "greater than target",
        y::CandidateRelation::Unknown => "relation unknown (legacy record)",
    }
}

fn candidate_text(candidate: &BlockCandidate) -> String {
    let relation = relation_label(candidate.relation);
    if candidate.accepted {
        format!(
            "candidate c{}: value {} · {} · accepted → root {} (post-copy tape, before tail removal; evaluated before the last copy is appended; final parent edge)",
            candidate.column, candidate.value, relation, candidate.column
        )
    }
    else {
        format!(
            "candidate c{}: value {} · {} · rejected (post-copy tape, before tail removal; evaluated before the last copy is appended; not drawn as a parent edge)",
            candidate.column, candidate.value, relation
        )
    }
}

// -------------------------------------------------------------------------
// 展开
// -------------------------------------------------------------------------

enum Sample {
    Term { text: String, index: u64 },
    Stop { label: String, detail: String },
}

enum ChainNode {
    Term(String),
    Stop { label: String, detail: String },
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
    let mut figures: Vec<Sample> = drawn_samples
        .iter()
        .enumerate()
        .map(|(position, text)| Sample::Term { text: text.clone(), index: index_of(position) })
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
    if let Some(stop) = &stop {
        let (label, step_status) = match stop.code.as_str() {
            "budget/exhausted" => ("budget exhausted", Some("budget-exhausted")),
            "rule/not-applicable" => ("not applicable", Some("not-applicable")),
            "operation/aborted" => ("cancelled", Some("cancelled")),
            "resource/output-limit" => ("resource limit", Some("resource-limit")),
            _ => ("truncated", None),
        };
        if let Some(status) = step_status {
            steps.push(DiagramStep {
                index: stop.at_index.unwrap_or(drawn_count as u64),
                from: normalized.clone(),
                result: None,
                rule: None,
                status: status.to_string(),
            });
        }
        figures.push(Sample::Stop { label: label.to_string(), detail: stop.message.clone() });
    }
    let truncated = was_truncated;

    let count = figures.len();
    let width = 760.0f64.max(96.0 + count as f64 * 150.0 + count.saturating_sub(1) as f64 * 28.0);
    let height = 470.0;
    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    scene.push(title("title", 32.0, 36.0, "Fundamental-sequence samples"));
    let index_list = steps
        .iter()
        .filter(|step| step.status == "expanded")
        .map(|step| format!("[{}]", step.index))
        .collect::<Vec<_>>()
        .join(" ");
    scene.push(label(
        "subtitle",
        32.0,
        58.0,
        format!(
            "{} · {normalized} · sampled at {index_list} from the same term (each sample keeps its original index)",
            format_args!("{system_id}@{version}", system_id = system.as_str()),
        ),
        12.0,
        MUTED,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    if truncated {
        scene.push(label(
            "truncated",
            width - 32.0,
            36.0,
            format!("truncated: {drawn_count} of {requested} samples drawn"),
            10.0,
            LAST,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let root_y = 118.0;
    let root_width = (text_width(&normalized, 13.0) + 32.0).clamp(120.0, 300.0);
    scene.push(box_node(
        "term-root",
        (width - root_width) / 2.0,
        root_y - 23.0,
        root_width,
        46.0,
        Some(WASH),
        Some(EDGE),
        None,
        10.0,
        SemanticRole::Node,
    ));
    scene.push(label(
        "term-root-text",
        width / 2.0,
        root_y + 5.0,
        normalized.clone(),
        13.0,
        INK,
        TextAnchor::Middle,
        SemanticRole::Label,
    ));
    scene.push(label(
        "term-root-note",
        width / 2.0,
        root_y - 36.0,
        "α (same input for every edge)",
        10.0,
        MUTED,
        TextAnchor::Middle,
        SemanticRole::Label,
    ));

    let child_y = 300.0;
    let box_width = ((width - 96.0 - (count as f64 - 1.0) * 24.0) / count as f64).clamp(90.0, 170.0);
    let first = 48.0 + box_width / 2.0;
    let last = width - 48.0 - box_width / 2.0;
    for (offset, sample) in figures.iter().enumerate() {
        let center = child_center(offset, count, first, last);
        let index = match sample {
            Sample::Term { index, .. } => *index,
            Sample::Stop { .. } => stop.as_ref().and_then(|value| value.at_index).unwrap_or(offset as u64),
        };
        let top_y = match sample {
            Sample::Term { .. } => child_y - 25.0,
            Sample::Stop { .. } => child_y - 30.0,
        };
        scene.push(line(
            &format!("edge-{offset}"),
            Point::new(width / 2.0, root_y + 23.0),
            Point::new(center, top_y),
            EDGE,
            1.5,
            None,
            SemanticRole::Edge,
        ));
        let tier = (offset % 3) as f64;
        let t = 0.34 + tier * 0.13;
        let label_x = width / 2.0 + (center - width / 2.0) * t;
        let label_y = root_y + 23.0 + (top_y - (root_y + 23.0)) * t + 4.0;
        edge_label(&mut scene, &format!("edge-{offset}-label"), label_x, label_y, format!("[{index}]"), 128.0);

        match sample {
            Sample::Term { text, .. } => {
                scene.push(box_node(
                    &format!("sample-{offset}"),
                    center - box_width / 2.0,
                    child_y - 25.0,
                    box_width,
                    50.0,
                    Some(NODE_WASH),
                    Some(NODE),
                    None,
                    10.0,
                    SemanticRole::Node,
                ));
                scene.push(label(
                    &format!("sample-{offset}-text"),
                    center,
                    child_y + 4.0,
                    fit_text(text, box_width - 16.0, 12.0),
                    12.0,
                    INK,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
            }
            Sample::Stop { label: stop_label, detail } => {
                scene.push(box_node(
                    &format!("sample-{offset}"),
                    center - box_width / 2.0,
                    child_y - 30.0,
                    box_width,
                    60.0,
                    Some(STOP_WASH),
                    Some(LAST),
                    Some([5.0, 4.0]),
                    10.0,
                    SemanticRole::Node,
                ));
                scene.push(label(
                    &format!("sample-{offset}-stop"),
                    center,
                    child_y - 4.0,
                    stop_label.clone(),
                    12.0,
                    LAST,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
                scene.push(label(
                    &format!("sample-{offset}-detail"),
                    center,
                    child_y + 14.0,
                    fit_text(detail, box_width - 16.0, 9.0),
                    9.0,
                    MUTED,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
            }
        }
        scene.push(label(
            &format!("sample-{offset}-name"),
            center,
            child_y + 52.0,
            format!("α[{index}]"),
            10.0,
            MUTED,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }
    if let Some(stop) = &stop {
        scene.push(label(
            "stop-note",
            width / 2.0,
            child_y + 70.0,
            format!("stopped at index {}: {}", stop.at_index.unwrap_or(0), stop.code),
            10.0,
            LAST,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }

    legend(
        &mut scene,
        height,
        &[
            (LegendMark::Dot(NODE), "same α: each child is α[i] for its own original index i; samples do not feed each other"),
            (LegendMark::Line, "edge label [i] = original observation index carried by that sample"),
            (
                LegendMark::Dot(LAST),
                "dashed red = rule stop, budget exhaustion, cancellation or a truncated range; the stop code tells them apart",
            ),
        ],
    );

    let from = steps.first().map(|step| step.index).unwrap_or(0);
    let to = steps.iter().rfind(|step| step.status == "expanded").map(|step| step.index).unwrap_or(from);
    let summary = DiagramSummary {
        kind: "expansion",
        mode: Some("fundamental-sequence"),
        system: system.as_str().to_string(),
        ruleset: format!("{system_id}@{version}", system_id = system.as_str()),
        input,
        normalized,
        nodes: 1 + count,
        edges: count,
        drawn: DiagramRange { from, to, count: drawn_count as u32 },
        truncated,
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
    let mut chain = vec![ChainNode::Term(normalized.clone())];
    for step in drawn_steps {
        match step.status.as_str() {
            "expanded" => chain.push(ChainNode::Term(step.result.clone().unwrap_or_default())),
            "budget-exhausted" => chain.push(ChainNode::Stop {
                label: "budget exhausted".to_string(),
                detail: step.result.clone().unwrap_or_default(),
            }),
            "cancelled" => chain.push(ChainNode::Stop {
                label: "cancelled".to_string(),
                detail: step.result.clone().unwrap_or_else(|| "the operation was aborted before the next step".to_string()),
            }),
            "resource-limit" => chain.push(ChainNode::Stop {
                label: "resource limit".to_string(),
                detail: step.result.clone().unwrap_or_else(|| "the output recorded limit was reached".to_string()),
            }),
            _ => chain
                .push(ChainNode::Stop { label: "not applicable".to_string(), detail: step.result.clone().unwrap_or_default() }),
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

    let count = chain.len();
    let width = 760.0f64.max(64.0 + count as f64 * 150.0 + count.saturating_sub(1) as f64 * 30.0);
    let height = 450.0;
    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    scene.push(title("title", 32.0, 36.0, "Continuous expansion"));
    scene.push(label(
        "subtitle",
        32.0,
        58.0,
        format!(
            "{} · {normalized} · index {} recorded at every step",
            format_args!("{system_id}@{version}", system_id = system.as_str()),
            drawn_steps.first().map_or(0, |step| step.index)
        ),
        12.0,
        MUTED,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    if truncated {
        scene.push(label(
            "truncated",
            width - 32.0,
            36.0,
            format!("truncated: {} of {requested} steps drawn", drawn_steps.len()),
            10.0,
            LAST,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let row_y = 220.0;
    let box_width = ((width - 96.0 - (count as f64 - 1.0) * 30.0) / count as f64).clamp(90.0, 170.0);
    let first = 48.0 + box_width / 2.0;
    let last = width - 48.0 - box_width / 2.0;
    scene.push(label("input-note", first, row_y - 44.0, "input", 10.0, MUTED, TextAnchor::Middle, SemanticRole::Label));

    for (offset, node) in chain.iter().enumerate() {
        let center = child_center(offset, count, first, last);
        if offset > 0 {
            let previous = child_center(offset - 1, count, first, last);
            scene.push(line(
                &format!("edge-{offset}"),
                Point::new(previous + box_width / 2.0, row_y),
                Point::new(center - box_width / 2.0, row_y),
                EDGE,
                1.5,
                None,
                SemanticRole::Edge,
            ));
            edge_label(
                &mut scene,
                &format!("edge-{offset}-label"),
                (previous + center) / 2.0,
                row_y - 12.0 - if offset % 2 == 0 { 0.0 } else { 13.0 },
                format!("[{}]", drawn_steps[offset - 1].index),
                (box_width + 30.0 - 14.0).max(48.0),
            );
        }
        match node {
            ChainNode::Term(text) => {
                scene.push(box_node(
                    &format!("chain-{offset}"),
                    center - box_width / 2.0,
                    row_y - 23.0,
                    box_width,
                    46.0,
                    Some(NODE_WASH),
                    Some(NODE),
                    None,
                    10.0,
                    SemanticRole::Node,
                ));
                scene.push(label(
                    &format!("chain-{offset}-text"),
                    center,
                    row_y + 4.0,
                    fit_text(text, box_width - 16.0, 12.0),
                    12.0,
                    INK,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
            }
            ChainNode::Stop { label: stop_label, detail } => {
                scene.push(box_node(
                    &format!("chain-{offset}"),
                    center - box_width / 2.0,
                    row_y - 28.0,
                    box_width,
                    56.0,
                    Some(STOP_WASH),
                    Some(LAST),
                    Some([5.0, 4.0]),
                    10.0,
                    SemanticRole::Node,
                ));
                scene.push(label(
                    &format!("chain-{offset}-stop"),
                    center,
                    row_y - 4.0,
                    stop_label.clone(),
                    12.0,
                    LAST,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
                scene.push(label(
                    &format!("chain-{offset}-detail"),
                    center,
                    row_y + 13.0,
                    fit_text(detail, box_width - 16.0, 9.0),
                    9.0,
                    MUTED,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
            }
        }
        scene.push(label(
            &format!("chain-{offset}-name"),
            center,
            row_y + 46.0,
            if offset == 0 { "input".to_string() } else { format!("step {offset}") },
            9.0,
            MUTED,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }
    if truncated {
        scene.push(label(
            "truncated-note",
            width / 2.0,
            row_y + 86.0,
            format!(
                "only {} of {requested} supplied steps are drawn; the summary reports truncated=true{}",
                drawn_steps.len(),
                stop.as_ref().map(|stop| format!("; stop: {}", stop.code)).unwrap_or_default()
            ),
            10.0,
            LAST,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }

    legend(
        &mut scene,
        height,
        &[
            (LegendMark::Line, "left to right: the result of each step becomes the input of the next step"),
            (LegendMark::Dot(EDGE), "edge label [i] = observation index used on that step; the summary lists every record"),
            (
                LegendMark::Dot(LAST),
                "dashed red = not applicable, budget exhausted, cancelled or resource limit; a clipped range is marked truncated",
            ),
        ],
    );

    let drawn_from = drawn_steps.first().map_or(0, |step| step.index);
    let drawn_to = drawn_steps.last().map_or(drawn_from, |step| step.index);
    let summary = DiagramSummary {
        kind: "expansion",
        mode: Some("continuous"),
        system: system.as_str().to_string(),
        ruleset: format!("{system_id}@{version}", system_id = system.as_str()),
        input: source.to_string(),
        normalized,
        nodes: count,
        edges: count.saturating_sub(1),
        drawn: DiagramRange { from: drawn_from, to: drawn_to, count: drawn_steps.len() as u32 },
        truncated,
        stop,
        rules: expansion_rules(system),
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
        return provided.iter().map(|id| notation_rule(id)).collect();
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

fn title(id: &str, x: f64, y: f64, content: &str) -> SceneNode {
    let mut node = label(id, x, y, content, 19.0, INK, TextAnchor::Start, SemanticRole::Title);
    if let NodeKind::Text { style, .. } = &mut node.kind {
        style.font_weight = Some(600);
    }
    node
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

#[allow(clippy::too_many_arguments)]
fn box_node(
    id: &str,
    x: f64,
    y: f64,
    width: f64,
    height: f64,
    fill: Option<Color>,
    stroke: Option<Color>,
    dash: Option<[f64; 2]>,
    radius: f64,
    role: SemanticRole,
) -> SceneNode {
    let style =
        ShapeStyle { fill, stroke, stroke_width: if stroke.is_some() { 1.5 } else { 0.0 }, dash, ..ShapeStyle::default() };
    SceneNode::new(NodeKind::RoundedRect { rect: Rect::new(x, y, width, height), radius, style }).with_id(id).with_role(role)
}

fn edge_label(scene: &mut DisplayScene, id: &str, center_x: f64, baseline_y: f64, content: String, max_width: f64) {
    let size = (max_width / text_width(&content, 1.0)).clamp(6.5, 10.0);
    let content = fit_text(&content, (max_width / 0.56 * 1.0).max(max_width), size);
    let width = (text_width(&content, size) + 8.0).min(max_width.max(24.0));
    scene.push(box_node(
        &format!("{id}-bg"),
        center_x - width / 2.0,
        baseline_y - 10.0,
        width,
        14.0,
        Some(PAPER),
        None,
        None,
        3.0,
        SemanticRole::EdgeLabelBackdrop,
    ));
    scene.push(label(id, center_x, baseline_y, content, size, ACCENT, TextAnchor::Middle, SemanticRole::EdgeLabel));
}

enum LegendMark {
    Dot(Color),
    Line,
}

fn legend(scene: &mut DisplayScene, height: f64, rows: &[(LegendMark, &str)]) {
    let first = height - 84.0;
    for (index, (mark, text)) in rows.iter().enumerate() {
        let y = first + index as f64 * 26.0;
        match mark {
            LegendMark::Dot(color) => {
                scene.push(
                    SceneNode::new(NodeKind::Ellipse {
                        center: Point::new(48.0, y - 4.0),
                        radii: Size::new(7.0, 7.0),
                        style: ShapeStyle::filled(*color),
                    })
                    .with_id(format!("legend-{index}-mark"))
                    .with_role(SemanticRole::Legend),
                );
            }
            LegendMark::Line => {
                scene.push(line(
                    &format!("legend-{index}-mark"),
                    Point::new(38.0, y - 4.0),
                    Point::new(58.0, y - 4.0),
                    EDGE,
                    1.6,
                    None,
                    SemanticRole::Legend,
                ));
            }
        }
        scene.push(label(
            &format!("legend-{index}-text"),
            68.0,
            y,
            *text,
            10.0,
            MUTED,
            TextAnchor::Start,
            SemanticRole::Legend,
        ));
    }
}

fn column_x(index: usize, count: usize, left: f64, width: f64) -> f64 {
    if count <= 1 { left + width / 2.0 } else { left + index as f64 * width / (count - 1) as f64 }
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
        let unsupported = reduction(SystemId::Goodstein, "1", "1", &[]).unwrap_err();
        assert_eq!(unsupported.code(), "diagram/unsupported");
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
        assert!(report.svg.contains("stopped at index 0"));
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
        assert!(report.svg.contains("stop-note"));
        assert!(report.svg.contains("truncated:"));
    }

    #[test]
    fn too_many_steps_are_truncated_and_marked() {
        let steps: Vec<DiagramStep> = (0..20).map(|value| step(value, "x", Some("y"), "expanded")).collect();
        let report = reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap();
        assert!(report.summary.truncated);
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "diagram/truncated");
        assert_eq!(report.summary.steps.len(), MAX_CONTINUOUS_STEPS as usize);
        assert_eq!(report.summary.stop.as_ref().unwrap().at_index, Some(MAX_CONTINUOUS_STEPS as u64));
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
        assert!(report.svg.contains("truncated:"));
        assert!(report.svg.contains("display window (not the end)"));
        let columns: Vec<&str> = report.svg.lines().filter(|line| line.contains("-parent\"")).collect();
        assert!(!columns.is_empty());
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
        assert!(report.svg.contains("column-3-name"));
    }

    #[test]
    fn a_pss_mountain_shows_both_row_parent_tables_and_a_nonzero_shift() {
        let report = abyss(SystemId::Pss, "(0,0)(1,1)(2,1)").unwrap();
        assert_eq!(report.summary.system, "pss");
        assert_eq!(report.summary.cells[2], vec!["2".to_string(), "1".to_string()]);
        assert_eq!(report.summary.parent_rows[2], vec![Some(1), Some(0)]);
        assert!(report.svg.contains("row 0") && report.svg.contains("row 1"));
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
        assert_eq!(report.summary.edges, 2, "root edge plus exactly one accepted candidate");
        assert!(report.svg.contains("parent-edge"));
        assert!(report.svg.contains("equal to target"));
        assert!(report.svg.contains("not drawn as a parent edge"));
        assert!(report.svg.contains("final read-back: (0,0)(1,1)(2,1)"));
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
        assert!(report.svg.contains("top to bottom"));
    }

    #[test]
    fn omega_y_mountain_counts_and_aligns_leaves() {
        let report = abyss(SystemId::OmegaY, "1,4,16").unwrap();
        assert_eq!(report.summary.nodes, 12);
        assert_eq!(report.summary.edges, 4);
        assert_eq!(report.summary.cells.len(), 3);
        assert_eq!(report.summary.levels, vec!["1".to_string(), "4".to_string(), "16".to_string()]);
        assert_eq!(report.summary.parent_rows[2][0], Some(1));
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
            active_row: Some(1),
            width: Some(1),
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
        assert!(report.svg.contains("greater than target"));
        assert!(report.svg.contains("smaller than target"));
        assert!(report.svg.contains("before the last copy"));
        assert!(report.svg.contains("post-copy tape, before tail removal"));
        assert!(report.svg.contains("final read-back: 1,2,5,2,5"));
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
        assert!(report.svg.contains("rule: bms/fundamental-sequence@2"));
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
        let report = abyss(SystemId::ZeroY, ABYSS_FIFTEEN).unwrap();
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

        let report = abyss(SystemId::Bms, ABYSS_EIGHT).unwrap();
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
            for row in 0..matrix.cells.len() {
                for column in 0..matrix.cells[row].len() {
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
        let report = abyss_with(SystemId::Bms, ABYSS_EIGHT, Some(AbyssView::Numbers), None).unwrap();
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

        let matrix = abyss_with(SystemId::Bms, ABYSS_EIGHT, Some(AbyssView::Matrix), None).unwrap();
        assert_eq!(matrix.summary.abyss.as_ref().unwrap().tracked_cells.len(), 6);
        assert_eq!(svg_lines(&matrix.svg, "fill=\"#bc351d\"").len(), 6);
        let red_edges = svg_lines(&matrix.svg, "stroke=\"#bc351d\"");
        assert_eq!(red_edges.len(), 3);
        let paths: Vec<_> = red_edges.iter().map(|line| attr(line, "d")).collect();
        assert_eq!(paths, vec!["M700 55 L700 117 L352 55", "M700 153 L700 215 L352 153", "M700 251 L700 313 L352 251"]);

        let numbers = abyss_with(SystemId::ZeroY, ABYSS_FIFTEEN, Some(AbyssView::Numbers), None).unwrap();
        let figure = numbers.summary.abyss.as_ref().unwrap();
        assert_eq!(figure.tracked_legs.len(), 1);
        assert_eq!(figure.tracked_legs[0].difference.as_deref(), Some("1"));
        assert_eq!(figure.tracked_cells.len(), 3);
        assert_eq!(svg_lines(&numbers.svg, "fill=\"#bc351d\"").len(), 3);
        assert_eq!(svg_lines(&numbers.svg, "stroke=\"#bc351d\"").len(), 1);
        assert_eq!(attr(svg_line(&numbers.svg, "abyss-leg-0-14"), "d"), "M1106 54 L1106 138 L522 54");

        let matrix = abyss_with(SystemId::ZeroY, ABYSS_FIFTEEN, Some(AbyssView::Matrix), None).unwrap();
        let figure = matrix.summary.abyss.as_ref().unwrap();
        assert!(figure.tracked_legs.iter().all(|leg| leg.difference.is_none()));
        assert_eq!(figure.tracked_cells.len(), 2);
        assert_eq!(svg_lines(&matrix.svg, "fill=\"#bc351d\"").len(), 2);
        assert_eq!(svg_lines(&matrix.svg, "stroke=\"#bc351d\"").len(), 1);
    }

    #[test]
    fn abyss_minimal_and_all_ones_words_keep_their_own_shapes() {
        let report = abyss(SystemId::ZeroY, "1,2").unwrap();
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

        let matrix = abyss_with(SystemId::ZeroY, "1,2", Some(AbyssView::Matrix), None).unwrap();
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
        let report = abyss_with(SystemId::OneY, "1,2,1,3", None, Some(2)).unwrap();
        assert_eq!(report.summary.kind, "abyss");
        assert!(report.svg.contains("boundary-last"));
        let error = GogError::from(abyss_with(SystemId::OneY, "1,2,1,3", None, Some(99)).unwrap_err());
        assert_eq!(error.code, ErrorCode::DiagramInvalidOption);
        assert_eq!(error.params()["option"], serde_json::json!("track"));
    }

    #[test]
    fn lane_abyss_reports_row_truncation_without_losing_the_true_row_count() {
        let cells: Vec<Vec<String>> = (0..MAX_MOUNTAIN_LAYERS).map(|row| vec![format!("v{row}")]).collect();
        let parent_rows: Vec<Vec<Option<u32>>> = (0..MAX_MOUNTAIN_LAYERS).map(|_| vec![None]).collect();
        let report = draw_lanes(LaneFigure {
            system: "1-y",
            version: "1",
            heading: "Abyss view · 1-y",
            subtitle_kind: "test".to_string(),
            input: "1".to_string(),
            normalized: "1".to_string(),
            cells: &cells,
            parent_rows: &parent_rows,
            row_count: cells.len(),
            total_rows: 26,
            active_row: None,
            total_columns: 1,
            requested_track: None,
            rules: Vec::new(),
            levels: vec!["v0".to_string()],
            parents: vec![None],
            note: Some("test".to_string()),
        })
        .unwrap();
        assert!(report.summary.truncated);
        assert_eq!(report.summary.nodes, MAX_MOUNTAIN_LAYERS);
        assert!(report.summary.stop.as_ref().unwrap().message.contains("26 rows exist"));
        assert!(report.svg.contains("24 of 26 rows"));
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
        assert!(report.svg.contains("truncated:"));
        assert!(report.svg.contains("stopped at index"));
    }

    #[test]
    fn a_continuous_chain_keeps_its_budget_stop_when_display_is_truncated() {
        let mut steps: Vec<DiagramStep> =
            (0..MAX_CONTINUOUS_STEPS as u64).map(|value| step(value, "x", Some("y"), "expanded")).collect();
        steps.push(step(MAX_CONTINUOUS_STEPS as u64, "y", Some("budget reached"), "budget-exhausted"));
        let report = reduction(SystemId::Cnf, googology_ordinal::cnf::VERSION, "ω^2", &steps).unwrap();
        assert!(report.summary.truncated);
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "budget/exhausted");
        assert_eq!(report.summary.steps.len(), MAX_CONTINUOUS_STEPS as usize);
        assert!(report.svg.contains("truncated:"));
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
        assert!(report.svg.contains("bms/fundamental-sequence@2"));
        assert!(report.svg.contains("copy 0"));
        assert!(report.svg.contains("copy 1"));
        assert!(report.svg.contains("copy 2"));
        assert!(report.svg.contains("Delta per row = (1, 0)"));
        assert!(report.svg.contains("nonzero lift"));
        assert!(!report.svg.contains("copied verbatim"));
        assert!(report.svg.contains("removed tail: (2,2)"));
        assert!(report.svg.contains("final read-back: (0,0)(1,1)(2,1)(3,1)"));
    }
}
