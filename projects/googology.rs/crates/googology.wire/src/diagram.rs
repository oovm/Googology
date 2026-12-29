//! 图示（`diagram_*`）在宿主边界上的类型化请求与报告。
//!
//! 图形索引是观察指标，与 `fs` 的 `index` 同宽，因此在线路上保持 `bigint`；
//! 节点、边、列与计数受渲染上限约束，收窄为 `number`。请求侧的 `stop` 与
//! `steps` 是渲染器写出的记录回读，形状与报告侧完全同一份结构。

use googology_engine::diagram::{
    AbyssDifferenceEndpoint as EngineAbyssDifferenceEndpoint, AbyssSummary as EngineAbyssSummary, AbyssView as EngineAbyssView,
    DiagramReport as EngineDiagramReport, DiagramStep as EngineDiagramStep, DiagramStop as EngineDiagramStop,
};
use googology_rewrite::abyss::AbyssValueKind;
use serde::Deserialize;

use crate::report::{WireBlockExpansion, WireRuleReference};

/// 深渊图追踪的一条父关系。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssTrackedLeg {
    /// 深度行号。
    pub depth: u32,
    /// 子列。
    pub child: u32,
    /// 父列。
    pub parent: u32,
    /// 数值视图中的差；矩阵视图没有。
    pub difference: Option<String>,
}

/// 深渊图的一个格地址。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssCellRef {
    /// 行号（数值视图含辅助行）。
    pub row: u32,
    /// 列号。
    pub column: u32,
}

/// 深渊数值视图的一个格。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssValue {
    /// 深度行号。
    pub row: u32,
    /// 列号。
    pub column: u32,
    /// 十进制精确文本。
    pub value: String,
    /// 来源：`explicit`、`unit` 或 `auxiliary`。
    pub kind: String,
}

/// 深渊矩阵或显示行中的一个数字格。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssNumber {
    /// 行号。
    pub row: u32,
    /// 列号。
    pub column: u32,
    /// 十进制文本。
    pub value: String,
}

/// 深渊图的一个父地址。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssParent {
    /// 深度行号。
    pub depth: u32,
    /// 列号。
    pub column: u32,
    /// 父列；没有父项时为空。
    pub parent: Option<u32>,
}

/// 深渊图的规则层结构。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssStructure {
    /// 列数。
    pub columns: u32,
    /// 含父关系的层数。
    pub depths: u32,
    /// 数值视图与矩阵视图是否可对读切换。
    pub pairable: bool,
    /// 规范 BMS 文本；全 1 原词或零矩阵为空。
    pub matrix: Option<String>,
    /// 不能对读的原因。
    pub pair_block: Option<String>,
    /// 数值视图逐格数值；没有经核验的数值读数时为空。
    pub values: Vec<WireAbyssValue>,
    /// 阶数矩阵逐格数值。
    pub levels: Vec<WireAbyssNumber>,
    /// 每层每列的父列地址。
    pub parents: Vec<WireAbyssParent>,
}

/// 差值端点在山脉中的稳定地址。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssDifferenceEndpoint {
    /// 切片/层号。
    pub slice: u32,
    /// 切片/层内叶或单元下标。
    pub leaf: u32,
    /// 原始横向位置。
    pub position: i32,
    /// 对齐后的显示列号；端点不在显示窗口内时为空。
    pub column: Option<u32>,
    /// 十进制数值文本。
    pub value: String,
}

/// 差值单元的两个真实来源端点。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssDifferenceEndpoints {
    /// 被减数（较大的一端）。
    pub minuend: WireAbyssDifferenceEndpoint,
    /// 减数（较小的一端）。
    pub subtrahend: WireAbyssDifferenceEndpoint,
}

/// 一条跨层/跨片作差来源腿。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssDifferenceLeg {
    /// 结果所在深度行。
    pub depth: u32,
    /// 结果所在显示列。
    pub column: u32,
    /// 结果值。
    pub value: String,
    /// 被减数端点。
    pub minuend: WireAbyssDifferenceEndpoint,
    /// 减数端点。
    pub subtrahend: WireAbyssDifferenceEndpoint,
}

/// 深渊稀疏行中的一格。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssLaneCell {
    /// 该行内的原始横向位置。
    pub position: i32,
    /// 对齐后的显示列号。
    pub column: u32,
    /// 十进制数值文本。
    pub value: String,
    /// 同一行内的父列显示地址；没有父项或在窗口外时为空。
    pub parent: Option<u32>,
    /// 差值单元的两个真实来源端点；普通数字为空。
    pub difference: Option<WireAbyssDifferenceEndpoints>,
}

/// 深渊稀疏行中的一个层/切片行。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssLaneRow {
    /// 行序号。
    pub index: u32,
    /// 行种类：`layer`、`slice` 或 `row`。
    pub kind: String,
    /// 显示行标，独立于切片地址。
    pub label: String,
    /// 该行可见的数字格。
    pub cells: Vec<WireAbyssLaneCell>,
}

/// 稀疏原位置深渊图的全部行。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssLanes {
    /// 显示窗口列数。
    pub columns: u32,
    /// 原始总行数。
    pub total_rows: u32,
    /// 是否为原位置稀疏行。
    pub sparse: bool,
    /// 可见行。
    pub rows: Vec<WireAbyssLaneRow>,
}

/// 深渊图的机器可读摘要。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireAbyssSummary {
    /// 当前视图：`numbers`、`matrix` 或 `positions`。
    pub view: String,
    /// 规则层结构。
    pub structure: WireAbyssStructure,
    /// 稀疏原位置行；0-Y/BMS 的配对结构为空。
    pub lanes: Option<WireAbyssLanes>,
    /// 当前视图逐行数字文本。
    pub cells: Vec<WireAbyssNumber>,
    /// 行槽数（含末层辅助槽）。
    pub row_slots: u32,
    /// 红色追踪列。
    pub tracked: Option<u32>,
    /// 被追踪的父关系。
    pub tracked_legs: Vec<WireAbyssTrackedLeg>,
    /// 被红色强化的数字格。
    pub tracked_cells: Vec<WireAbyssCellRef>,
    /// 图中所有差值单元的真实两端来源腿。
    pub difference_legs: Vec<WireAbyssDifferenceLeg>,
    /// 当前视图绘制的数字个数。
    pub drawn_numbers: u32,
    /// 有效矩阵格数。
    pub matrix_cells: u32,
    /// 父关系总数。
    pub legs: u32,
}

fn abyss_view_text(view: EngineAbyssView) -> &'static str {
    match view {
        EngineAbyssView::Numbers => "numbers",
        EngineAbyssView::Matrix => "matrix",
        EngineAbyssView::Positions => "positions",
    }
}

fn abyss_kind_text(kind: AbyssValueKind) -> &'static str {
    match kind {
        AbyssValueKind::Explicit => "explicit",
        AbyssValueKind::Unit => "unit",
        AbyssValueKind::Auxiliary => "auxiliary",
    }
}

fn convert_abyss_endpoint(endpoint: &EngineAbyssDifferenceEndpoint) -> Result<WireAbyssDifferenceEndpoint, String> {
    Ok(WireAbyssDifferenceEndpoint {
        slice: count_of(endpoint.slice, "abyss.difference_legs[].endpoint.slice")?,
        leaf: count_of(endpoint.leaf, "abyss.difference_legs[].endpoint.leaf")?,
        position: i32::try_from(endpoint.position)
            .map_err(|_| "abyss.difference_legs[].endpoint.position is outside i32".to_string())?,
        column: endpoint.column.map(|value| count_of(value, "abyss.difference_legs[].endpoint.column")).transpose()?,
        value: endpoint.value.clone(),
    })
}

impl TryFrom<&EngineAbyssSummary> for WireAbyssSummary {
    type Error = String;

    fn try_from(summary: &EngineAbyssSummary) -> Result<Self, Self::Error> {
        let structure = &summary.structure;
        let mut values = Vec::new();
        if let Some(rows) = &structure.values {
            for (row, line) in rows.iter().enumerate() {
                for (column, cell) in line.iter().enumerate() {
                    values.push(WireAbyssValue {
                        row: count_of(row, "abyss.structure.values[].row")?,
                        column: count_of(column, "abyss.structure.values[].column")?,
                        value: cell.value.clone(),
                        kind: abyss_kind_text(cell.kind).to_string(),
                    });
                }
            }
        }
        let mut levels = Vec::new();
        for (row, line) in structure.levels.iter().enumerate() {
            for (column, value) in line.iter().enumerate() {
                levels.push(WireAbyssNumber {
                    row: count_of(row, "abyss.structure.levels[].row")?,
                    column: count_of(column, "abyss.structure.levels[].column")?,
                    value: value.to_string(),
                });
            }
        }
        let mut parents = Vec::new();
        for (depth, line) in structure.parents.iter().enumerate() {
            for (column, parent) in line.iter().enumerate() {
                parents.push(WireAbyssParent {
                    depth: count_of(depth, "abyss.structure.parents[].depth")?,
                    column: count_of(column, "abyss.structure.parents[].column")?,
                    parent: parent.map(|value| count_of(value, "abyss.structure.parents[].parent")).transpose()?,
                });
            }
        }
        let mut cells = Vec::new();
        for (row, line) in summary.cells.iter().enumerate() {
            for (column, value) in line.iter().enumerate() {
                cells.push(WireAbyssNumber {
                    row: count_of(row, "abyss.cells[].row")?,
                    column: count_of(column, "abyss.cells[].column")?,
                    value: value.clone(),
                });
            }
        }
        let lanes = match &summary.lanes {
            None => None,
            Some(lanes) => Some(WireAbyssLanes {
                columns: count_of(lanes.columns, "abyss.lanes.columns")?,
                total_rows: count_of(lanes.total_rows, "abyss.lanes.total_rows")?,
                sparse: lanes.sparse,
                rows: lanes
                    .rows
                    .iter()
                    .map(|row| {
                        Ok(WireAbyssLaneRow {
                            index: count_of(row.index, "abyss.lanes.rows[].index")?,
                            kind: row.kind.clone(),
                            label: row.label.clone(),
                            cells: row
                                .cells
                                .iter()
                                .map(|cell| {
                                    Ok(WireAbyssLaneCell {
                                        position: i32::try_from(cell.position)
                                            .map_err(|_| "abyss.lanes.rows[].cells[].position is outside i32".to_string())?,
                                        column: count_of(cell.column, "abyss.lanes.rows[].cells[].column")?,
                                        value: cell.value.clone(),
                                        parent: cell
                                            .parent
                                            .map(|value| count_of(value, "abyss.lanes.rows[].cells[].parent"))
                                            .transpose()?,
                                        difference: match &cell.difference {
                                            None => None,
                                            Some(difference) => Some(WireAbyssDifferenceEndpoints {
                                                minuend: convert_abyss_endpoint(&difference.minuend)?,
                                                subtrahend: convert_abyss_endpoint(&difference.subtrahend)?,
                                            }),
                                        },
                                    })
                                })
                                .collect::<Result<Vec<_>, String>>()?,
                        })
                    })
                    .collect::<Result<Vec<_>, String>>()?,
            }),
        };
        Ok(Self {
            view: abyss_view_text(summary.view).to_string(),
            structure: WireAbyssStructure {
                columns: count_of(structure.columns, "abyss.structure.columns")?,
                depths: count_of(structure.depths, "abyss.structure.depths")?,
                pairable: structure.pairable,
                matrix: structure.matrix.clone(),
                pair_block: structure.pair_block.clone(),
                values,
                levels,
                parents,
            },
            lanes,
            cells,
            row_slots: count_of(summary.row_slots, "abyss.row_slots")?,
            tracked: summary.tracked.map(|value| count_of(value, "abyss.tracked")).transpose()?,
            tracked_legs: summary
                .tracked_legs
                .iter()
                .map(|leg| {
                    Ok(WireAbyssTrackedLeg {
                        depth: count_of(leg.depth, "abyss.tracked_legs[].depth")?,
                        child: count_of(leg.child, "abyss.tracked_legs[].child")?,
                        parent: count_of(leg.parent, "abyss.tracked_legs[].parent")?,
                        difference: leg.difference.clone(),
                    })
                })
                .collect::<Result<Vec<_>, String>>()?,
            tracked_cells: summary
                .tracked_cells
                .iter()
                .map(|(row, column)| {
                    Ok(WireAbyssCellRef {
                        row: count_of(*row, "abyss.tracked_cells[].row")?,
                        column: count_of(*column, "abyss.tracked_cells[].column")?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?,
            difference_legs: summary
                .difference_legs
                .iter()
                .map(|leg| {
                    Ok(WireAbyssDifferenceLeg {
                        depth: count_of(leg.depth, "abyss.difference_legs[].depth")?,
                        column: count_of(leg.column, "abyss.difference_legs[].column")?,
                        value: leg.value.clone(),
                        minuend: convert_abyss_endpoint(&leg.minuend)?,
                        subtrahend: convert_abyss_endpoint(&leg.subtrahend)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?,
            drawn_numbers: count_of(summary.drawn_numbers, "abyss.drawn_numbers")?,
            matrix_cells: count_of(summary.matrix_cells, "abyss.matrix_cells")?,
            legs: count_of(summary.legs, "abyss.legs")?,
        })
    }
}

/// 山图中某一列某一行的条目文本。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireDiagramCell {
    /// 列下标。
    pub column: u32,
    /// 行下标。
    pub row: u32,
    /// 该格的条目文本。
    pub value: String,
}

/// 山图中某一列某一行的父地址。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireDiagramParent {
    /// 列下标。
    pub column: u32,
    /// 行下标。
    pub row: u32,
    /// 该行的父列下标；没有父列时为空。
    pub parent: Option<u32>,
}

/// 实际绘制的观察范围。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireDiagramRange {
    /// 首个绘制的观察。
    pub from: u64,
    /// 最后一个绘制的观察。
    pub to: u64,
    /// 已绘制的观察数量。
    pub count: u32,
}

/// 图形在请求范围之前停止的原因。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct WireDiagramStop {
    /// 稳定代码，例如 `rule/not-applicable`。
    pub code: String,
    /// 技术性说明。
    pub message: String,
    /// 无法绘制的观察索引。
    #[js_name = "at_index"]
    pub at_index: Option<u64>,
}

/// 一条边背后的一条展开记录。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct WireDiagramStep {
    /// 该规则使用的观察索引。
    pub index: u64,
    /// 该步的输入文本。
    pub from: String,
    /// 结果文本，当规则展开了输入时。
    pub result: Option<String>,
    /// 产生该结果的规则。
    pub rule: Option<String>,
    /// `expanded`、`not-applicable`、`budget-exhausted`、`cancelled` 或 `resource-limit`。
    /// 后四种是终止记录，只能是 `steps` 的最后一步。
    pub status: String,
}

impl From<&EngineDiagramStep> for WireDiagramStep {
    fn from(step: &EngineDiagramStep) -> Self {
        Self {
            index: step.index,
            from: step.from.clone(),
            result: step.result.clone(),
            rule: step.rule.clone(),
            status: step.status.clone(),
        }
    }
}

impl TryFrom<WireDiagramStep> for EngineDiagramStep {
    type Error = String;

    fn try_from(step: WireDiagramStep) -> Result<Self, Self::Error> {
        Ok(Self { index: step.index, from: step.from, result: step.result, rule: step.rule, status: step.status })
    }
}

impl From<&EngineDiagramStop> for WireDiagramStop {
    fn from(stop: &EngineDiagramStop) -> Self {
        Self { code: stop.code.clone(), message: stop.message.clone(), at_index: stop.at_index }
    }
}

impl TryFrom<WireDiagramStop> for EngineDiagramStop {
    type Error = String;

    fn try_from(stop: WireDiagramStop) -> Result<Self, Self::Error> {
        Ok(Self { code: stop.code, message: stop.message, at_index: stop.at_index })
    }
}

/// 一张已渲染图形的机器可读摘要。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireDiagramSummary {
    /// 图族：`abyss`、`mountain`、`expansion` 或 `block`。
    pub kind: String,
    /// 展开读数，当该图形是一次展开时。
    pub mode: Option<String>,
    /// 记法系统 id。
    pub system: String,
    /// 固定的规则集，写作 `${system}@${version}`。
    pub ruleset: String,
    /// 按传入原样保留的表面文本。
    pub input: String,
    /// 同一系统中的规范文本。
    pub normalized: String,
    /// 已绘制的节点数。
    pub nodes: u32,
    /// 已绘制的边数。
    pub edges: u32,
    /// 实际绘制的观察。
    pub drawn: WireDiagramRange,
    /// 请求范围是否被裁到图形的限制。
    pub truncated: bool,
    /// 图形提前停止的原因。
    pub stop: Option<WireDiagramStop>,
    /// 该图形使用的规则。
    pub rules: Vec<WireRuleReference>,
    /// 山图的列条目，按列索引；十进制文本，避免宽值被 u32 饱和截断。
    pub levels: Vec<String>,
    /// 山图的父引用，按列索引。
    pub parents: Vec<Option<u32>>,
    /// 展开记录，当该图形是一次展开时。
    pub steps: Vec<WireDiagramStep>,
    /// 已绘制列的完整条目（列主序展开，每格一条）。
    pub cells: Vec<WireDiagramCell>,
    /// 已绘制列各行的父地址（列主序展开）。
    pub parent_rows: Vec<WireDiagramParent>,
    /// 展开记录中的活动行。
    pub active_row: Option<u32>,
    /// 块展开记录，当该图形是块展开图时。
    pub block: Option<WireBlockExpansion>,
    /// 深渊图摘要，当该图形是深渊图时。
    pub abyss: Option<WireAbyssSummary>,
}

/// 已渲染的图形及其机器可读摘要。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireDiagramReport {
    /// 确定性的 SVG 文档。
    pub svg: String,
    /// 该图形绘制内容的摘要。
    pub summary: WireDiagramSummary,
}

impl TryFrom<&EngineDiagramReport> for WireDiagramReport {
    type Error = String;

    fn try_from(report: &EngineDiagramReport) -> Result<Self, Self::Error> {
        let summary = &report.summary;
        Ok(Self {
            svg: report.svg.clone(),
            summary: WireDiagramSummary {
                kind: summary.kind.to_string(),
                mode: summary.mode.map(str::to_string),
                system: summary.system.clone(),
                ruleset: summary.ruleset.clone(),
                input: summary.input.clone(),
                normalized: summary.normalized.clone(),
                nodes: count_of(summary.nodes, "summary.nodes")?,
                edges: count_of(summary.edges, "summary.edges")?,
                drawn: WireDiagramRange { from: summary.drawn.from, to: summary.drawn.to, count: summary.drawn.count },
                truncated: summary.truncated,
                stop: summary.stop.as_ref().map(WireDiagramStop::from),
                rules: summary.rules.iter().map(WireRuleReference::from).collect(),
                levels: summary.levels.clone(),
                parents: summary
                    .parents
                    .iter()
                    .map(|parent| parent.map(|value| count_of(value, "summary.parents[]")).transpose())
                    .collect::<Result<_, _>>()?,
                steps: summary.steps.iter().map(WireDiagramStep::from).collect(),
                cells: summary
                    .cells
                    .iter()
                    .enumerate()
                    .flat_map(|(column, rows)| {
                        rows.iter().enumerate().map(move |(row, value)| WireDiagramCell {
                            column: column as u32,
                            row: row as u32,
                            value: value.clone(),
                        })
                    })
                    .collect(),
                parent_rows: summary
                    .parent_rows
                    .iter()
                    .enumerate()
                    .flat_map(|(column, rows)| {
                        rows.iter().enumerate().map(move |(row, parent)| WireDiagramParent {
                            column: column as u32,
                            row: row as u32,
                            parent: *parent,
                        })
                    })
                    .collect(),
                active_row: summary.active_row,
                block: summary.block.as_ref().map(WireBlockExpansion::from),
                abyss: summary.abyss.as_ref().map(WireAbyssSummary::try_from).transpose()?,
            },
        })
    }
}

/// 把 `usize` 计数收窄成线路上公开的 `number` 范围。
fn count_of(value: usize, field: &str) -> Result<u32, String> {
    u32::try_from(value).map_err(|_| format!("{field} does not fit u32: {value}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use googology_engine::diagram::{DiagramRange, DiagramSummary};

    fn summary(steps: Vec<EngineDiagramStep>, stop: Option<EngineDiagramStop>) -> EngineDiagramReport {
        EngineDiagramReport {
            svg: "<svg/>".to_string(),
            summary: DiagramSummary {
                kind: "expansion",
                mode: Some("fundamental-sequence"),
                system: "cnf".to_string(),
                ruleset: "cnf@1".to_string(),
                input: "ω^2".to_string(),
                normalized: "ω^2".to_string(),
                nodes: 4,
                edges: 3,
                drawn: DiagramRange { from: 0, to: u64::MAX, count: 4 },
                truncated: false,
                stop,
                rules: Vec::new(),
                levels: Vec::new(),
                parents: Vec::new(),
                steps,
                cells: Vec::new(),
                parent_rows: Vec::new(),
                active_row: None,
                block: None,
                abyss: None,
            },
        }
    }

    #[test]
    fn wide_observation_indices_survive_the_report() {
        let exact = 9_007_199_254_740_993;
        let report = WireDiagramReport::try_from(&summary(
            vec![EngineDiagramStep {
                index: exact,
                from: "ω".to_string(),
                result: Some("ω+1".to_string()),
                rule: Some("cnf/successor@1".to_string()),
                status: "expanded".to_string(),
            }],
            Some(EngineDiagramStop {
                code: "budget/exhausted".to_string(),
                message: "stop".to_string(),
                at_index: Some(exact + 1),
            }),
        ))
        .unwrap();
        assert_eq!(report.summary.drawn.to, u64::MAX);
        assert_eq!(report.summary.steps[0].index, exact);
        assert_eq!(report.summary.stop.as_ref().unwrap().at_index, Some(exact + 1));
        assert_eq!(report.summary.kind, "expansion");
        assert_eq!(report.summary.mode.as_deref(), Some("fundamental-sequence"));
    }

    #[test]
    fn recorded_steps_round_trip_back_into_the_renderer_shape() {
        let step =
            WireDiagramStep {
                index: 7, from: "ω".to_string(), result: None, rule: None, status: "not-applicable".to_string()
            };
        let back = EngineDiagramStep::try_from(step.clone()).unwrap();
        assert_eq!(back.index, 7);
        assert_eq!(back.status, "not-applicable");
        assert_eq!(WireDiagramStep::from(&back), step);
    }
}
