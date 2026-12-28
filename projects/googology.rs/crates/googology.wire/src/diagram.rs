//! 图示（`diagram_*`）在宿主边界上的类型化请求与报告。
//!
//! 图形索引是观察指标，与 `fs` 的 `index` 同宽，因此在线路上保持 `bigint`；
//! 节点、边、列与计数受渲染上限约束，收窄为 `number`。请求侧的 `stop` 与
//! `steps` 是渲染器写出的记录回读，形状与报告侧完全同一份结构。

use googology_engine::diagram::{
    DiagramReport as EngineDiagramReport, DiagramStep as EngineDiagramStep, DiagramStop as EngineDiagramStop,
};
use serde::Deserialize;

use crate::report::{WireBlockExpansion, WireRuleReference};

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
    /// 图族：`mountain` 或 `expansion`。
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
