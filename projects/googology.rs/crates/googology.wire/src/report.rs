//! `fs` 报告在宿主边界上的类型化形状。
//!
//! 结构由能力 crate 的报告映射而来，字段类型就是转换规则：`u64` 在两种宿主上
//! 都表现为 `bigint`，窄整数与字符串保持原样，`Option` 为空时省略该键。
//! 新增字段只需要改这里的类型与用例，不需要再登记字段路径。

use std::collections::HashMap;

use googology_engine::FsReport as EngineFsReport;
use googology_rewrite::{bms::ExpansionRecord, y::{BlockRecord, CandidateRelation}};
use googology_types::{
    budget::BudgetReport as EngineBudget,
    reasoning::{Reason as EngineReason, ReasoningStep as EngineStep, RuleReference as EngineRule, StepKind},
};
use serde_json::Value;

/// 预算快照。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WireBudgetReport {
    /// 总允许额度。
    pub limit: u64,
    /// 已消耗的单位数。
    pub used: u64,
    /// 仍可用的单位数。
    pub remaining: u64,
}

impl From<&EngineBudget> for WireBudgetReport {
    fn from(budget: &EngineBudget) -> Self {
        Self { limit: budget.limit, used: budget.used, remaining: budget.remaining }
    }
}

/// 报告引用的一条规则。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireRuleReference {
    /// 稳定的规则 id，含版本后缀。
    pub id: String,
    /// 规则版本。
    pub version: String,
    /// 适用域。
    pub domain: String,
    /// 规则保持的关系或值。
    pub preserves: String,
}

impl From<&EngineRule> for WireRuleReference {
    fn from(rule: &EngineRule) -> Self {
        Self {
            id: rule.id.clone(),
            version: rule.version.clone(),
            domain: rule.domain.clone(),
            preserves: rule.preserves.clone(),
        }
    }
}

/// 推导中的一步。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireReasoningStep {
    /// 本步使用的规则 id。
    pub rule: String,
    /// 步骤类别，取 kebab-case 稳定值。
    pub kind: String,
    /// 规则拥有的结构化参数；数值以字符串保存，便于跨语言精确回读。
    pub params: HashMap<String, Value>,
}

impl From<&EngineStep> for WireReasoningStep {
    fn from(step: &EngineStep) -> Self {
        Self { rule: step.rule.clone(), kind: step_kind(step.kind).to_string(), params: params_map(&step.params) }
    }
}

/// 未定或不可适用的原因。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireReason {
    /// 稳定的原因代码。
    pub code: String,
    /// 技术性说明。
    pub message: String,
    /// 结构化诊断参数。
    pub params: Option<HashMap<String, Value>>,
}

impl From<&EngineReason> for WireReason {
    fn from(reason: &EngineReason) -> Self {
        Self { code: reason.code.clone(), message: reason.message.clone(), params: reason.params.as_ref().map(params_map) }
    }
}

/// BM4 切分的结构化记录。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireBmsExpansion {
    /// 最后一列的父列（块根）。
    pub root: u32,
    /// 父列之前、保持不变的列。
    pub good: Vec<String>,
    /// 被规则复制的列。
    pub bad: Vec<String>,
    /// 追加的坏部副本数量。
    pub copies: u64,
    /// 按顺序追加的列。
    pub added: Vec<String>,
    /// 规范结果。
    pub result: String,
    /// 多行展开的活动行；一行展开不携带该字段。
    #[js_name = "active_row"]
    pub active_row: Option<u32>,
    /// 多行展开的升迁偏移；一行展开不携带该字段。
    pub delta: Option<Vec<String>>,
    /// 多行展开中被升迁的格（坏部列与行）；未被升迁的格不在其中。
    pub ascended: Vec<WireAscendedCell>,
}

/// 多行 BM4 展开中被升迁的一个格。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq, serde::Deserialize)]
pub struct WireAscendedCell {
    /// 原始矩阵中的列下标（`root + offset`）。
    pub column: u32,
    /// 行下标。
    pub row: u32,
}

/// 选根过程中的一个候选列。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq, serde::Deserialize)]
pub struct WireBlockCandidate {
    /// 候选列下标。
    pub column: u32,
    /// 候选在活动行上的值。
    pub value: String,
    /// 是否成为最终父边；被跳过的候选为 false。
    pub accepted: bool,
    /// 候选值与目标值的大小关系：`less`、`equal`、`greater` 或 `unknown`；旧记录缺省未知。
    #[serde(default)]
    pub relation: String,
}

fn relation_text(relation: CandidateRelation) -> String {
    match relation {
        CandidateRelation::Less => "less".to_string(),
        CandidateRelation::Equal => "equal".to_string(),
        CandidateRelation::Greater => "greater".to_string(),
        CandidateRelation::Unknown => "unknown".to_string(),
    }
}

fn parse_relation(text: &str) -> CandidateRelation {
    match text {
        "less" => CandidateRelation::Less,
        "equal" => CandidateRelation::Equal,
        "greater" => CandidateRelation::Greater,
        _ => CandidateRelation::Unknown,
    }
}

/// 一次块展开的结构化记录（跨系统统一形状）。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq, serde::Deserialize)]
pub struct WireBlockExpansion {
    /// 选出的块根（末项父列）；删尾时为空。
    pub root: Option<u32>,
    /// 活动行。
    pub active_row: Option<u32>,
    /// 坏部宽度。
    pub width: Option<u32>,
    /// 保留区列文本。
    pub good: Vec<String>,
    /// 复制的坏部列文本。
    pub bad: Vec<String>,
    /// 追加副本总数。
    pub copies: u64,
    /// 新块头文本（0-y）。
    pub head: Option<String>,
    /// 被删去的末项/末列文本。
    pub removed: Option<String>,
    /// 按顺序追加的列。
    pub added: Vec<String>,
    /// 各行的升迁偏移文本。
    pub delta: Vec<String>,
    /// 规范结果。
    pub result: String,
    /// 选根候选链。
    pub candidates: Vec<WireBlockCandidate>,
    /// 产生该记录的规则 id；旧记录缺省为未知，不臆断。
    #[serde(default)]
    pub rule: Option<String>,
    /// 多行展开中被升迁的格；一行展开为空。
    #[serde(default)]
    pub ascended: Vec<WireAscendedCell>,
}

impl From<&googology_engine::diagram::DiagramBlock> for WireBlockExpansion {
    fn from(record: &googology_engine::diagram::DiagramBlock) -> Self {
        Self {
            root: record.root.map(|value| value as u32),
            active_row: record.active_row.map(|value| value as u32),
            width: record.width.map(|value| value as u32),
            good: record.good.clone(),
            bad: record.bad.clone(),
            copies: record.copies,
            head: record.head.clone(),
            removed: record.removed.clone(),
            added: record.added.clone(),
            delta: record.delta.clone(),
            result: record.result.clone(),
            candidates: record
                .candidates
                .iter()
                .map(|candidate| WireBlockCandidate {
                    column: candidate.column as u32,
                    value: candidate.value.clone(),
                    accepted: candidate.accepted,
                    relation: relation_text(candidate.relation),
                })
                .collect(),
            rule: record.rule.clone(),
            ascended: record
                .ascended
                .iter()
                .map(|cell| WireAscendedCell { column: cell.column, row: cell.row })
                .collect(),
        }
    }
}

impl From<&WireBlockExpansion> for googology_engine::diagram::DiagramBlock {
    fn from(record: &WireBlockExpansion) -> Self {
        Self {
            root: record.root.map(|value| value as usize),
            active_row: record.active_row.map(|value| value as usize),
            width: record.width.map(|value| value as usize),
            good: record.good.clone(),
            bad: record.bad.clone(),
            copies: record.copies,
            head: record.head.clone(),
            removed: record.removed.clone(),
            added: record.added.clone(),
            delta: record.delta.clone(),
            result: record.result.clone(),
            candidates: record
                .candidates
                .iter()
                .map(|candidate| googology_engine::diagram::BlockCandidate {
                    column: candidate.column as usize,
                    value: candidate.value.clone(),
                    accepted: candidate.accepted,
                    relation: parse_relation(&candidate.relation),
                })
                .collect(),
            rule: record.rule.clone(),
            ascended: record
                .ascended
                .iter()
                .map(|cell| googology_engine::diagram::DiagramAscendedCell {
                    column: cell.column,
                    row: cell.row,
                })
                .collect(),
        }
    }
}

impl TryFrom<&ExpansionRecord> for WireBmsExpansion {
    type Error = String;

    fn try_from(record: &ExpansionRecord) -> Result<Self, Self::Error> {
        let root = u32::try_from(record.root).map_err(|_| format!("bms.root does not fit u32: {}", record.root))?;
        Ok(Self {
            root,
            good: record.good.clone(),
            bad: record.bad.clone(),
            copies: record.copies,
            added: record.added.clone(),
            result: record.result.clone(),
            active_row: record.active_row,
            delta: record.delta.clone(),
            ascended: record
                .ascended
                .as_ref()
                .map(|rows| {
                    rows.iter()
                        .enumerate()
                        .flat_map(|(offset, flags)| {
                            flags.iter().enumerate().filter(|(_, flag)| **flag).map(move |(row, _)| WireAscendedCell {
                                column: (root as usize + offset) as u32,
                                row: row as u32,
                            })
                        })
                        .collect()
                })
                .unwrap_or_default(),
        })
    }
}

/// 0-Y 块复制切分的结构化记录。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireYExpansion {
    /// 末列在活动行上的父列，即块根。
    pub root: u32,
    /// 决定块头的最高有效行。
    pub active_row: u32,
    /// 块宽。
    pub width: u32,
    /// 块根之前保持不变的列。
    pub good: Vec<String>,
    /// 被复制的列。
    pub bad: Vec<String>,
    /// 追加的副本份数。
    pub copies: u64,
    /// 新块头。
    pub head: String,
    /// 按顺序追加的列。
    pub added: Vec<String>,
    /// 读回后的规范词。
    pub result: String,
    /// 从纸带删除的待定末列文本。
    pub removed: Option<String>,
    /// 选根候选链；被拒绝的等值候选带 accepted=false。
    pub candidates: Vec<WireBlockCandidate>,
}

impl From<&BlockRecord> for WireYExpansion {
    fn from(record: &BlockRecord) -> Self {
        Self {
            root: record.root,
            active_row: record.active_row,
            width: record.width,
            good: record.good.clone(),
            bad: record.bad.clone(),
            copies: record.copies,
            head: record.head.clone(),
            added: record.added.clone(),
            result: record.result.clone(),
            removed: record.removed.clone(),
            candidates: record
                .candidates
                .iter()
                .map(|candidate| WireBlockCandidate {
                    column: candidate.column as u32,
                    value: candidate.value.clone(),
                    accepted: candidate.accepted,
                    relation: relation_text(candidate.relation),
                })
                .collect(),
        }
    }
}

impl From<&BlockRecord> for WireBlockExpansion {
    fn from(record: &BlockRecord) -> Self {
        Self {
            root: Some(record.root),
            active_row: Some(record.active_row),
            width: Some(record.width),
            good: record.good.clone(),
            bad: record.bad.clone(),
            copies: record.copies,
            head: Some(record.head.clone()),
            removed: record.removed.clone(),
            added: record.added.clone(),
            delta: Vec::new(),
            result: record.result.clone(),
            candidates: record
                .candidates
                .iter()
                .map(|candidate| WireBlockCandidate {
                    column: candidate.column as u32,
                    value: candidate.value.clone(),
                    accepted: candidate.accepted,
                    relation: relation_text(candidate.relation),
                })
                .collect(),
            rule: Some("0-y/fundamental-sequence@1".to_string()),
            ascended: Vec::new(),
        }
    }
}

/// 一次基本列观察的报告。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireFsReport {
    /// `expanded`、`not-applicable` 或 `budget-exhausted`。
    pub status: String,
    /// 记法系统。
    pub system: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 规范文本。
    pub normalized: String,
    /// 请求的观察指标。
    pub index: u64,
    /// 当状态为 `expanded` 时的展开项。
    pub result: Option<String>,
    /// 预算快照。
    pub budget: WireBudgetReport,
    /// 该次观察所使用的规则。
    pub rules: Vec<WireRuleReference>,
    /// 有序推导。
    pub reasoning: Vec<WireReasoningStep>,
    /// 当没有发生展开时存在。
    pub reason: Option<WireReason>,
    /// 当系统为 `bms` 时的结构化 BM4 切分。
    pub bms: Option<WireBmsExpansion>,
    /// 当系统为 `0-y` 时的结构化块复制切分。
    pub y: Option<WireYExpansion>,
    /// 当系统为 `pss` 或 `prss` 时的结构化块展开记录。
    pub block: Option<WireBlockExpansion>,
}

impl TryFrom<&EngineFsReport> for WireFsReport {
    type Error = String;

    fn try_from(report: &EngineFsReport) -> Result<Self, Self::Error> {
        Ok(Self {
            status: report.status.to_string(),
            system: report.system.clone(),
            input: report.input.clone(),
            normalized: report.normalized.clone(),
            index: report.index,
            result: report.result.clone(),
            budget: WireBudgetReport::from(&report.budget),
            rules: report.rules.iter().map(WireRuleReference::from).collect(),
            reasoning: report.reasoning.iter().map(WireReasoningStep::from).collect(),
            reason: report.reason.as_ref().map(WireReason::from),
            bms: report.bms.as_ref().map(WireBmsExpansion::try_from).transpose()?,
            y: report.y.as_ref().map(WireYExpansion::from),
            block: report.block.as_ref().map(WireBlockExpansion::from),
        })
    }
}

/// 推导步骤类别的稳定 kebab-case 文本。
fn step_kind(kind: StepKind) -> &'static str {
    match kind {
        StepKind::Parse => "parse",
        StepKind::Normalize => "normalize",
        StepKind::Compare => "compare",
        StepKind::Bridge => "bridge",
        StepKind::Convert => "convert",
        StepKind::Expand => "expand",
        StepKind::Reconstruct => "reconstruct",
        StepKind::Evaluate => "evaluate",
        StepKind::Step => "step",
        StepKind::Value => "value",
    }
}

/// 把 JSON 对象参数读成键值映射；非对象按空映射处理。
fn params_map(value: &Value) -> HashMap<String, Value> {
    value.as_object().map(|map| map.iter().map(|(key, item)| (key.clone(), item.clone())).collect()).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;
    use googology_types::reasoning::{Reason as EngineReason, ReasoningStep as EngineStep, RuleReference as EngineRule};

    fn engine_report(copies: u64, root: usize) -> EngineFsReport {
        EngineFsReport {
            status: "expanded",
            system: "bms".to_string(),
            input: "((()))".to_string(),
            normalized: "((()))".to_string(),
            index: u64::MAX,
            result: Some("(())".to_string()),
            budget: EngineBudget { limit: u64::MAX, used: 1, remaining: u64::MAX - 1 },
            rules: vec![EngineRule {
                id: "bms/fundamental-sequence@1".to_string(),
                version: "1".to_string(),
                domain: "bms".to_string(),
                preserves: "ordinal".to_string(),
            }],
            reasoning: vec![EngineStep::new(
                "bms/fundamental-sequence@1",
                StepKind::Expand,
                serde_json::json!({ "index": "9007199254740993" }),
            )],
            reason: Some(EngineReason { code: "rule/not-applicable".to_string(), message: "no".to_string(), params: None }),
            bms: Some(ExpansionRecord {
                root,
                good: vec!["(1)".to_string()],
                bad: vec!["(2)".to_string()],
                copies,
                added: vec!["(2)".to_string()],
                result: "(())".to_string(),
                active_row: None,
                delta: None,
                ascended: None,
            }),
            y: None,
            block: None,
        }
    }

    #[test]
    fn wide_integers_keep_their_exact_values() {
        let report = WireFsReport::try_from(&engine_report(u64::MAX, 7)).unwrap();
        assert_eq!(report.index, u64::MAX);
        assert_eq!(report.budget.limit, u64::MAX);
        assert_eq!(report.budget.remaining, u64::MAX - 1);
        assert_eq!(report.bms.as_ref().unwrap().copies, u64::MAX);
        assert_eq!(report.bms.as_ref().unwrap().root, 7);
        assert_eq!(report.reasoning[0].kind, "expand");
        assert_eq!(report.reasoning[0].params["index"], Value::String("9007199254740993".to_string()));
    }

    #[test]
    fn a_root_that_does_not_fit_u32_is_an_internal_error() {
        let report = engine_report(1, u32::MAX as usize + 1);
        assert!(WireFsReport::try_from(&report).is_err());
    }

    #[test]
    fn relation_round_trips_and_unknown_is_not_equal() {
        for relation in [
            CandidateRelation::Less,
            CandidateRelation::Equal,
            CandidateRelation::Greater,
            CandidateRelation::Unknown,
        ] {
            let text = relation_text(relation);
            assert_eq!(parse_relation(&text), relation);
        }
        // Legacy records and unrecognized values must fall back to Unknown, never Equal.
        assert_eq!(parse_relation(""), CandidateRelation::Unknown);
        assert_eq!(parse_relation("equal-but-legacy"), CandidateRelation::Unknown);
    }

    /// 类型化之后，新增一个嵌套 `u64` 字段只需要改结构定义与用例。
    #[cfg(feature = "native")]
    #[test]
    fn declarations_follow_the_rust_field_types() {
        use wae::{TsType, TypeDecl};

        let mut declarations = Vec::<TypeDecl>::new();
        WireFsReport::declarations(&mut declarations);
        let budget = declarations.iter().find(|decl| decl.name == "WireBudgetReport").unwrap();
        assert!(budget.text.contains("limit: bigint"), "{}", budget.text);
        assert!(budget.text.contains("used: bigint"), "{}", budget.text);
        let bms = declarations.iter().find(|decl| decl.name == "WireBmsExpansion").unwrap();
        assert!(bms.text.contains("root: number"), "{}", bms.text);
        assert!(bms.text.contains("copies: bigint"), "{}", bms.text);
        assert!(bms.text.contains("active_row?: number"), "{}", bms.text);
        let report = declarations.iter().find(|decl| decl.name == "WireFsReport").unwrap();
        assert!(report.text.contains("index: bigint"), "{}", report.text);
        assert!(report.text.contains("bms?: WireBmsExpansion"), "{}", report.text);
        assert!(report.text.contains("y?: WireYExpansion"), "{}", report.text);
        let y = declarations.iter().find(|decl| decl.name == "WireYExpansion").unwrap();
        assert!(y.text.contains("root: number"), "{}", y.text);
        assert!(y.text.contains("activeRow: number"), "{}", y.text);
        assert!(y.text.contains("width: number"), "{}", y.text);
        assert!(y.text.contains("copies: bigint"), "{}", y.text);
        let block = declarations.iter().find(|decl| decl.name == "WireBlockExpansion").unwrap();
        assert!(block.text.contains("rule?: string"), "{}", block.text);
        assert!(block.text.contains("ascended: Array<WireAscendedCell>"), "{}", block.text);

        #[cfg_attr(feature = "native", wae::object)]
        #[derive(Debug)]
        struct NestedProbe {
            value: u64,
        }

        let mut probe = Vec::<TypeDecl>::new();
        NestedProbe::declarations(&mut probe);
        assert!(probe[0].text.contains("value: bigint"), "{}", probe[0].text);
    }
}
