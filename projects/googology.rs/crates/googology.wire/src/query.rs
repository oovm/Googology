//! `parse`、`compare`、`rank` 与 `convert` 的线路形状。
//!
//! 报告由能力 crate 的结果映射而来，字段类型就是转换规则：请求与报告都由
//! 同一份 Rust 结构驱动 Node-API 与 WebAssembly 两端，TS 声明从字段生成。
//! 状态与关系保留为字符串，取值集合写在字段文档里，避免宿主侧再维护一份
//! 标签表。

use googology_engine::{
    Bound as EngineBound, CompareReport as EngineCompareReport, ConvertReport as EngineConvertReport,
    OperandReport as EngineOperandReport, ParseReport as EngineParseReport, RankReport as EngineRankReport,
};

use crate::{WireBridgeReference, WireConvertEdge, WireReason, WireReasoningStep, WireRuleReference};

/// 一个已解析操作数。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireOperandReport {
    /// 记法系统 id。
    pub system: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 同一系统中的规范文本。
    pub normalized: String,
}

impl From<&EngineOperandReport> for WireOperandReport {
    fn from(report: &EngineOperandReport) -> Self {
        Self { system: report.system.clone(), input: report.input.clone(), normalized: report.normalized.clone() }
    }
}

/// 解析与规范化报告。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireParseReport {
    /// 记法系统 id。
    pub system: String,
    /// 该系统已实现的规则版本。
    pub version: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 同一系统中的规范文本。
    pub normalized: String,
    /// 解析与规范化所使用的规则。
    pub rules: Vec<WireRuleReference>,
}

impl From<&EngineParseReport> for WireParseReport {
    fn from(report: &EngineParseReport) -> Self {
        Self {
            system: report.system.clone(),
            version: report.version.clone(),
            input: report.input.clone(),
            normalized: report.normalized.clone(),
            rules: report.rules.iter().map(WireRuleReference::from).collect(),
        }
    }
}

/// 一个有规则的界。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireBound {
    /// 界的值。
    pub value: String,
    /// 为该界提供依据的规则。
    pub rule: WireRuleReference,
}

impl From<&EngineBound> for WireBound {
    fn from(bound: &EngineBound) -> Self {
        Self { value: bound.value.clone(), rule: WireRuleReference::from(&bound.rule) }
    }
}

/// 比较报告。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireCompareReport {
    /// `decided` 或 `undecided`。
    pub status: String,
    /// 被请求或被应用的比较类型：`finite-size`、`ordinal-order`、`growth-strength` 或 `notation-order`。
    pub kind: String,
    /// 左操作数。
    pub left: WireOperandReport,
    /// 右操作数。
    pub right: WireOperandReport,
    /// `lt`、`eq` 或 `gt`；仅在 `decided` 时存在。
    pub relation: Option<String>,
    /// 决定性比较在其上运行的系统。
    #[js_name = "compared_in"]
    pub compared_in: Option<String>,
    /// 使用桥规范化后的左侧文本。
    #[js_name = "converted_left"]
    pub converted_left: Option<String>,
    /// 使用桥规范化后的右侧文本。
    #[js_name = "converted_right"]
    pub converted_right: Option<String>,
    /// 当恰好使用了一条边时为该比较提供依据的桥。
    pub bridge: Option<WireBridgeReference>,
    /// 当使用多边路径时按最短路径优先给出的完整桥链。
    pub bridges: Vec<WireBridgeReference>,
    /// 该结论所使用的规则。
    pub rules: Vec<WireRuleReference>,
    /// 有序推导。
    pub reasoning: Vec<WireReasoningStep>,
    /// 当判定未定时存在。
    pub reason: Option<WireReason>,
}

impl From<&EngineCompareReport> for WireCompareReport {
    fn from(report: &EngineCompareReport) -> Self {
        Self {
            status: report.status.to_string(),
            kind: report.kind.to_string(),
            left: WireOperandReport::from(&report.left),
            right: WireOperandReport::from(&report.right),
            relation: report.relation.map(str::to_string),
            compared_in: report.compared_in.clone(),
            converted_left: report.converted_left.clone(),
            converted_right: report.converted_right.clone(),
            bridge: report.bridge.as_ref().map(WireBridgeReference::from),
            bridges: report.bridges.iter().map(WireBridgeReference::from).collect(),
            rules: report.rules.iter().map(WireRuleReference::from).collect(),
            reasoning: report.reasoning.iter().map(WireReasoningStep::from).collect(),
            reason: report.reason.as_ref().map(WireReason::from),
        }
    }
}

/// 评级报告。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireRankReport {
    /// `exact`、`interval` 或 `undecided`。
    pub status: String,
    /// 被请求的类型或原生类型：`finite-size`、`ordinal-order`、`growth-strength` 或 `notation-order`。
    pub kind: String,
    /// 记法系统 id。
    pub system: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 规范文本。
    pub normalized: String,
    /// 当状态为 `exact` 时的精确值。
    pub value: Option<String>,
    /// 当状态为 `interval` 时的下界。
    pub lower: Option<WireBound>,
    /// 当状态为 `interval` 时的上界。
    pub upper: Option<WireBound>,
    /// 该结论所使用的规则。
    pub rules: Vec<WireRuleReference>,
    /// 有序推导。
    pub reasoning: Vec<WireReasoningStep>,
    /// 当判定未定时存在。
    pub reason: Option<WireReason>,
}

impl From<&EngineRankReport> for WireRankReport {
    fn from(report: &EngineRankReport) -> Self {
        Self {
            status: report.status.to_string(),
            kind: report.kind.to_string(),
            system: report.system.clone(),
            input: report.input.clone(),
            normalized: report.normalized.clone(),
            value: report.value.clone(),
            lower: report.lower.as_ref().map(WireBound::from),
            upper: report.upper.as_ref().map(WireBound::from),
            rules: report.rules.iter().map(WireRuleReference::from).collect(),
            reasoning: report.reasoning.iter().map(WireReasoningStep::from).collect(),
            reason: report.reason.as_ref().map(WireReason::from),
        }
    }
}

/// 转换报告。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireConvertReport {
    /// `converted` 或 `undecided`。
    pub status: String,
    /// 源操作数。
    pub from: WireOperandReport,
    /// 目标系统 id。
    #[js_name = "to_system"]
    pub to_system: String,
    /// 当状态为 `converted` 时的结果操作数。
    pub result: Option<WireOperandReport>,
    /// 路径上最弱的保持声明：`ordinal` 或 `image`。
    pub relation: Option<String>,
    /// 每条桥边的执行记录，包含输入与输出。
    pub steps: Vec<WireConvertEdge>,
    /// 当恰好使用了一条边时为该转换提供依据的桥。
    pub bridge: Option<WireBridgeReference>,
    /// 当使用多边路径时按最短路径优先给出的完整桥链。
    pub bridges: Vec<WireBridgeReference>,
    /// 该结论所使用的规则。
    pub rules: Vec<WireRuleReference>,
    /// 有序推导。
    pub reasoning: Vec<WireReasoningStep>,
    /// 当没有适用的已注册转换时存在。
    pub reason: Option<WireReason>,
}

impl From<&EngineConvertReport> for WireConvertReport {
    fn from(report: &EngineConvertReport) -> Self {
        Self {
            status: report.status.to_string(),
            from: WireOperandReport::from(&report.from),
            to_system: report.to_system.clone(),
            result: report.result.as_ref().map(WireOperandReport::from),
            relation: report.relation.map(str::to_string),
            steps: report.steps.iter().map(WireConvertEdge::from).collect(),
            bridge: report.bridge.as_ref().map(WireBridgeReference::from),
            bridges: report.bridges.iter().map(WireBridgeReference::from).collect(),
            rules: report.rules.iter().map(WireRuleReference::from).collect(),
            reasoning: report.reasoning.iter().map(WireReasoningStep::from).collect(),
            reason: report.reason.as_ref().map(WireReason::from),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use googology_types::reasoning::{
        Reason as EngineReason, ReasoningStep as EngineStep, RuleReference as EngineRule, StepKind,
    };

    fn rule(id: &str) -> EngineRule {
        EngineRule {
            id: id.to_string(),
            version: "1".to_string(),
            domain: "test".to_string(),
            preserves: "ordinal".to_string(),
        }
    }

    #[test]
    fn parse_reports_keep_the_rule_list_and_normalized_text() {
        let report = EngineParseReport {
            system: "cnf".to_string(),
            version: "1".to_string(),
            input: "1+ω".to_string(),
            normalized: "ω+1".to_string(),
            rules: vec![rule("cnf/syntax@1")],
        };
        let wire = WireParseReport::from(&report);
        assert_eq!(wire.normalized, "ω+1");
        assert_eq!(wire.rules[0].id, "cnf/syntax@1");
    }

    #[test]
    fn compare_reports_expose_the_order_tag() {
        let report = EngineCompareReport {
            status: "decided",
            kind: "ordinal-order",
            left: EngineOperandReport { system: "nat".to_string(), input: "1".to_string(), normalized: "1".to_string() },
            right: EngineOperandReport { system: "nat".to_string(), input: "2".to_string(), normalized: "2".to_string() },
            relation: Some("lt"),
            compared_in: Some("nat".to_string()),
            converted_left: None,
            converted_right: None,
            bridge: None,
            bridges: Vec::new(),
            rules: vec![rule("nat/compare@1")],
            reasoning: vec![EngineStep::new("nat/compare@1", StepKind::Compare, serde_json::json!({}))],
            reason: None,
        };
        let wire = WireCompareReport::from(&report);
        assert_eq!(wire.status, "decided");
        assert_eq!(wire.relation.as_deref(), Some("lt"));
        assert_eq!(wire.reasoning[0].kind, "compare");
        assert!(wire.reason.is_none());
    }

    #[test]
    fn undecided_compare_keeps_the_reason_and_omits_the_order() {
        let mut report = EngineCompareReport {
            status: "undecided",
            kind: "ordinal-order",
            left: EngineOperandReport { system: "nat".to_string(), input: "1".to_string(), normalized: "1".to_string() },
            right: EngineOperandReport {
                system: "bms".to_string(),
                input: "((()))".to_string(),
                normalized: "((()))".to_string(),
            },
            relation: None,
            compared_in: None,
            converted_left: None,
            converted_right: None,
            bridge: None,
            bridges: Vec::new(),
            rules: Vec::new(),
            reasoning: Vec::new(),
            reason: None,
        };
        report.reason = Some(EngineReason { code: "rule/unavailable".to_string(), message: "no".to_string(), params: None });
        let wire = WireCompareReport::from(&report);
        assert!(wire.relation.is_none());
        assert_eq!(wire.reason.as_ref().unwrap().code, "rule/unavailable");
    }

    #[test]
    fn rank_intervals_carry_both_bounds() {
        let report = EngineRankReport {
            status: "interval",
            kind: "ordinal-order",
            system: "cnf".to_string(),
            input: "ω".to_string(),
            normalized: "ω".to_string(),
            value: None,
            lower: Some(EngineBound { value: "ω".to_string(), rule: rule("cnf/syntax@1") }),
            upper: Some(EngineBound { value: "ω^2".to_string(), rule: rule("cnf/syntax@1") }),
            rules: Vec::new(),
            reasoning: Vec::new(),
            reason: None,
        };
        let wire = WireRankReport::from(&report);
        assert_eq!(wire.lower.as_ref().unwrap().value, "ω");
        assert_eq!(wire.upper.as_ref().unwrap().value, "ω^2");
        assert!(wire.value.is_none());
    }

    #[test]
    fn convert_reports_keep_the_step_chain() {
        let bridge = googology_bridge::BridgeReference {
            id: "nat-cnf@1".to_string(),
            version: "1".to_string(),
            from: "nat".to_string(),
            to: "cnf".to_string(),
            domain: "nat".to_string(),
            preserves: "ordinal".to_string(),
            relation: "ordinal".to_string(),
        };
        let report = EngineConvertReport {
            status: "converted",
            from: EngineOperandReport { system: "nat".to_string(), input: "5".to_string(), normalized: "5".to_string() },
            to_system: "cnf".to_string(),
            result: Some(EngineOperandReport {
                system: "cnf".to_string(),
                input: "5".to_string(),
                normalized: "5".to_string(),
            }),
            relation: Some("ordinal"),
            steps: vec![googology_engine::ConvertEdge {
                bridge: bridge.clone(),
                from: "nat".to_string(),
                to: "cnf".to_string(),
                input: "5".to_string(),
                output: "5".to_string(),
            }],
            bridge: Some(bridge),
            bridges: Vec::new(),
            rules: Vec::new(),
            reasoning: Vec::new(),
            reason: None,
        };
        let wire = WireConvertReport::from(&report);
        assert_eq!(wire.to_system, "cnf");
        assert_eq!(wire.relation.as_deref(), Some("ordinal"));
        assert_eq!(wire.steps[0].output, "5");
        assert_eq!(wire.result.as_ref().unwrap().normalized, "5");
    }

    /// 类型化之后，声明直接从字段类型生成，两端的标签不再另写一份。
    #[cfg(feature = "native")]
    #[test]
    fn declarations_follow_the_rust_field_types() {
        use wae::{TsType, TypeDecl};

        let mut declarations = Vec::<TypeDecl>::new();
        WireCompareReport::declarations(&mut declarations);
        WireRankReport::declarations(&mut declarations);
        let compare = declarations.iter().find(|decl| decl.name == "WireCompareReport").unwrap();
        assert!(compare.text.contains("relation?: string"), "{}", compare.text);
        assert!(compare.text.contains("bridges: Array<WireBridgeReference>"), "{}", compare.text);
        let rank = declarations.iter().find(|decl| decl.name == "WireRankReport").unwrap();
        assert!(rank.text.contains("lower?: WireBound"), "{}", rank.text);
        let bound = declarations.iter().find(|decl| decl.name == "WireBound").unwrap();
        assert!(bound.text.contains("rule: WireRuleReference"), "{}", bound.text);
    }
}
