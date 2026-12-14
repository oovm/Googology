//! `growth`、`growth_resume`、`step` 与 `drive` 的类型化请求与报告。
//!
//! 与 `fs` 相同的规则：字段类型决定 JS 表示，`u64` 在两种宿主上都是
//! `bigint`，`Option` 为空时省略该键，`usize` 计数以 `number` 传输。
//! 续跑状态（`WireGrowthState`）也在这里定义，Node 与 WASM 收发的都是
//! 同一份结构，不再有字段路径表。

use std::collections::HashMap;

use googology_bridge::BridgeReference as EngineBridge;
use googology_engine::{
    ConvertEdge as EngineConvertEdge, DriveReport as EngineDriveReport, GrowthReport as EngineGrowthReport,
    StepReport as EngineStepReport,
};
use googology_growth::{FrameRecord, GrowthStateRecord};
use serde_json::Value;

use crate::report::{WireBudgetReport, WireReason, WireReasoningStep, WireRuleReference};

/// 公开的帧数上限。
///
/// `steps` 进入执行前必须落在两种宿主都能表示的范围内，否则同一请求会在
/// wasm32 与原生 64 位上得出不同结果；超过该值两端都以同一个稳定错误拒绝。
pub const MAX_STEPS: u64 = u32::MAX as u64;

/// 桥的元数据引用。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireBridgeReference {
    /// 稳定的桥 id。
    pub id: String,
    /// 桥版本。
    pub version: String,
    /// 源系统。
    pub from: String,
    /// 目标系统。
    pub to: String,
    /// 声明的适用范围域。
    pub domain: String,
    /// 所保持的关系或值。
    pub preserves: String,
    /// 机器可读的保持性声明。
    pub relation: String,
}

impl From<&EngineBridge> for WireBridgeReference {
    fn from(bridge: &EngineBridge) -> Self {
        Self {
            id: bridge.id.clone(),
            version: bridge.version.clone(),
            from: bridge.from.clone(),
            to: bridge.to.clone(),
            domain: bridge.domain.clone(),
            preserves: bridge.preserves.clone(),
            relation: bridge.relation.clone(),
        }
    }
}

/// 一条已执行的桥边，以及它实际见到的中间项。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireConvertEdge {
    /// 被应用的桥。
    pub bridge: WireBridgeReference,
    /// 该边的源系统。
    pub from: String,
    /// 该边的目标系统。
    pub to: String,
    /// 提供给该边的项。
    pub input: String,
    /// 该边产生的项。
    pub output: String,
}

impl From<&EngineConvertEdge> for WireConvertEdge {
    fn from(edge: &EngineConvertEdge) -> Self {
        Self {
            bridge: WireBridgeReference::from(&edge.bridge),
            from: edge.from.clone(),
            to: edge.to.clone(),
            input: edge.input.clone(),
            output: edge.output.clone(),
        }
    }
}

/// 可续跑求值的一个帧。
///
/// 线路形状与 `FrameRecord` 的标签枚举一致：`kind` 决定哪些字段出现，
/// 因此新增帧类型只需要扩展这里的字段与用例。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, serde::Deserialize)]
pub struct WireGrowthFrame {
    /// `eval`、`add-one` 或 `repeat`。
    pub kind: String,
    /// 序数表示（`eval` 与 `repeat`）。
    pub system: Option<String>,
    /// 规范项文本（`eval` 与 `repeat`）。
    pub text: Option<String>,
    /// 本次求值的索引（`eval`）。
    pub index: Option<u64>,
    /// 嵌套深度（`eval`）。
    pub depth: Option<u32>,
    /// 仍需运行的求值次数（`repeat`）。
    pub remaining: Option<u64>,
    /// 每次求值的嵌套深度（`repeat`）。
    #[js_name = "next_depth"]
    pub next_depth: Option<u32>,
}

impl TryFrom<&FrameRecord> for WireGrowthFrame {
    type Error = String;

    fn try_from(frame: &FrameRecord) -> Result<Self, Self::Error> {
        Ok(match frame {
            FrameRecord::Eval { system, text, index, depth } => Self {
                kind: "eval".to_string(),
                system: Some(system.clone()),
                text: Some(text.clone()),
                index: Some(*index),
                depth: Some(depth_of(*depth)?),
                remaining: None,
                next_depth: None,
            },
            FrameRecord::AddOne => Self {
                kind: "add-one".to_string(),
                system: None,
                text: None,
                index: None,
                depth: None,
                remaining: None,
                next_depth: None,
            },
            FrameRecord::Repeat { system, text, remaining, next_depth } => Self {
                kind: "repeat".to_string(),
                system: Some(system.clone()),
                text: Some(text.clone()),
                index: None,
                depth: None,
                remaining: Some(*remaining),
                next_depth: Some(depth_of(*next_depth)?),
            },
        })
    }
}

impl TryFrom<WireGrowthFrame> for FrameRecord {
    type Error = String;

    fn try_from(frame: WireGrowthFrame) -> Result<Self, Self::Error> {
        let kind = frame.kind.clone();
        let need = |value: Option<String>, name: &str| -> Result<String, String> {
            value.ok_or_else(|| format!("frame `{kind}` needs `{name}`"))
        };
        Ok(match kind.as_str() {
            "eval" => Self::Eval {
                system: need(frame.system, "system")?,
                text: need(frame.text, "text")?,
                index: frame.index.ok_or_else(|| "frame `eval` needs `index`".to_string())?,
                depth: u64::from(frame.depth.ok_or_else(|| "frame `eval` needs `depth`".to_string())?),
            },
            "add-one" => Self::AddOne,
            "repeat" => Self::Repeat {
                system: need(frame.system, "system")?,
                text: need(frame.text, "text")?,
                remaining: frame.remaining.ok_or_else(|| "frame `repeat` needs `remaining`".to_string())?,
                next_depth: u64::from(frame.next_depth.ok_or_else(|| "frame `repeat` needs `next_depth`".to_string())?),
            },
            other => return Err(format!("unknown frame kind `{other}`")),
        })
    }
}

/// 一次增长求值的可续跑状态。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, serde::Deserialize)]
pub struct WireGrowthState {
    /// 层级 id。
    pub hierarchy: String,
    /// 原始输入的表示。
    pub system: String,
    /// 原始输入文本。
    pub input: String,
    /// 原始观察索引。
    pub index: u64,
    /// 实际运行的序数基底。
    pub basis: String,
    /// 待定值。
    pub value: Option<u64>,
    /// 按栈顺序排列的帧，栈底在前。
    pub stack: Vec<WireGrowthFrame>,
}

impl TryFrom<&GrowthStateRecord> for WireGrowthState {
    type Error = String;

    fn try_from(record: &GrowthStateRecord) -> Result<Self, Self::Error> {
        Ok(Self {
            hierarchy: record.hierarchy.clone(),
            system: record.system.clone(),
            input: record.input.clone(),
            index: record.index,
            basis: record.basis.clone(),
            value: record.value,
            stack: record.stack.iter().map(WireGrowthFrame::try_from).collect::<Result<_, _>>()?,
        })
    }
}

impl TryFrom<WireGrowthState> for GrowthStateRecord {
    type Error = String;

    fn try_from(state: WireGrowthState) -> Result<Self, Self::Error> {
        Ok(Self {
            hierarchy: state.hierarchy,
            system: state.system,
            input: state.input,
            index: state.index,
            basis: state.basis,
            value: state.value,
            stack: state.stack.into_iter().map(FrameRecord::try_from).collect::<Result<_, _>>()?,
        })
    }
}

/// 一次增长层级求值的报告。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireGrowthReport {
    /// `evaluated`、`undecided`、`budget-exhausted` 或 `running`。
    pub status: String,
    /// 被求值的层级。
    pub hierarchy: String,
    /// 记法系统。
    pub system: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 规范文本。
    pub normalized: String,
    /// 该层级使用的序数。
    pub ordinal: Option<String>,
    /// 实际运行了其规则的序数表示。
    pub basis: String,
    /// 观察指标。
    pub index: u64,
    /// 当状态为 `evaluated` 时的求值结果。
    pub value: Option<u64>,
    /// 当恰好使用了一条边时产生该 CNF 序数的桥。
    pub bridge: Option<WireBridgeReference>,
    /// 用于到达该 CNF 序数的完整桥链。
    pub bridges: Vec<WireBridgeReference>,
    /// 用于到达该序数的每条桥边的执行记录。
    pub steps: Vec<WireConvertEdge>,
    /// 预算快照。
    pub budget: WireBudgetReport,
    /// 该次求值所使用的规则。
    pub rules: Vec<WireRuleReference>,
    /// 有序推导。
    pub reasoning: Vec<WireReasoningStep>,
    /// 当求值在得到值之前停止时可续跑的控制状态。
    pub state: Option<WireGrowthState>,
    /// 当没有产生值时存在。
    pub reason: Option<WireReason>,
}

impl TryFrom<&EngineGrowthReport> for WireGrowthReport {
    type Error = String;

    fn try_from(report: &EngineGrowthReport) -> Result<Self, Self::Error> {
        Ok(Self {
            status: report.status.to_string(),
            hierarchy: report.hierarchy.clone(),
            system: report.system.clone(),
            input: report.input.clone(),
            normalized: report.normalized.clone(),
            ordinal: report.ordinal.clone(),
            basis: report.basis.clone(),
            index: report.index,
            value: report
                .value
                .as_deref()
                .map(|text| text.parse::<u64>().map_err(|_| format!("growth value is not a decimal u64: {text}")))
                .transpose()?,
            bridge: report.bridge.as_ref().map(WireBridgeReference::from),
            bridges: report.bridges.iter().map(WireBridgeReference::from).collect(),
            steps: report.steps.iter().map(WireConvertEdge::from).collect(),
            budget: WireBudgetReport::from(&report.budget),
            rules: report.rules.iter().map(WireRuleReference::from).collect(),
            reasoning: report.reasoning.iter().map(WireReasoningStep::from).collect(),
            state: report.state.as_ref().map(WireGrowthState::try_from).transpose()?,
            reason: report.reason.as_ref().map(WireReason::from),
        })
    }
}

/// 一次确定性推导步的报告。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireStepReport {
    /// `stepped`、`finished` 或 `not-applicable`。
    pub status: String,
    /// 记法系统。
    pub system: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 规范文本。
    pub normalized: String,
    /// 当状态为 `stepped` 时的下一项。
    pub result: Option<String>,
    /// 该步之前的序数评级。
    #[js_name = "ordinal_before"]
    pub ordinal_before: Option<String>,
    /// 该步之后的序数评级。
    #[js_name = "ordinal_after"]
    pub ordinal_after: Option<String>,
    /// 该步所使用的规则。
    pub rules: Vec<WireRuleReference>,
    /// 有序推导。
    pub reasoning: Vec<WireReasoningStep>,
    /// 当没有发生步时存在。
    pub reason: Option<WireReason>,
}

impl From<&EngineStepReport> for WireStepReport {
    fn from(report: &EngineStepReport) -> Self {
        Self {
            status: report.status.to_string(),
            system: report.system.clone(),
            input: report.input.clone(),
            normalized: report.normalized.clone(),
            result: report.result.clone(),
            ordinal_before: report.ordinal_before.clone(),
            ordinal_after: report.ordinal_after.clone(),
            rules: report.rules.iter().map(WireRuleReference::from).collect(),
            reasoning: report.reasoning.iter().map(WireReasoningStep::from).collect(),
            reason: report.reason.as_ref().map(WireReason::from),
        }
    }
}

/// 一条已提交的驱动步。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireDriveEdge {
    /// 在请求中从零开始的位置。
    pub offset: u32,
    /// 按提供原样保存的指令文本。
    pub input: String,
    /// 该步之前的状态。
    pub from: String,
    /// 该步之后的状态。
    pub to: String,
    /// 产生该步的规则。
    pub rule: String,
    /// 该步发出的结构化事件。
    pub event: Option<HashMap<String, Value>>,
}

/// 一次统一驱动请求的结果。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireDriveReport {
    /// `completed`、`halted`、`not-applicable`、`budget-exhausted` 或 `cancelled`。
    pub status: String,
    /// 被驱动的动作。
    pub op: String,
    /// 记法系统。
    pub system: String,
    /// 规则版本。
    pub version: String,
    /// 源项文本。
    pub source: String,
    /// 最后一条已提交步之后的项。
    pub current: String,
    /// 已提交步的数量。
    pub advanced: u32,
    /// 第一个未提交的尝试的位置。
    pub offset: Option<u32>,
    /// 携带其实际指令的已提交步。
    pub steps: Vec<WireDriveEdge>,
    /// 该请求所使用的规则。
    pub rules: Vec<WireRuleReference>,
    /// 共享的预算快照。
    pub budget: WireBudgetReport,
    /// 当请求在消耗完所有指令之前停止时存在。
    pub reason: Option<WireReason>,
}

impl TryFrom<&EngineDriveReport> for WireDriveReport {
    type Error = String;

    fn try_from(report: &EngineDriveReport) -> Result<Self, Self::Error> {
        Ok(Self {
            status: report.status.to_string(),
            op: report.op.to_string(),
            system: report.system.clone(),
            version: report.version.clone(),
            source: report.source.clone(),
            current: report.current.clone(),
            advanced: count_of(report.advanced, "advanced")?,
            offset: report.offset.map(|offset| count_of(offset, "offset")).transpose()?,
            steps: report
                .steps
                .iter()
                .map(|edge| {
                    Ok(WireDriveEdge {
                        offset: count_of(edge.offset, "steps[].offset")?,
                        input: edge.input.clone(),
                        from: edge.from.clone(),
                        to: edge.to.clone(),
                        rule: edge.rule.clone(),
                        event: edge.event.as_ref().map(params_map),
                    })
                })
                .collect::<Result<_, String>>()?,
            rules: report.rules.iter().map(WireRuleReference::from).collect(),
            budget: WireBudgetReport::from(&report.budget),
            reason: report.reason.as_ref().map(WireReason::from),
        })
    }
}

/// 把 `usize` 计数收窄成线路上公开的 `number` 范围。
fn count_of(value: usize, field: &str) -> Result<u32, String> {
    u32::try_from(value).map_err(|_| format!("{field} does not fit u32: {value}"))
}

/// 把内部深度收窄成线路上公开的 `number` 范围。
fn depth_of(value: u64) -> Result<u32, String> {
    u32::try_from(value).map_err(|_| format!("frame depth does not fit u32: {value}"))
}

/// 把 JSON 对象事件读成键值映射；非对象按空映射处理。
fn params_map(value: &Value) -> HashMap<String, Value> {
    value.as_object().map(|map| map.iter().map(|(key, item)| (key.clone(), item.clone())).collect()).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;
    use googology_growth::FrameRecord;
    use googology_types::reasoning::{RuleReference as EngineRule, StepKind};
    #[test]
    fn frames_round_trip_through_the_wire_shape() {
        let frames = vec![
            FrameRecord::Eval { system: "cnf".to_string(), text: "ω".to_string(), index: u64::MAX, depth: 3 },
            FrameRecord::AddOne,
            FrameRecord::Repeat { system: "cnf".to_string(), text: "ω^2".to_string(), remaining: 7, next_depth: 4 },
        ];
        let state = GrowthStateRecord {
            hierarchy: "hardy".to_string(),
            system: "cnf".to_string(),
            input: "ω".to_string(),
            index: u64::MAX,
            basis: "cnf".to_string(),
            value: Some(u64::MAX - 1),
            stack: frames,
        };
        let wire = WireGrowthState::try_from(&state).unwrap();
        assert_eq!(wire.index, u64::MAX);
        assert_eq!(wire.stack[0].index, Some(u64::MAX));
        assert_eq!(wire.stack[1].kind, "add-one");
        assert!(wire.stack[1].system.is_none());
        let back = GrowthStateRecord::try_from(wire).unwrap();
        assert_eq!(back.index, state.index);
        assert_eq!(back.value, state.value);
        assert_eq!(back.stack.len(), 3);
    }

    #[test]
    fn an_unknown_frame_kind_is_rejected() {
        let frame = WireGrowthFrame {
            kind: "mystery".to_string(),
            system: None,
            text: None,
            index: None,
            depth: None,
            remaining: None,
            next_depth: None,
        };
        assert!(FrameRecord::try_from(frame).is_err());
    }

    #[test]
    fn step_counts_stay_inside_the_shared_frame_limit() {
        assert_eq!(MAX_STEPS, 4_294_967_295);
    }

    #[test]
    fn step_reports_keep_the_stable_rule_list() {
        let rule = EngineRule {
            id: "goodstein/base-change@1".to_string(),
            version: "1".to_string(),
            domain: "goodstein".to_string(),
            preserves: "ordinal".to_string(),
        };
        let report = EngineStepReport {
            status: "stepped",
            system: "goodstein".to_string(),
            input: "2".to_string(),
            normalized: "2".to_string(),
            result: Some("3".to_string()),
            ordinal_before: None,
            ordinal_after: None,
            rules: vec![rule],
            reasoning: vec![googology_types::reasoning::ReasoningStep::new(
                "goodstein/base-change@1",
                StepKind::Step,
                serde_json::json!({ "base": "2" }),
            )],
            reason: None,
        };
        let wire = WireStepReport::from(&report);
        assert_eq!(wire.status, "stepped");
        assert_eq!(wire.rules[0].id, "goodstein/base-change@1");
        assert_eq!(wire.reasoning[0].kind, "step");
    }
}
