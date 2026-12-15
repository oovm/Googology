//! Node-API 与 WebAssembly 两个绑定共享的请求结构与报告类型。
//!
//! 请求字段的类型就是边界校验规则：`u64` 字段在两种宿主上都必须由
//! `bigint` 提供，缺省值由本模块统一给出。已迁移的链路（`parse`、
//! `parse_tree`、`compare`、`rank`、`fs`、`growth`、`growth_resume`、`step`、
//! `drive`）由字段类型直接决定 JS 表示，不再有字段路径表。
//!
//! 仍保留动态 JSON 的开放载荷只有图示（`diagram_*`）：请求侧的 `stop` 是渲染
//! 器写出的停止标记回读，`steps` 是已经记录的展开步，报告侧的 `summary` 也随
//! 图示家族变化。它们只由 TS 图示层在同一进程内回传，不构成跨语言的稳定合同。
//! 注册表（`systems` / `rules` / `bridges`）保持原样，因为它们是只读元数据，
//! 由能力 crate 的序列化形状直接暴露。

#![deny(missing_docs)]

pub mod growth;
pub mod query;
pub mod report;

pub use growth::{
    MAX_STEPS, WireBridgeReference, WireConvertEdge, WireDriveEdge, WireDriveReport, WireGrowthFrame, WireGrowthReport,
    WireGrowthState, WireStepReport,
};
pub use query::{WireBound, WireCompareReport, WireConvertReport, WireOperandReport, WireParseReport, WireRankReport};
pub use report::{WireBmsExpansion, WireBudgetReport, WireFsReport, WireReason, WireReasoningStep, WireRuleReference};

use serde::Deserialize;
use serde_json::Value;

/// 未指定预算时的默认工作量上限。
pub const DEFAULT_BUDGET: u64 = 8192;

/// `fs` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct WireFsRequest {
    /// 记法系统 id。
    pub system: String,
    /// 输入项文本。
    pub term: String,
    /// 观察指标；缺省为零。
    #[serde(default)]
    pub index: Option<u64>,
    /// 预算；缺省为 [`DEFAULT_BUDGET`]。
    #[serde(default)]
    pub budget: Option<u64>,
}

impl WireFsRequest {
    /// 观察指标，缺省为零。
    pub fn index_or_zero(&self) -> u64 {
        self.index.unwrap_or(0)
    }

    /// 预算，缺省为 [`DEFAULT_BUDGET`]。
    pub fn budget_or_default(&self) -> u64 {
        self.budget.unwrap_or(DEFAULT_BUDGET)
    }
}

/// `growth` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct WireGrowthRequest {
    /// 记法系统 id。
    pub system: String,
    /// 输入项文本。
    pub term: String,
    /// 增长层级；缺省为 `fgh`。
    #[serde(default)]
    pub hierarchy: Option<String>,
    /// 实际运行的序数基底；缺省由核心决定。
    #[serde(default)]
    pub basis: Option<String>,
    /// 观察指标；缺省为零。
    #[serde(default)]
    pub index: Option<u64>,
    /// 预算；缺省为 [`DEFAULT_BUDGET`]。
    #[serde(default)]
    pub budget: Option<u64>,
    /// 帧数上限；零或缺省表示不额外限制，上限为 [`MAX_STEPS`]。
    #[serde(default)]
    pub steps: Option<u64>,
}

impl WireGrowthRequest {
    /// 观察指标，缺省为零。
    pub fn index_or_zero(&self) -> u64 {
        self.index.unwrap_or(0)
    }

    /// 预算，缺省为 [`DEFAULT_BUDGET`]。
    pub fn budget_or_default(&self) -> u64 {
        self.budget.unwrap_or(DEFAULT_BUDGET)
    }

    /// 帧数上限，零表示不额外限制。
    pub fn steps_or_zero(&self) -> u64 {
        self.steps.unwrap_or(0)
    }
}

/// `growth_resume` 请求；`state` 与报告里返回的记录是同一份结构。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct WireGrowthResumeRequest {
    /// 上一次执行留下的可续跑状态。
    pub state: WireGrowthState,
    /// 预算；缺省为 [`DEFAULT_BUDGET`]。
    #[serde(default)]
    pub budget: Option<u64>,
    /// 帧数上限；零或缺省表示不额外限制，上限为 [`MAX_STEPS`]。
    #[serde(default)]
    pub steps: Option<u64>,
}

impl WireGrowthResumeRequest {
    /// 预算，缺省为 [`DEFAULT_BUDGET`]。
    pub fn budget_or_default(&self) -> u64 {
        self.budget.unwrap_or(DEFAULT_BUDGET)
    }

    /// 帧数上限，零表示不额外限制。
    pub fn steps_or_zero(&self) -> u64 {
        self.steps.unwrap_or(0)
    }
}

/// `step` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct WireStepRequest {
    /// 记法系统 id。
    pub system: String,
    /// 输入项文本。
    pub term: String,
    /// 复制次数；缺省为一次。
    #[serde(default)]
    pub copies: Option<u64>,
}

impl WireStepRequest {
    /// 复制次数，缺省为一次。
    pub fn copies_or_default(&self) -> u64 {
        self.copies.unwrap_or(1)
    }
}

/// `drive` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct WireDriveRequest {
    /// 记法系统 id。
    pub system: String,
    /// 输入项文本。
    pub term: String,
    /// 预算；缺省为 [`DEFAULT_BUDGET`]。
    #[serde(default)]
    pub budget: Option<u64>,
    /// 动作：`fs`、`step` 或 `chop`。
    pub op: String,
    /// `fs` 的取样或连续模式。
    #[serde(default)]
    pub mode: Option<String>,
    /// `fs` 的观察指标列表。
    #[serde(default)]
    pub indices: Option<Vec<u64>>,
    /// `chop` 的复制次数列表。
    #[serde(default)]
    pub copies: Option<Vec<u64>>,
    /// `fs` 或 `step` 的执行次数；存在时 `fs` 走固定指标归约。
    #[serde(default)]
    pub count: Option<u64>,
    /// 固定指标归约的起始指标。
    #[serde(default)]
    pub index: Option<u64>,
}

impl WireDriveRequest {
    /// 预算，缺省为 [`DEFAULT_BUDGET`]。
    pub fn budget_or_default(&self) -> u64 {
        self.budget.unwrap_or(DEFAULT_BUDGET)
    }

    /// 固定指标归约的起始指标，缺省为零。
    pub fn index_or_zero(&self) -> u64 {
        self.index.unwrap_or(0)
    }
}

/// 一个系统限定的操作数。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct OperandRequest {
    /// 记法系统 id。
    pub system: String,
    /// 输入项文本。
    pub term: String,
}

/// `parse` 与 `parse_tree` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct ParseRequest {
    /// 待解析的操作数。
    pub operand: OperandRequest,
}

/// `compare` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct CompareRequest {
    /// 左操作数。
    pub left: OperandRequest,
    /// 右操作数。
    pub right: OperandRequest,
    /// 比较种类；缺省或 `null` 表示由核心选择。
    #[serde(default)]
    pub kind: Option<String>,
}

/// `rank` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct RankRequest {
    /// 记法系统 id。
    pub system: String,
    /// 输入项文本。
    pub term: String,
    /// 评级种类；缺省或 `null` 表示由核心选择。
    #[serde(default)]
    pub kind: Option<String>,
}

/// `convert` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct ConvertRequest {
    /// 源操作数。
    pub from: OperandRequest,
    /// 目标系统 id。
    pub to: String,
    /// 要求保持的关系；缺省为 `ordinal`。
    #[serde(default)]
    pub require: Option<String>,
}

/// `tex` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct TexRequest {
    /// 记法系统 id。
    pub system: String,
    /// 输入项文本。
    pub term: String,
}

/// `diagram_mountain` 请求。
///
/// 三个图示入口仍是开放载荷：`stop` 与 `steps` 的形状随图示家族变化，
/// 只由 TS 图示层回传，因此它们保持 serde 形态。
#[derive(Debug, Deserialize)]
pub struct MountainRequest {
    /// BM4 项文本。
    pub term: String,
}

/// `diagram_expansion` 请求。
#[derive(Debug, Deserialize)]
pub struct ExpansionRequest {
    /// 记法系统 id。
    pub system: String,
    /// 可选源文本。
    #[serde(default)]
    pub source: Option<String>,
    /// 已经计算好的取样文本。
    pub samples: Vec<String>,
    /// 可选停止标记。
    #[serde(default)]
    pub stop: Option<Value>,
}

/// `diagram_reduction` 请求。
#[derive(Debug, Deserialize)]
pub struct ReductionRequest {
    /// 记法系统 id。
    pub system: String,
    /// 源文本。
    pub source: String,
    /// 已记录的展开步。
    pub steps: Value,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn requests_default_the_optional_numbers() {
        let fs: WireFsRequest = serde_json::from_value(serde_json::json!({ "system": "cnf", "term": "ω" })).unwrap();
        assert_eq!(fs.index_or_zero(), 0);
        assert_eq!(fs.budget_or_default(), DEFAULT_BUDGET);

        let step: WireStepRequest = serde_json::from_value(serde_json::json!({ "system": "hydra", "term": "((()))" })).unwrap();
        assert_eq!(step.copies_or_default(), 1);

        let drive: WireDriveRequest =
            serde_json::from_value(serde_json::json!({ "system": "cnf", "term": "ω", "op": "fs" })).unwrap();
        assert!(drive.indices.is_none());
        assert!(drive.copies.is_none());
        assert!(drive.count.is_none());
    }

    #[test]
    fn wide_integers_must_arrive_as_numbers() {
        let exact = u64::MAX;
        let request: WireFsRequest =
            serde_json::from_value(serde_json::json!({ "system": "cnf", "term": "ω", "index": exact })).unwrap();
        assert_eq!(request.index, Some(exact));

        let text = serde_json::json!({ "system": "cnf", "term": "ω", "index": exact.to_string() });
        assert!(serde_json::from_value::<WireFsRequest>(text).is_err());
    }

    #[test]
    fn drive_selects_the_reduction_by_count_presence() {
        let request: WireDriveRequest = serde_json::from_value(serde_json::json!({
            "system": "cnf",
            "term": "ω",
            "op": "fs",
            "count": 3,
            "index": 5
        }))
        .unwrap();
        assert_eq!(request.count, Some(3));
        assert_eq!(request.index_or_zero(), 5);
    }

    #[test]
    fn resume_requests_share_the_typed_state() {
        let request: WireGrowthResumeRequest = serde_json::from_value(serde_json::json!({
            "state": {
                "hierarchy": "hardy",
                "system": "cnf",
                "input": "ω",
                "index": u64::MAX,
                "basis": "cnf",
                "value": null,
                "stack": [
                    { "kind": "eval", "system": "cnf", "text": "ω", "index": u64::MAX, "depth": 0 }
                ]
            },
            "budget": 10
        }))
        .unwrap();
        assert_eq!(request.state.index, u64::MAX);
        assert_eq!(request.state.stack[0].kind, "eval");
        assert_eq!(request.state.stack[0].index, Some(u64::MAX));
    }

    #[test]
    fn operand_requests_accept_null_kinds_and_required_fields() {
        let parse: ParseRequest =
            serde_json::from_value(serde_json::json!({ "operand": { "system": "cnf", "term": "ω" } })).unwrap();
        assert_eq!(parse.operand.system, "cnf");

        let compare: CompareRequest = serde_json::from_value(serde_json::json!({
            "left": { "system": "nat", "term": "1" },
            "right": { "system": "nat", "term": "2" },
            "kind": null
        }))
        .unwrap();
        assert!(compare.kind.is_none());

        let missing = serde_json::json!({ "term": "ω" });
        assert!(serde_json::from_value::<ParseRequest>(missing).is_err());
    }
}
