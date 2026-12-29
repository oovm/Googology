//! Node-API 与 WebAssembly 两个绑定共享的请求结构与报告类型。
//!
//! 请求字段的类型就是边界校验规则：`u64` 字段在两种宿主上都必须由
//! `bigint` 提供，缺省值由本模块统一给出。全部公开入口（`parse`、
//! `parse_tree`、`compare`、`rank`、`convert`、`tex`、`fs`、`growth`、
//! `growth_resume`、`step`、`drive`、`diagram_*`、注册表）都由字段类型
//! 直接决定 JS 表示，不再有字段路径表，也不再有请求/报告经
//! `serde_json::Value` 中转。
//!
//! 仍为开放 JSON 载荷的只剩规则自有的结构化参数：推导步骤的 `params`、
//! `reason.params` 与驱动事件的 `event`。它们由各规则的作者定义、随规则
//! 版本演进，TS 侧按 `Record<string, unknown>` 消费，不构成需要冻结的
//! 字段合同。

#![deny(missing_docs)]

pub mod diagram;
pub mod growth;
pub mod query;
pub mod registry;
pub mod report;

pub use diagram::{
    WireDiagramCell, WireDiagramParent, WireDiagramRange, WireDiagramReport, WireDiagramStep, WireDiagramStop,
    WireDiagramSummary,
};
pub use growth::{
    MAX_STEPS, WireBridgeReference, WireConvertEdge, WireDriveEdge, WireDriveReport, WireGrowthFrame, WireGrowthReport,
    WireGrowthState, WireStepReport,
};
pub use query::{WireBound, WireCompareReport, WireConvertReport, WireOperandReport, WireParseReport, WireRankReport};
pub use registry::{WireBridgeInfo, WireRuleInfo, WireSystemInfo};
pub use report::{
    WireAscendedCell, WireBlockCandidate, WireBlockExpansion, WireBmsExpansion, WireBudgetReport, WireFsReport, WireReason,
    WireReasoningStep, WireRuleReference, WireYExpansion,
};

use serde::Deserialize;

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
    /// ω-Y 官方升支变体开关；仅对 `w-y` 有效，缺省为 `false`。
    #[serde(default)]
    pub leg_based_ascension: Option<bool>,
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
    /// ω-Y 官方升支变体开关；仅对 `w-y` 的 `fs` 有效，缺省为 `false`。
    #[serde(default)]
    pub leg_based_ascension: Option<bool>,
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

/// `diagram_abyss` 和 `diagram_mountain` 共用的请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct AbyssRequest {
    /// 记法系统 id；缺省为 `bms`。支持 `bms`、`pss`、`prss`、`0-y`、`1-y`、`w-y`。
    #[serde(default = "default_abyss_system")]
    pub system: String,
    /// 该项的文本。
    pub term: String,
    /// 视图：`numbers` 数值或 `matrix` 阶数；缺省时 0-y 取数值、bms 取矩阵。
    #[serde(default)]
    pub view: Option<String>,
    /// 红色追踪列；缺省不追踪。
    #[serde(default)]
    pub track: Option<i64>,
}

/// 深渊图请求缺省系统。
fn default_abyss_system() -> String {
    "bms".to_string()
}

/// `diagram_expansion` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct ExpansionRequest {
    /// 记法系统 id。
    pub system: String,
    /// 可选源文本。
    #[serde(default)]
    pub source: Option<String>,
    /// 已经计算好的取样文本。
    pub samples: Vec<String>,
    /// 每个取样条目原本的观察指标；缺省时按数组位置 0..n。
    #[serde(default)]
    pub indices: Vec<u64>,
    /// 可选停止标记；与报告里的停止记录同一份结构。
    #[serde(default)]
    pub stop: Option<WireDiagramStop>,
    /// 样本实际使用的规则 id（含版本后缀，如 `bms/fundamental-sequence@2`）；
    /// 缺省为空，由绘图侧按系统与源文本推断。
    #[serde(default)]
    pub rules: Vec<String>,
}

/// `diagram_block` 请求：由一份已记录的块展开绘制，不再执行展开。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct BlockRequest {
    /// 记法系统 id。
    pub system: String,
    /// 可选源文本。
    #[serde(default)]
    pub input: Option<String>,
    /// 已记录的块展开。
    pub record: WireBlockExpansion,
}

/// `diagram_reduction` 请求。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Deserialize)]
pub struct ReductionRequest {
    /// 记法系统 id。
    pub system: String,
    /// 源文本。
    pub source: String,
    /// 已记录的展开步；与报告里的展开记录同一份结构。
    pub steps: Vec<WireDiagramStep>,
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
