//! Node-API 与 WebAssembly 两个绑定共享的请求结构与字段路径谓词。
//!
//! 请求字段的类型就是边界校验规则：`u64` 字段在 JS 侧必须由
//! `bigint` 提供，缺省值由本模块统一给出。字段路径谓词决定
//! 哪些输出整数在 JS 侧表现为 `bigint`，两端必须使用同一份。

#![deny(missing_docs)]

use serde::Deserialize;
use serde_json::Value;

/// 未指定预算时的默认工作量上限。
pub const DEFAULT_BUDGET: u64 = 8192;

/// `fs` 请求。
#[derive(Debug, Deserialize)]
pub struct FsRequest {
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

impl FsRequest {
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
#[derive(Debug, Deserialize)]
pub struct GrowthRequest {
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
    /// 帧数上限；零或缺省表示不额外限制。
    #[serde(default)]
    pub steps: Option<u64>,
}

impl GrowthRequest {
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

/// `growth_resume` 请求；`state` 是显式 JSON 边界的重放记录。
#[derive(Debug, Deserialize)]
pub struct GrowthResumeRequest {
    /// 上一次执行留下的可续跑状态。
    pub state: Value,
    /// 预算；缺省为 [`DEFAULT_BUDGET`]。
    #[serde(default)]
    pub budget: Option<u64>,
    /// 帧数上限；零或缺省表示不额外限制。
    #[serde(default)]
    pub steps: Option<u64>,
}

impl GrowthResumeRequest {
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
#[derive(Debug, Deserialize)]
pub struct StepRequest {
    /// 记法系统 id。
    pub system: String,
    /// 输入项文本。
    pub term: String,
    /// 复制次数；缺省为一次。
    #[serde(default)]
    pub copies: Option<u64>,
}

impl StepRequest {
    /// 复制次数，缺省为一次。
    pub fn copies_or_default(&self) -> u64 {
        self.copies.unwrap_or(1)
    }
}

/// `drive` 请求。
#[derive(Debug, Deserialize)]
pub struct DriveRequest {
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

impl DriveRequest {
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
#[derive(Debug, Deserialize)]
pub struct OperandRequest {
    /// 记法系统 id。
    pub system: String,
    /// 输入项文本。
    pub term: String,
}

/// `parse` 与 `parse_tree` 请求。
#[derive(Debug, Deserialize)]
pub struct ParseRequest {
    /// 待解析的操作数。
    pub operand: OperandRequest,
}

/// `compare` 请求。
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
#[derive(Debug, Deserialize)]
pub struct TexRequest {
    /// 记法系统 id。
    pub system: String,
    /// 输入项文本。
    pub term: String,
}

/// `diagram_mountain` 请求。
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

/// 选择一份报告中数学整数的路径谓词。
pub type MathFields = fn(&str) -> bool;

/// 该值中没有任何字段是数学整数。
pub fn no_math(_path: &str) -> bool {
    false
}

/// 推导参数里的整数键。
pub fn reasoning_math(path: &str) -> bool {
    path.strip_prefix("reasoning[].params.")
        .is_some_and(|name| matches!(name, "index" | "value" | "copies" | "repetitions" | "remaining"))
}

/// 基本列报告的整数路径。
pub fn fs_math(path: &str) -> bool {
    matches!(path, "index" | "bms.copies") || reasoning_math(path)
}

/// 增长报告的整数路径。
pub fn growth_math(path: &str) -> bool {
    matches!(path, "index" | "value" | "state.index" | "state.value")
        || path
            .strip_prefix("state.stack[].")
            .is_some_and(|name| matches!(name, "index" | "remaining"))
        || reasoning_math(path)
}

/// 驱动报告的整数路径。
pub fn drive_math(path: &str) -> bool {
    matches!(path, "steps[].event.index" | "steps[].event.copies" | "steps[].event.bms.copies") || reasoning_math(path)
}

/// `fs` 请求里的宽整数路径。
pub fn fs_request_math(path: &str) -> bool {
    matches!(path, "index" | "budget")
}

/// `growth` 请求里的宽整数路径。
pub fn growth_request_math(path: &str) -> bool {
    matches!(path, "index" | "budget" | "steps")
}

/// `growth_resume` 请求里的宽整数路径；`state` 原样回传，不在此列。
pub fn growth_resume_request_math(path: &str) -> bool {
    matches!(path, "budget" | "steps")
}

/// `step` 请求里的宽整数路径。
pub fn step_request_math(path: &str) -> bool {
    path == "copies"
}

/// `drive` 请求里的宽整数路径。
pub fn drive_request_math(path: &str) -> bool {
    matches!(path, "budget" | "index" | "count") || matches!(path, "indices[]" | "copies[]")
}

/// 按请求名选择宽整数路径谓词；没有宽整数字段的请求返回 [`no_math`]。
pub fn request_math(name: &str) -> MathFields {
    match name {
        "fs" => fs_request_math,
        "growth" => growth_request_math,
        "growth_resume" => growth_resume_request_math,
        "step" => step_request_math,
        "drive" => drive_request_math,
        _ => no_math,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn requests_default_the_optional_numbers() {
        let fs: FsRequest = serde_json::from_value(serde_json::json!({ "system": "cnf", "term": "ω" })).unwrap();
        assert_eq!(fs.index_or_zero(), 0);
        assert_eq!(fs.budget_or_default(), DEFAULT_BUDGET);

        let step: StepRequest = serde_json::from_value(serde_json::json!({ "system": "hydra", "term": "((()))" })).unwrap();
        assert_eq!(step.copies_or_default(), 1);

        let drive: DriveRequest =
            serde_json::from_value(serde_json::json!({ "system": "cnf", "term": "ω", "op": "fs" })).unwrap();
        assert!(drive.indices.is_none());
        assert!(drive.copies.is_none());
        assert!(drive.count.is_none());
    }

    #[test]
    fn wide_integers_must_arrive_as_numbers() {
        let exact = u64::MAX;
        let request: FsRequest =
            serde_json::from_value(serde_json::json!({ "system": "cnf", "term": "ω", "index": exact })).unwrap();
        assert_eq!(request.index, Some(exact));

        let text = serde_json::json!({ "system": "cnf", "term": "ω", "index": exact.to_string() });
        assert!(serde_json::from_value::<FsRequest>(text).is_err());
    }

    #[test]
    fn drive_selects_the_reduction_by_count_presence() {
        let request: DriveRequest = serde_json::from_value(serde_json::json!({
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
    fn math_paths_cover_nested_reasoning_and_state() {
        assert!(fs_math("index"));
        assert!(fs_math("bms.copies"));
        assert!(growth_math("state.stack[].remaining"));
        assert!(drive_math("steps[].event.bms.copies"));
        assert!(reasoning_math("reasoning[].params.repetitions"));
        assert!(!no_math("index"));
        assert!(!fs_math("budget.limit"));
    }

    #[test]
    fn request_paths_name_only_the_configured_fields() {
        assert!(fs_request_math("index"));
        assert!(fs_request_math("budget"));
        assert!(!fs_request_math("system"));

        assert!(growth_request_math("steps"));
        assert!(growth_resume_request_math("budget"));
        // The resume state travels back unchanged, so it is not a request field.
        assert!(!growth_resume_request_math("state.index"));

        assert!(step_request_math("copies"));
        assert!(drive_request_math("indices[]"));
        assert!(drive_request_math("copies[]"));
        assert!(!drive_request_math("op"));

        assert!(!request_math("parse")("index"));
        assert!(request_math("fs")("budget"));
        assert!(!request_math("fs")("state.index"));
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
