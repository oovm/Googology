//! OpenGoogology 的轻量 Node-API 表面。
//!
//! 每个导出接受一个带类型的 JS 请求对象并返回一个 JS 对象。
//! 数学整数以 `bigint` 传输；参数解析、帮助
//! 文本、本地化与退出码属于 TypeScript 层，而
//! 每一条数学规则都位于 Rust 能力 crate 中。

#![deny(missing_docs)]

use serde::Serialize;
use serde_json::Value;
use wae::{CallContext, Error, JsValue, Result, function, register_module};

use googology::{
    engine::{
        Engine, Operand,
        diagram::{self, DiagramStep, DiagramStop},
    },
    growth::{Basis, GrowthStateRecord, Hierarchy},
    presentation::tex::render as render_tex,
    types::{
        error::GogError,
        system::{ComparisonKind, SystemId},
    },
};

mod bigint;
mod transport;

use transport::MathFields;

fn argument_error(message: impl Into<String>) -> Error {
    Error::new(format!("native/argument-invalid: {}", message.into()))
}

fn request(ctx: &CallContext) -> Result<Value> {
    let value = ctx.args().first().copied().ok_or_else(|| argument_error("a required request object is missing"))?;
    transport::request(value)
}

fn respond<T: Serialize + ?Sized>(ctx: &CallContext, value: &T, math: MathFields) -> Result<JsValue> {
    transport::respond(value, ctx.env(), math)
}

fn reasoning_math(path: &str) -> bool {
    path.strip_prefix("reasoning[].params.")
        .is_some_and(|name| matches!(name, "index" | "value" | "copies" | "repetitions" | "remaining"))
}

fn fs_math(path: &str) -> bool {
    matches!(path, "index" | "bms.copies") || reasoning_math(path)
}

fn growth_math(path: &str) -> bool {
    matches!(path, "index" | "value" | "state.index" | "state.value")
        || path
            .strip_prefix("state.stack[].")
            .is_some_and(|name| matches!(name, "index" | "remaining"))
        || reasoning_math(path)
}

fn drive_math(path: &str) -> bool {
    matches!(path, "steps[].event.index" | "steps[].event.copies" | "steps[].event.bms.copies") || reasoning_math(path)
}

fn fail(error: GogError) -> Error {
    match &error.diagnostic {
        Some(report) => {
            Error::new(serde_json::to_string(report).unwrap_or_else(|_| format!("{}: {}", error.code.as_str(), error.message)))
        }
        None => Error::new(format!("{}: {}", error.code.as_str(), error.message)),
    }
}

fn default_budget() -> u64 {
    8192
}

/// `fs` 请求：字段类型就是校验规则。
#[derive(serde::Deserialize)]
struct FsRequest {
    system: String,
    term: String,
    #[serde(default)]
    index: Option<u64>,
    #[serde(default)]
    budget: Option<u64>,
}

/// `growth` 请求。
#[derive(serde::Deserialize)]
struct GrowthRequest {
    system: String,
    term: String,
    #[serde(default)]
    hierarchy: Option<String>,
    #[serde(default)]
    basis: Option<String>,
    #[serde(default)]
    index: Option<u64>,
    #[serde(default)]
    budget: Option<u64>,
    #[serde(default)]
    steps: Option<u64>,
}

/// `growth_resume` 请求；`state` 是显式 JSON 边界的重放记录。
#[derive(serde::Deserialize)]
struct GrowthResumeRequest {
    state: Value,
    #[serde(default)]
    budget: Option<u64>,
    #[serde(default)]
    steps: Option<u64>,
}

/// `step` 请求。
#[derive(serde::Deserialize)]
struct StepRequest {
    system: String,
    term: String,
    #[serde(default)]
    copies: Option<u64>,
}

/// `drive` 请求。
#[derive(serde::Deserialize)]
struct DriveRequest {
    system: String,
    term: String,
    #[serde(default)]
    budget: Option<u64>,
    op: String,
    #[serde(default)]
    mode: Option<String>,
    #[serde(default)]
    indices: Option<Vec<u64>>,
    #[serde(default)]
    copies: Option<Vec<u64>>,
    #[serde(default)]
    count: Option<u64>,
    #[serde(default)]
    index: Option<u64>,
}

fn typed_request<T: serde::de::DeserializeOwned>(ctx: &CallContext, name: &str) -> Result<T> {
    let value = ctx.args().first().copied().ok_or_else(|| argument_error("a required request object is missing"))?;
    let json = transport::request(value)?;
    serde_json::from_value(json).map_err(|error| argument_error(format!("{name} request: {error}")))
}

fn request_system(raw: &str) -> Result<SystemId> {
    SystemId::parse(raw).ok_or_else(|| argument_error(format!("unknown system `{raw}`")))
}

fn frame_limit(steps: u64) -> Result<Option<usize>> {
    match steps {
        0 => Ok(None),
        value => usize::try_from(value).map(Some).map_err(|_| argument_error("`steps` is too large")),
    }
}

fn system_field(value: &Value, name: &str) -> Result<SystemId> {
    let raw = value.get(name).and_then(Value::as_str).ok_or_else(|| argument_error(format!("`{name}` must be a system id")))?;
    SystemId::parse(raw).ok_or_else(|| argument_error(format!("unknown system `{raw}`")))
}

fn term_field(value: &Value) -> Result<String> {
    value.get("term").and_then(Value::as_str).map(str::to_string).ok_or_else(|| argument_error("`term` must be a string"))
}

fn operand_field(request: &Value, name: &str) -> Result<Operand> {
    let value = request.get(name).ok_or_else(|| argument_error(format!("`{name}` is required")))?;
    Ok(Operand::new(system_field(value, "system")?, term_field(value)?))
}

fn optional_kind(request: &Value) -> Result<Option<ComparisonKind>> {
    match request.get("kind") {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(raw)) => {
            ComparisonKind::parse(raw).map(Some).ok_or_else(|| argument_error(format!("unknown comparison kind `{raw}`")))
        }
        Some(_) => Err(argument_error("`kind` must be a string or null")),
    }
}

/// 原生绑定的版本。
#[function]
fn version(ctx: CallContext) -> Result<JsValue> {
    ctx.env().string(env!("CARGO_PKG_VERSION"))
}

/// 能力矩阵。
#[function]
fn systems(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.systems(), transport::no_math)
}

/// 规则注册表。
#[function]
fn rules(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.rules(), transport::no_math)
}

/// 桥注册表。
#[function]
fn bridges(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.bridges(), transport::no_math)
}

/// 解析并规范化一个操作数。
#[function]
fn parse(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let operand = operand_field(&request, "operand")?;
    Engine.parse(operand).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 解析一种保留其字面书写形式的记法。
#[function]
fn parse_tree(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let operand = operand_field(&request, "operand")?;
    Engine.parse_tree(operand).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 比较两个操作数。
#[function]
fn compare(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let left = operand_field(&request, "left")?;
    let right = operand_field(&request, "right")?;
    let kind = optional_kind(&request)?;
    Engine.compare(left, right, kind).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 为一个操作数定阶。
#[function]
fn rank(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let operand = Operand::new(system, term_field(&request)?);
    let kind = optional_kind(&request)?;
    Engine.rank(operand, kind).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 观察一个基本列步。
#[function]
fn fs(ctx: CallContext) -> Result<JsValue> {
    let request: FsRequest = typed_request(&ctx, "fs")?;
    let system = request_system(&request.system)?;
    let index = request.index.unwrap_or(0);
    let budget = request.budget.unwrap_or_else(default_budget);
    Engine.fs(system, &request.term, index, budget).map_err(fail).and_then(|report| respond(&ctx, &report, fs_math))
}

/// 在一个操作数上求值一个推导层级。
#[function]
fn growth(ctx: CallContext) -> Result<JsValue> {
    let request: GrowthRequest = typed_request(&ctx, "growth")?;
    let system = request_system(&request.system)?;
    let hierarchy = match request.hierarchy.as_deref() {
        None => Hierarchy::Fast,
        Some(raw) => {
            Hierarchy::parse(raw).ok_or_else(|| argument_error(format!("unknown hierarchy `{raw}`; use fgh or hardy")))?
        }
    };
    let basis = match request.basis.as_deref() {
        None => None,
        Some(raw) => Some(
            Basis::parse(raw)
                .ok_or_else(|| argument_error(format!("unknown basis `{raw}`; use native, cnf, veblen, bocf or mocf")))?,
        ),
    };
    Engine
        .growth_bounded(
            Operand::new(system, request.term),
            hierarchy,
            request.index.unwrap_or(0),
            request.budget.unwrap_or_else(default_budget),
            basis,
            frame_limit(request.steps.unwrap_or(0))?,
        )
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report, growth_math))
}

/// 从其记录的状态续跑一次增长求值。
#[function]
fn growth_resume(ctx: CallContext) -> Result<JsValue> {
    let request: GrowthResumeRequest = typed_request(&ctx, "growth_resume")?;
    let state = serde_json::from_value::<GrowthStateRecord>(request.state)
        .map_err(|error| argument_error(format!("invalid `state`: {error}")))?;
    Engine
        .growth_resume(
            state,
            request.budget.unwrap_or_else(default_budget),
            frame_limit(request.steps.unwrap_or(0))?,
        )
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report, growth_math))
}

/// 由一个 BM4 项渲染山形图。
#[function]
fn diagram_mountain(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let term = term_field(&request)?;
    diagram::mountain(&term).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 渲染已经计算好的基本列取样。
#[function]
fn diagram_expansion(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let source = request.get("source").and_then(Value::as_str);
    let samples = request
        .get("samples")
        .and_then(Value::as_array)
        .ok_or_else(|| argument_error("`samples` must be an array of strings"))?
        .iter()
        .map(|value| value.as_str().map(str::to_string))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| argument_error("`samples` must contain only strings"))?;
    let stop = match request.get("stop") {
        None | Some(Value::Null) => None,
        Some(value) => Some(
            serde_json::from_value::<DiagramStop>(value.clone())
                .map_err(|error| argument_error(format!("invalid `stop`: {error}")))?,
        ),
    };
    diagram::samples(system, source, &samples, stop).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 将一个已解析的项渲染为 TeX 片段。
#[function]
fn tex(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let value = render_tex(system, &term).map_err(fail)?;
    ctx.env().string(&value)
}

/// 渲染已经记录的连续展开步。
#[function]
fn diagram_reduction(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let source = request.get("source").and_then(Value::as_str).ok_or_else(|| argument_error("`source` must be a string"))?;
    let steps = request.get("steps").cloned().ok_or_else(|| argument_error("`steps` is required")).and_then(|value| {
        serde_json::from_value::<Vec<DiagramStep>>(value).map_err(|error| argument_error(format!("invalid `steps`: {error}")))
    })?;
    diagram::reduction(system, source, &steps).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 执行一个确定性的推导步。
#[function]
fn step(ctx: CallContext) -> Result<JsValue> {
    let request: StepRequest = typed_request(&ctx, "step")?;
    let system = request_system(&request.system)?;
    Engine
        .step(system, &request.term, request.copies.unwrap_or(1))
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report, reasoning_math as MathFields))
}

/// 通过统一执行器驱动一个请求。
#[function]
fn drive(ctx: CallContext) -> Result<JsValue> {
    let request: DriveRequest = typed_request(&ctx, "drive")?;
    let system = request_system(&request.system)?;
    let term = request.term;
    let budget = request.budget.unwrap_or_else(default_budget);
    let indices = request.indices.unwrap_or_default();
    let copies = request.copies.unwrap_or_default();
    let report = match request.op.as_str() {
        "fs" => match request.count {
            Some(count) => {
                let count = usize::try_from(count).map_err(|_| argument_error("`count` does not fit this platform"))?;
                Engine.reduction(system, &term, request.index.unwrap_or(0), count, budget)
            }
            None => match request.mode.as_deref().unwrap_or("sample") {
                "sample" => Engine.sample(system, &term, &indices, budget),
                "run" => Engine.run(system, &term, &indices, budget),
                other => return Err(argument_error(format!("unknown drive mode `{other}`; use sample or run"))),
            },
        },
        "step" => {
            let count = usize::try_from(request.count.unwrap_or(1))
                .map_err(|_| argument_error("`count` does not fit this platform"))?;
            Engine.run_steps(system, &term, count, budget)
        }
        "chop" => Engine.chop(system, &term, &copies, budget),
        other => return Err(argument_error(format!("unknown drive op `{other}`; use fs, step or chop"))),
    };
    report.map_err(fail).and_then(|report| respond(&ctx, &report, drive_math))
}

/// 将一个操作数转换到目标系统。
#[function]
fn convert(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let operand = operand_field(&request, "from")?;
    let target = request.get("to").and_then(Value::as_str).ok_or_else(|| argument_error("`to` must be a system id"))?;
    let to = SystemId::parse(target).ok_or_else(|| argument_error(format!("unknown system `{target}`")))?;
    let require = match request.get("require").and_then(Value::as_str) {
        None => googology::bridge::Preservation::Ordinal,
        Some(raw) => googology::bridge::Preservation::parse(raw)
            .ok_or_else(|| argument_error(format!("unknown relation `{raw}`; use ordinal or image")))?,
    };
    Engine.convert_with(operand, to, require).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

register_module![
    version,
    systems,
    rules,
    bridges,
    parse,
    parse_tree,
    compare,
    rank,
    fs,
    growth,
    growth_resume,
    step,
    drive,
    convert,
    tex,
    diagram_mountain,
    diagram_expansion,
    diagram_reduction
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn requests_default_the_optional_numbers() {
        let fs: FsRequest = serde_json::from_value(serde_json::json!({ "system": "cnf", "term": "ω" })).unwrap();
        assert_eq!(fs.index, None);
        assert_eq!(fs.budget, None);

        let step: StepRequest = serde_json::from_value(serde_json::json!({ "system": "hydra", "term": "((()))" })).unwrap();
        assert_eq!(step.copies, None);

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
        assert_eq!(request.index, Some(5));
    }
}
