//! Thin Node-API surface for OpenGoogology.
//!
//! Every export accepts one typed JS request object and returns a JS object.
//! Mathematical integers are transported as `bigint`; argument parsing, help
//! text, localization and exit codes belong to the TypeScript layer, while
//! every mathematical rule lives in the Rust capability crates.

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

fn optional_u64(request: &Value, name: &str, fallback: u64) -> Result<u64> {
    match request.get(name) {
        None | Some(Value::Null) => Ok(fallback),
        Some(value) => match value.as_u64() {
            Some(number) => Ok(number),
            None => value
                .as_str()
                .filter(|text| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit()))
                .and_then(|text| text.parse().ok())
                .ok_or_else(|| argument_error(format!("`{name}` must be a non-negative integer or decimal string"))),
        },
    }
}

fn optional_hierarchy(request: &Value) -> Result<Hierarchy> {
    match request.get("hierarchy").and_then(Value::as_str) {
        None => Ok(Hierarchy::Fast),
        Some(raw) => {
            Hierarchy::parse(raw).ok_or_else(|| argument_error(format!("unknown hierarchy `{raw}`; use fgh or hardy")))
        }
    }
}

fn optional_basis(request: &Value) -> Result<Option<Basis>> {
    match request.get("basis") {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(raw)) => Basis::parse(raw)
            .map(Some)
            .ok_or_else(|| argument_error(format!("unknown basis `{raw}`; use native, cnf, veblen, bocf or mocf"))),
        Some(_) => Err(argument_error("`basis` must be a string or null")),
    }
}

fn index_list(request: &Value, name: &str) -> Result<Vec<u64>> {
    match request.get(name) {
        None | Some(Value::Null) => Ok(Vec::new()),
        Some(Value::Array(items)) => items
            .iter()
            .map(|value| {
                if let Some(number) = value.as_u64() {
                    return Ok(number);
                }
                value
                    .as_str()
                    .filter(|text| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit()))
                    .and_then(|text| text.parse().ok())
                    .ok_or_else(|| argument_error(format!("`{name}` must contain only non-negative integers")))
            })
            .collect(),
        Some(_) => Err(argument_error(format!("`{name}` must be an array"))),
    }
}

/// Version of the native binding.
#[function]
fn version(ctx: CallContext) -> Result<JsValue> {
    ctx.env().string(env!("CARGO_PKG_VERSION"))
}

/// Capability matrix.
#[function]
fn systems(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.systems(), transport::no_math)
}

/// Rule registry.
#[function]
fn rules(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.rules(), transport::no_math)
}

/// Bridge registry.
#[function]
fn bridges(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.bridges(), transport::no_math)
}

/// Parses and normalizes one operand.
#[function]
fn parse(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let operand = operand_field(&request, "operand")?;
    Engine.parse(operand).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// Parses a notation that keeps its literal written form.
#[function]
fn parse_tree(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let operand = operand_field(&request, "operand")?;
    Engine.parse_tree(operand).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// Compares two operands.
#[function]
fn compare(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let left = operand_field(&request, "left")?;
    let right = operand_field(&request, "right")?;
    let kind = optional_kind(&request)?;
    Engine.compare(left, right, kind).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// Ranks one operand.
#[function]
fn rank(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let operand = Operand::new(system, term_field(&request)?);
    let kind = optional_kind(&request)?;
    Engine.rank(operand, kind).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// Observes one fundamental-sequence step.
#[function]
fn fs(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let index = optional_u64(&request, "index", 0)?;
    let budget = optional_u64(&request, "budget", 8192)?;
    Engine.fs(system, &term, index, budget).map_err(fail).and_then(|report| respond(&ctx, &report, fs_math))
}

/// Evaluates a derivation hierarchy on one operand.
#[function]
fn growth(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let hierarchy = optional_hierarchy(&request)?;
    let basis = optional_basis(&request)?;
    let index = optional_u64(&request, "index", 0)?;
    let budget = optional_u64(&request, "budget", 8192)?;
    let steps = optional_u64(&request, "steps", 0)?;
    let max_frames = (steps > 0).then_some(usize::try_from(steps).map_err(|_| argument_error("`steps` is too large"))?);
    Engine
        .growth_bounded(Operand::new(system, term), hierarchy, index, budget, basis, max_frames)
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report, growth_math))
}

/// Continues one growth evaluation from its recorded state.
#[function]
fn growth_resume(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let state = request
        .get("state")
        .cloned()
        .ok_or_else(|| argument_error("`state` is required"))
        .and_then(|value| {
            serde_json::from_value::<GrowthStateRecord>(value)
                .map_err(|error| argument_error(format!("invalid `state`: {error}")))
        })?;
    let budget = optional_u64(&request, "budget", 8192)?;
    let steps = optional_u64(&request, "steps", 0)?;
    let max_frames = (steps > 0).then_some(usize::try_from(steps).map_err(|_| argument_error("`steps` is too large"))?);
    Engine.growth_resume(state, budget, max_frames).map_err(fail).and_then(|report| respond(&ctx, &report, growth_math))
}

/// Renders a mountain figure from a BM4 term.
#[function]
fn diagram_mountain(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let term = term_field(&request)?;
    diagram::mountain(&term).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// Renders already-computed fundamental-sequence samples.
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

/// Renders one parsed term as a TeX fragment.
#[function]
fn tex(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let value = render_tex(system, &term).map_err(fail)?;
    ctx.env().string(&value)
}

/// Renders already-recorded continuous expansion steps.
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

/// Performs one deterministic derivation step.
#[function]
fn step(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let copies = optional_u64(&request, "copies", 1)?;
    Engine.step(system, &term, copies).map_err(fail).and_then(|report| respond(&ctx, &report, reasoning_math as MathFields))
}

/// Drives one request through the unified executor.
#[function]
fn drive(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let budget = optional_u64(&request, "budget", 8192)?;
    let op = request.get("op").and_then(Value::as_str).ok_or_else(|| argument_error("`op` must be `fs`, `step` or `chop`"))?;
    let report = match op {
        "fs" => {
            if request.get("count").is_some_and(|value| !value.is_null()) {
                let count = usize::try_from(optional_u64(&request, "count", 1)?)
                    .map_err(|_| argument_error("`count` does not fit this platform"))?;
                let index = optional_u64(&request, "index", 0)?;
                Engine.reduction(system, &term, index, count, budget)
            } else {
                let indices = index_list(&request, "indices")?;
                match request.get("mode").and_then(Value::as_str).unwrap_or("sample") {
                    "sample" => Engine.sample(system, &term, &indices, budget),
                    "run" => Engine.run(system, &term, &indices, budget),
                    other => return Err(argument_error(format!("unknown drive mode `{other}`; use sample or run"))),
                }
            }
        }
        "step" => {
            let count = usize::try_from(optional_u64(&request, "count", 1)?)
                .map_err(|_| argument_error("`count` does not fit this platform"))?;
            Engine.run_steps(system, &term, count, budget)
        }
        "chop" => {
            let copies = index_list(&request, "copies")?;
            Engine.chop(system, &term, &copies, budget)
        }
        other => return Err(argument_error(format!("unknown drive op `{other}`; use fs, step or chop"))),
    };
    report.map_err(fail).and_then(|report| respond(&ctx, &report, drive_math))
}

/// Converts one operand to a target system.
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
