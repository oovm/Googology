//! Thin Node-API surface for OpenGoogology.
//!
//! Every export accepts one JSON request or performs one read-only query and
//! returns a JSON string. Argument parsing, help text, localization and exit
//! codes belong to the TypeScript layer; every mathematical rule lives in
//! `gog-core`.

#![deny(missing_docs)]

use serde::Serialize;
use serde_json::Value;
use wae::{CallContext, Error, JsValue, Result, function, register_module};

use gog_core::{ComparisonKind, DiagramKind, DiagramRequest, Engine, ExpansionMode, GogError, Operand, SystemId};

fn argument_error(message: impl Into<String>) -> Error {
    Error::new(format!("native/argument-invalid: {}", message.into()))
}

fn text(ctx: &CallContext, index: usize) -> Result<String> {
    ctx.args().get(index).copied().ok_or_else(|| argument_error("a required argument is missing"))?.as_string()
}

fn request(ctx: &CallContext) -> Result<Value> {
    let raw = text(ctx, 0)?;
    serde_json::from_str(&raw).map_err(|error| argument_error(format!("expected a JSON object: {error}")))
}

fn respond<T: Serialize + ?Sized>(ctx: &CallContext, value: &T) -> Result<JsValue> {
    let text = serde_json::to_string(value).map_err(|error| Error::new(format!("internal: {error}")))?;
    ctx.env().string(&text)
}

fn fail(error: GogError) -> Error {
    Error::new(format!("{}: {}", error.code.as_str(), error.message))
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

/// Version of the native binding as a JSON string.
#[function]
fn version(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, env!("CARGO_PKG_VERSION"))
}

/// Capability matrix as a JSON string.
#[function]
fn systems(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.systems())
}

/// Rule registry as a JSON string.
#[function]
fn rules(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.rules())
}

/// Bridge registry as a JSON string.
#[function]
fn bridges(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.bridges())
}

/// Parses and normalizes one operand.
#[function]
fn parse(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let operand = operand_field(&request, "operand")?;
    Engine.parse(operand).map_err(fail).and_then(|report| respond(&ctx, &report))
}

/// Compares two operands.
#[function]
fn compare(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let left = operand_field(&request, "left")?;
    let right = operand_field(&request, "right")?;
    let kind = optional_kind(&request)?;
    Engine.compare(left, right, kind).map_err(fail).and_then(|report| respond(&ctx, &report))
}

/// Ranks one operand.
#[function]
fn rank(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let operand = Operand::new(system, term_field(&request)?);
    let kind = optional_kind(&request)?;
    Engine.rank(operand, kind).map_err(fail).and_then(|report| respond(&ctx, &report))
}

/// Observes one fundamental-sequence step.
#[function]
fn fs(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let index = optional_u64(&request, "index", 0)?;
    let budget = optional_u64(&request, "budget", 8192)?;
    Engine.fs(system, &term, index, budget).map_err(fail).and_then(|report| respond(&ctx, &report))
}

/// Renders a deterministic figure and its machine-readable summary.
#[function]
fn diagram(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let raw_kind = request.get("kind").and_then(Value::as_str).ok_or_else(|| argument_error("`kind` must be a figure kind"))?;
    let kind = DiagramKind::parse(raw_kind).ok_or_else(|| argument_error(format!("unknown figure kind `{raw_kind}`")))?;
    let mode = match request.get("mode") {
        None | Some(Value::Null) => None,
        Some(Value::String(raw)) => {
            Some(ExpansionMode::parse(raw).ok_or_else(|| argument_error(format!("unknown expansion mode `{raw}`")))?)
        }
        Some(_) => return Err(argument_error("`mode` must be a string or null")),
    };
    let take = optional_u64(&request, "take", 4)?;
    let index = optional_u64(&request, "index", 0)?;
    let budget = optional_u64(&request, "budget", 8192)?;
    let take = u32::try_from(take).map_err(|_| argument_error("`take` is too large"))?;
    Engine
        .diagram(DiagramRequest { system, term, kind, mode, take, index, budget })
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report))
}

/// Converts one operand to a target system.
#[function]
fn convert(ctx: CallContext) -> Result<JsValue> {
    let request = request(&ctx)?;
    let operand = operand_field(&request, "from")?;
    let target = request.get("to").and_then(Value::as_str).ok_or_else(|| argument_error("`to` must be a system id"))?;
    let to = SystemId::parse(target).ok_or_else(|| argument_error(format!("unknown system `{target}`")))?;
    Engine.convert(operand, to).map_err(fail).and_then(|report| respond(&ctx, &report))
}

register_module![version, systems, rules, bridges, parse, compare, rank, fs, convert, diagram];
