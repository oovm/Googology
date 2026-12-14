//! Browser WebAssembly surface for OpenGoogology.
//!
//! Every export accepts one JSON request and returns a JSON string. Mathematical
//! rules stay in the Rust capability crates; this crate only adapts values for the browser.

#![deny(missing_docs)]

use serde::Serialize;
use serde_json::Value;
use wasm_bindgen::prelude::*;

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

fn argument_error(message: impl Into<String>) -> JsValue {
    JsValue::from_str(&format!("wasm/argument-invalid: {}", message.into()))
}

fn request(raw: &str) -> Result<Value, JsValue> {
    serde_json::from_str(raw).map_err(|error| argument_error(format!("expected a JSON object: {error}")))
}

fn respond<T: Serialize + ?Sized>(value: &T) -> Result<String, JsValue> {
    serde_json::to_string(value).map_err(|error| JsValue::from_str(&format!("wasm/internal: {error}")))
}

fn fail(error: GogError) -> JsValue {
    match &error.diagnostic {
        Some(report) => JsValue::from_str(
            &serde_json::to_string(report).unwrap_or_else(|_| format!("{}: {}", error.code.as_str(), error.message)),
        ),
        None => JsValue::from_str(&format!("{}: {}", error.code.as_str(), error.message)),
    }
}

fn system_field(value: &Value, name: &str) -> Result<SystemId, JsValue> {
    let raw = value.get(name).and_then(Value::as_str).ok_or_else(|| argument_error(format!("`{name}` must be a system id")))?;
    SystemId::parse(raw).ok_or_else(|| argument_error(format!("unknown system `{raw}`")))
}

fn term_field(value: &Value) -> Result<String, JsValue> {
    value.get("term").and_then(Value::as_str).map(str::to_string).ok_or_else(|| argument_error("`term` must be a string"))
}

fn operand_field(request: &Value, name: &str) -> Result<Operand, JsValue> {
    let value = request.get(name).ok_or_else(|| argument_error(format!("`{name}` is required")))?;
    Ok(Operand::new(system_field(value, "system")?, term_field(value)?))
}

fn optional_kind(request: &Value) -> Result<Option<ComparisonKind>, JsValue> {
    match request.get("kind") {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(raw)) => {
            ComparisonKind::parse(raw).map(Some).ok_or_else(|| argument_error(format!("unknown comparison kind `{raw}`")))
        }
        Some(_) => Err(argument_error("`kind` must be a string or null")),
    }
}

fn optional_u64(request: &Value, name: &str, fallback: u64) -> Result<u64, JsValue> {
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

fn optional_hierarchy(request: &Value) -> Result<Hierarchy, JsValue> {
    match request.get("hierarchy").and_then(Value::as_str) {
        None => Ok(Hierarchy::Fast),
        Some(raw) => {
            Hierarchy::parse(raw).ok_or_else(|| argument_error(format!("unknown hierarchy `{raw}`; use fgh or hardy")))
        }
    }
}

fn optional_basis(request: &Value) -> Result<Option<Basis>, JsValue> {
    match request.get("basis") {
        None | Some(Value::Null) => Ok(None),
        Some(Value::String(raw)) => Basis::parse(raw)
            .map(Some)
            .ok_or_else(|| argument_error(format!("unknown basis `{raw}`; use native, cnf, veblen, bocf or mocf"))),
        Some(_) => Err(argument_error("`basis` must be a string or null")),
    }
}

fn index_list(request: &Value, name: &str) -> Result<Vec<u64>, JsValue> {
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

/// Version of the browser binding as a JSON string.
#[wasm_bindgen]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_string()
}

/// Capability matrix as a JSON string.
#[wasm_bindgen]
pub fn systems() -> Result<String, JsValue> {
    respond(&Engine.systems())
}

/// Rule registry as a JSON string.
#[wasm_bindgen]
pub fn rules() -> Result<String, JsValue> {
    respond(&Engine.rules())
}

/// Bridge registry as a JSON string.
#[wasm_bindgen]
pub fn bridges() -> Result<String, JsValue> {
    respond(&Engine.bridges())
}

/// Parses and normalizes one operand.
#[wasm_bindgen]
pub fn parse(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let operand = operand_field(&request, "operand")?;
    Engine.parse(operand).map_err(fail).and_then(|report| respond(&report))
}

/// Parses a notation that keeps its literal written form.
#[wasm_bindgen]
pub fn parse_tree(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let operand = operand_field(&request, "operand")?;
    Engine.parse_tree(operand).map_err(fail).and_then(|report| respond(&report))
}

/// Compares two operands.
#[wasm_bindgen]
pub fn compare(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let left = operand_field(&request, "left")?;
    let right = operand_field(&request, "right")?;
    let kind = optional_kind(&request)?;
    Engine.compare(left, right, kind).map_err(fail).and_then(|report| respond(&report))
}

/// Ranks one operand.
#[wasm_bindgen]
pub fn rank(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let system = system_field(&request, "system")?;
    let operand = Operand::new(system, term_field(&request)?);
    let kind = optional_kind(&request)?;
    Engine.rank(operand, kind).map_err(fail).and_then(|report| respond(&report))
}

/// Observes one fundamental-sequence step.
#[wasm_bindgen]
pub fn fs(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let index = optional_u64(&request, "index", 0)?;
    let budget = optional_u64(&request, "budget", 8192)?;
    Engine.fs(system, &term, index, budget).map_err(fail).and_then(|report| respond(&report))
}

/// Evaluates a derivation hierarchy on one operand.
#[wasm_bindgen]
pub fn growth(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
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
        .and_then(|report| respond(&report))
}

/// Continues one growth evaluation from its recorded state.
#[wasm_bindgen]
pub fn growth_resume(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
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
    Engine.growth_resume(state, budget, max_frames).map_err(fail).and_then(|report| respond(&report))
}

/// Performs one deterministic derivation step.
#[wasm_bindgen]
pub fn step(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let copies = optional_u64(&request, "copies", 1)?;
    Engine.step(system, &term, copies).map_err(fail).and_then(|report| respond(&report))
}

/// Converts one operand to a target system.
#[wasm_bindgen]
pub fn convert(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let operand = operand_field(&request, "from")?;
    let target = request.get("to").and_then(Value::as_str).ok_or_else(|| argument_error("`to` must be a system id"))?;
    let to = SystemId::parse(target).ok_or_else(|| argument_error(format!("unknown system `{target}`")))?;
    let require = match request.get("require").and_then(Value::as_str) {
        None => googology::bridge::Preservation::Ordinal,
        Some(raw) => googology::bridge::Preservation::parse(raw)
            .ok_or_else(|| argument_error(format!("unknown relation `{raw}`; use ordinal or image")))?,
    };
    Engine.convert_with(operand, to, require).map_err(fail).and_then(|report| respond(&report))
}

/// Drives one request through the unified executor.
#[wasm_bindgen]
pub fn drive(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    let budget = optional_u64(&request, "budget", 8192)?;
    let op = request.get("op").and_then(Value::as_str).ok_or_else(|| argument_error("`op` must be `fs`, `step` or `chop`"))?;
    let report = match op {
        "fs" => {
            let indices = index_list(&request, "indices")?;
            match request.get("mode").and_then(Value::as_str).unwrap_or("sample") {
                "sample" => Engine.sample(system, &term, &indices, budget),
                "run" => Engine.run(system, &term, &indices, budget),
                other => return Err(argument_error(format!("unknown drive mode `{other}`; use sample or run"))),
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
    report.map_err(fail).and_then(|report| respond(&report))
}

/// Renders one parsed term as a TeX fragment.
#[wasm_bindgen]
pub fn tex(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let system = system_field(&request, "system")?;
    let term = term_field(&request)?;
    render_tex(system, &term).map_err(fail)
}

/// Renders a mountain figure from a BM4 term.
#[wasm_bindgen]
pub fn diagram_mountain(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let term = term_field(&request)?;
    diagram::mountain(&term).map_err(fail).and_then(|report| respond(&report))
}

/// Renders already-computed fundamental-sequence samples.
#[wasm_bindgen]
pub fn diagram_expansion(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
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
    diagram::samples(system, source, &samples, stop).map_err(fail).and_then(|report| respond(&report))
}

/// Renders already-recorded continuous expansion steps.
#[wasm_bindgen]
pub fn diagram_reduction(request_json: &str) -> Result<String, JsValue> {
    let request = request(request_json)?;
    let system = system_field(&request, "system")?;
    let source = request.get("source").and_then(Value::as_str).ok_or_else(|| argument_error("`source` must be a string"))?;
    let steps = request.get("steps").cloned().ok_or_else(|| argument_error("`steps` is required")).and_then(|value| {
        serde_json::from_value::<Vec<DiagramStep>>(value).map_err(|error| argument_error(format!("invalid `steps`: {error}")))
    })?;
    diagram::reduction(system, source, &steps).map_err(fail).and_then(|report| respond(&report))
}
