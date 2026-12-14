//! Typed object transport between the JavaScript host and this binding.
//!
//! Requests arrive as JS objects and results leave as JS objects. Mathematical
//! integers are mapped to and from `bigint` at explicitly named paths; every
//! other value keeps its JSON shape. No report is serialized as one JSON
//! string, so a `u64` never passes through `f64`.

use serde::Serialize;
use serde_json::Value as Json;
use wae::{
    Env, Error, JsValue, Result,
    sys::{napi_bigint, napi_boolean, napi_null, napi_number, napi_object, napi_string},
};

use crate::bigint;

/// Path predicate that selects the mathematical integers of one report.
pub type MathFields = fn(&str) -> bool;

/// No field of the value is a mathematical integer.
pub fn no_math(_path: &str) -> bool {
    false
}

/// Reads one JS request value as JSON, mapping `bigint` to a decimal string.
///
/// The Rust parsers already accept decimal strings for every `u64` request
/// field, so this keeps one documented boundary for exact integers.
pub fn request(value: JsValue) -> Result<Json> {
    let kind = value.type_of()?;
    if kind == napi_bigint {
        return Ok(Json::String(bigint::read(value)?.to_string()));
    }
    if kind == napi_null || value.is_undefined()? {
        return Ok(Json::Null);
    }
    if kind == napi_boolean {
        return Ok(Json::Bool(value.as_bool()?));
    }
    if kind == napi_number {
        let number = value.as_f64()?;
        if let Ok(integer) = value.as_i64() {
            if number == integer as f64 {
                return Ok(Json::Number(integer.into()));
            }
        }
        return serde_json::Number::from_f64(number)
            .map(Json::Number)
            .ok_or_else(|| Error::new("native/argument-invalid: expected a finite number"));
    }
    if kind == napi_string {
        return Ok(Json::String(value.as_string()?));
    }
    if kind == napi_object {
        if value.is_array()? {
            let length = value.get_named("length")?.as_i64()?.max(0);
            let mut items = Vec::with_capacity(length as usize);
            for index in 0..length as u32 {
                items.push(request(value.element(index)?)?);
            }
            return Ok(Json::Array(items));
        }
        let names = value.property_names()?;
        let length = names.get_named("length")?.as_i64()?.max(0);
        let mut map = serde_json::Map::with_capacity(length as usize);
        for index in 0..length as u32 {
            let key = names.element(index)?.as_string()?;
            map.insert(key.clone(), request(value.get_named(&key)?)?);
        }
        return Ok(Json::Object(map));
    }
    Err(Error::new(format!("native/argument-invalid: expected a JSON value, got {}", value.describe())))
}

/// Writes one JSON report as a JS value, turning the selected fields into `bigint`.
pub fn respond<T: Serialize + ?Sized>(value: &T, env: Env, math: MathFields) -> Result<JsValue> {
    let json = serde_json::to_value(value).map_err(|error| Error::new(format!("internal: {error}")))?;
    to_js(env, &json, "", math)
}

fn to_js(env: Env, value: &Json, path: &str, math: MathFields) -> Result<JsValue> {
    match value {
        Json::Null => env.null(),
        Json::Bool(inner) => env.boolean(*inner),
        Json::Number(number) if math(path) => {
            let exact =
                number.as_u64().ok_or_else(|| Error::new(format!("internal: `{path}` is not a non-negative integer")))?;
            bigint::create(env, exact)
        }
        Json::Number(number) => match number.as_i64() {
            Some(inner) => env.int64(inner),
            None => env.double(number.as_f64().unwrap_or(f64::NAN)),
        },
        Json::String(text) if math(path) => {
            let exact = text.parse::<u64>().map_err(|_| Error::new(format!("internal: `{path}` is not a decimal integer")))?;
            bigint::create(env, exact)
        }
        Json::String(text) => env.string(text),
        Json::Array(items) => {
            let array = env.array_with_length(items.len())?;
            let child = format!("{path}[]");
            for (index, item) in items.iter().enumerate() {
                array.set_element(index as u32, to_js(env, item, &child, math)?)?;
            }
            Ok(array)
        }
        Json::Object(map) => {
            let object = env.object()?;
            for (key, item) in map {
                let child = if path.is_empty() { key.clone() } else { format!("{path}.{key}") };
                object.set_named(key, to_js(env, item, &child, math)?)?;
            }
            Ok(object)
        }
    }
}
