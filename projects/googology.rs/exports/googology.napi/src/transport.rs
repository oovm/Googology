//! JavaScript 宿主与本绑定之间的带类型对象传输。
//!
//! 请求以 JS 对象到达，结果以 JS 对象离开。数学
//! 整数在显式命名的路径上与 `bigint` 相互映射；其他
//! 每个值保持其 JSON 形状。没有任何报告被序列化为单个 JSON
//! 字符串，因此 `u64` 从不经过 `f64`。

use serde::Serialize;
use serde_json::Value as Json;
use wae::{
    Env, Error, JsValue, Result,
    sys::{napi_bigint, napi_boolean, napi_null, napi_number, napi_object, napi_string},
};

use crate::bigint;

/// 选择一份报告中数学整数的路径谓词。
pub type MathFields = fn(&str) -> bool;

/// 该值中没有任何字段是数学整数。
pub fn no_math(_path: &str) -> bool {
    false
}

/// 将一个 JS 请求值读作 JSON，把 `bigint` 映射为十进制字符串。
///
/// Rust 解析器已经为每个 `u64` 请求字段接受十进制字符串，
/// 因此这为精确整数保留了单一的、有文档记录的边界。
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

/// 将一份 JSON 报告写为 JS 值，把选中的字段转换为 `bigint`。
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
