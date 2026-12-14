//! 请求与响应的宿主值转换。
//!
//! 请求以 JS 对象到达，`bigint` 读成精确的 JSON 整数；结果以 JS 对象
//! 离开，报告里由路径谓词选中的字段写成 `bigint`。转换由 WAE 提供，
//! 本模块只把报告类型和谓词接起来。

use serde::Serialize;
use serde_json::Value as Json;
use wae::{Env, Error, JsValue, Result, js_to_json, json_to_js_with};

pub use wae::{MathFields, no_math};

/// 将一个 JS 请求值读作 JSON，`bigint` 保持精确整数。
///
/// 请求字段的类型化校验由各入口的 Rust 结构体完成；这里只保留
/// 宿主值到数据模型的形状转换。
pub fn request(value: JsValue) -> Result<Json> {
    js_to_json(value)
}

/// 将一份 JSON 报告写为 JS 值，把选中的字段转换为 `bigint`。
pub fn respond<T: Serialize + ?Sized>(value: &T, env: Env, math: MathFields) -> Result<JsValue> {
    let json = serde_json::to_value(value).map_err(|error| Error::new(format!("internal: {error}")))?;
    json_to_js_with(env, &json, math)
}
