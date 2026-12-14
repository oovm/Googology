//! 请求与响应的宿主值转换。
//!
//! 已类型化的链路直接由 `#[object]` / `#[wasm_object]` 驱动，本模块只服务
//! 仍在迁移期的自由形状操作：请求读成 JSON，报告按 JSON 结构写回。
//! 这里没有字段路径表；宽整数只出现在已类型化的结构里。

use serde::Serialize;
use serde_json::Value as Json;
use wae::{Env, JsValue, Result};

/// 将一个 JS 请求值读作 JSON，供 serde 结构体反序列化。
pub fn request(value: JsValue) -> Result<Json> {
    wae::js_to_json(value)
}

/// 将一份 JSON 报告写为 JS 值。
pub fn respond<T: Serialize + ?Sized>(value: &T, env: Env) -> Result<JsValue> {
    let json = serde_json::to_value(value).map_err(|error| wae::Error::new(format!("internal: {error}")))?;
    wae::json_to_js(env, &json)
}
