//! 每个能力 crate 共享的结构化失败协议。
//!
//! 类型化错误拥有其稳定的传输代码与结构化参数。
//! 绑定层将 [`DiagnosticReport`] 序列化为 `{ "code": ..., "params": ... }`
//! 并且从不解析展示字符串。本地化文案由
//! 表示层从同一对象中选择。

use serde::Serialize;

/// 一种知晓自身稳定传输代码与结构化参数的失败。
pub trait Diagnostic {
    /// 稳定的 `capability/variant` 代码。
    fn code(&self) -> &'static str;

    /// 附加到该失败的结构化事实。
    fn params(&self) -> serde_json::Value;
}

/// 诊断失败的传输表示。
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct DiagnosticReport {
    /// 稳定的代码。
    pub code: &'static str,
    /// 结构化参数。
    pub params: serde_json::Value,
}

impl<T: Diagnostic + ?Sized> From<&T> for DiagnosticReport {
    fn from(error: &T) -> Self {
        Self { code: error.code(), params: error.params() }
    }
}
