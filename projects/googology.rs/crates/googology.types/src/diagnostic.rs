//! Structured failure protocol shared by every capability crate.
//!
//! A typed error owns its stable wire code and its structured parameters.
//! Bindings serialize [`DiagnosticReport`] as `{ "code": ..., "params": ... }`
//! and never parse a display string. Localized prose is selected by the
//! presentation layer from the same object.

use serde::Serialize;

/// A failure that knows its stable wire code and structured parameters.
pub trait Diagnostic {
    /// Stable `capability/variant` code.
    fn code(&self) -> &'static str;

    /// Structured facts attached to the failure.
    fn params(&self) -> serde_json::Value;
}

/// Wire representation of a diagnostic failure.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct DiagnosticReport {
    /// Stable code.
    pub code: &'static str,
    /// Structured parameters.
    pub params: serde_json::Value,
}

impl<T: Diagnostic + ?Sized> From<&T> for DiagnosticReport {
    fn from(error: &T) -> Self {
        Self { code: error.code(), params: error.params() }
    }
}
