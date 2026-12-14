//! Rule metadata and reasoning records.
//!
//! Every conclusion names the rules that produced it. A rule is versioned and
//! declares its domain and the relation it preserves. Parsing or expanding a
//! notation never implies that a cross-system rule exists.

use serde::Serialize;

use crate::error::GogError;

/// A rule as exposed to callers.
#[derive(Debug, Clone, Serialize)]
pub struct RuleReference {
    /// Stable rule id, including the version suffix.
    pub id: String,
    /// Version of the rule.
    pub version: String,
    /// Declared applicability domain.
    pub domain: String,
    /// Relation or value the rule preserves.
    pub preserves: String,
}

/// Kind of a derivation step.
///
/// The kind is a stable wire value; callers select localized prose from it
/// instead of parsing an English sentence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum StepKind {
    /// Parsed and normalized an input term.
    Parse,
    /// Normalized an already parsed term.
    Normalize,
    /// Compared two terms.
    Compare,
    /// Traversed a registered bridge.
    Bridge,
    /// Converted a term between systems.
    Convert,
    /// Applied a fundamental-sequence rule.
    Expand,
    /// Evaluated one step of a growth hierarchy.
    Evaluate,
    /// Applied a rewrite step such as a hydra or Goodstein step.
    Step,
    /// Attached an exact ordinal value.
    Value,
}

/// One step in a derivation.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct ReasoningStep {
    /// Rule id used by this step.
    pub rule: String,
    /// Kind of step.
    pub kind: StepKind,
    /// Structured parameters owned by the rule.
    pub params: serde_json::Value,
}

impl ReasoningStep {
    /// Creates a structured derivation step.
    pub fn new(rule: impl Into<String>, kind: StepKind, params: serde_json::Value) -> Self {
        Self { rule: rule.into(), kind, params }
    }
}

/// Why a judgement is undecided or not applicable.
#[derive(Debug, Clone, Serialize)]
pub struct Reason {
    /// Stable reason code, usually a failure code.
    pub code: String,
    /// Technical explanation.
    pub message: String,
    /// Structured diagnostic parameters, when the failure carries them.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub params: Option<serde_json::Value>,
}

impl Reason {
    /// Creates a reason from an error code and message.
    pub fn new(code: &str, message: impl Into<String>) -> Self {
        Self { code: code.to_string(), message: message.into(), params: None }
    }

    /// Creates a reason that carries the structured diagnostic of `error`.
    pub fn from_error(error: &GogError) -> Self {
        Self {
            code: error.code.as_str().to_string(),
            message: error.message.clone(),
            params: error.diagnostic.as_ref().map(|report| report.params.clone()),
        }
    }
}

/// Static rule metadata.
#[derive(Debug, Clone, Serialize)]
pub struct RuleMeta {
    /// Stable rule id.
    pub id: &'static str,
    /// Notation system or bridge that owns the rule.
    pub system: &'static str,
    /// Rule version.
    pub version: &'static str,
    /// Applicability domain.
    pub domain: &'static str,
    /// Preserved relation or value.
    pub preserves: &'static str,
    /// One-sentence description.
    pub description: &'static str,
}

impl RuleMeta {
    /// Converts metadata into a reference embedded in reports.
    pub fn reference(&self) -> RuleReference {
        RuleReference {
            id: self.id.to_string(),
            version: self.version.to_string(),
            domain: self.domain.to_string(),
            preserves: self.preserves.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn steps_serialize_a_kind_and_structured_params() {
        let step = ReasoningStep::new("bms/fundamental-sequence@1", StepKind::Expand, serde_json::json!({ "index": "2" }));
        assert_eq!(
            serde_json::to_value(&step).unwrap(),
            serde_json::json!({
                "rule": "bms/fundamental-sequence@1",
                "kind": "expand",
                "params": { "index": "2" },
            })
        );
    }
}
