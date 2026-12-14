//! Stable error surface of the Googology core.
//!
//! Codes are contract, not prose: the TypeScript layer compares them, localizes
//! around them and never parses the message. Every code is derived from a Rust
//! variant here.

use std::fmt;

use crate::diagnostic::{Diagnostic, DiagnosticReport};

/// Every stable failure code the core may report.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorCode {
    /// A required input token is missing.
    InputEmpty,
    /// A term or operand could not be parsed.
    InputParse,
    /// The input is valid syntax but outside the declared subdomain.
    InputOutOfDomain,
    /// A comparison or operation needs an explicit system.
    InputSystemRequired,
    /// The input exceeds a hard representation limit.
    InputTooLarge,
    /// The requested notation system is not registered.
    SystemUnknown,
    /// A finite integer is not written as non-negative decimal digits.
    NatInvalidInteger,
    /// A finite integer exceeds the representation limit.
    NatTooLarge,
    /// The Cantor normal form expression is malformed.
    CnfInvalidTerm,
    /// A coefficient addition or multiplication overflowed.
    CnfCoefficientOverflow,
    /// A Bashicu matrix column is malformed.
    BmsInvalidTerm,
    /// Columns in one matrix have different heights.
    BmsHeightMismatch,
    /// The matrix is outside the declared BM4 height-1 subdomain.
    BmsOutOfDomain,
    /// A matrix entry does not fit the engine representation.
    BmsValueOutOfRange,
    /// Expansion would exceed the matrix representation limit.
    BmsTooLarge,
    /// A pair-sequence column is malformed.
    PssInvalidTerm,
    /// The pair sequence is outside the reduced two-row fragment.
    PssOutOfDomain,
    /// A pair-sequence entry does not fit the representation.
    PssValueOutOfRange,
    /// A pair-sequence entry or expansion exceeds the representation limit.
    PssTooLarge,
    /// The Veblen normal-form expression is malformed.
    VeblenInvalidTerm,
    /// A Veblen term exceeds the representation limit.
    VeblenTooLarge,
    /// The Buchholz normal-form expression is malformed.
    BocfInvalidTerm,
    /// The Buchholz term is outside the standard-form fragment.
    BocfNonStandard,
    /// The Buchholz expression uses a construct outside the declared fragment.
    BocfOutOfDomain,
    /// A Buchholz term exceeds the representation limit.
    BocfTooLarge,
    /// The Madore normal-form expression is malformed.
    MocfInvalidTerm,
    /// The Madore term is outside the standard-form fragment.
    MocfNonStandard,
    /// The Madore expression uses a construct outside the declared fragment.
    MocfOutOfDomain,
    /// A Madore term exceeds the representation limit.
    MocfTooLarge,
    /// The Kirby–Paris hydra expression is malformed.
    HydraInvalidTerm,
    /// A Kirby–Paris hydra exceeds the representation limit.
    HydraTooLarge,
    /// The hereditary base expression is malformed.
    GoodsteinInvalidTerm,
    /// A hereditary base representation exceeds the working range.
    GoodsteinTooLarge,
    /// A 0-Y word is malformed.
    ZeroYInvalidTerm,
    /// The 0-Y word is outside the declared leading-one domain.
    ZeroYOutOfDomain,
    /// A 0-Y entry does not fit the representation.
    ZeroYValueOutOfRange,
    /// A 0-Y word or its reconstructed tape exceeds the working limit.
    ZeroYTooLarge,
    /// The requested comparison kind does not apply to this system or pair.
    CompareKindNotSupported,
    /// The requested figure family has no rule for this system.
    DiagramUnsupported,
    /// A diagram option is outside its declared range.
    DiagramInvalidOption,
    /// No registered bridge connects the two systems.
    BridgeUnregistered,
    /// A bridge exists but this input is outside its declared domain.
    BridgeOutOfDomain,
    /// The rule is registered but has no fundamental sequence for this term.
    RuleNotApplicable,
    /// No rule can decide the requested judgement.
    RuleUnavailable,
    /// The observation budget ran out before a result was produced.
    BudgetExhausted,
    /// A fast-growing hierarchy value exceeds the u64 range.
    GrowthValueOverflow,
    /// A fast-growing hierarchy evaluation exceeded its recursion depth limit.
    GrowthTooDeep,
    /// The limit term has no fundamental-sequence observation at this index.
    GrowthNotApplicable,
    /// The native binding received an invalid request.
    NativeArgumentInvalid,
    /// The native addon is not installed.
    NativeUnavailable,
    /// An internal invariant failed.
    Internal,
}

impl ErrorCode {
    /// Stable string used by every binding.
    pub const fn as_str(self) -> &'static str {
        match self {
            ErrorCode::InputEmpty => "input/empty",
            ErrorCode::InputParse => "input/parse",
            ErrorCode::InputOutOfDomain => "input/out-of-domain",
            ErrorCode::InputSystemRequired => "input/system-required",
            ErrorCode::InputTooLarge => "input/too-large",
            ErrorCode::SystemUnknown => "system/unknown",
            ErrorCode::NatInvalidInteger => "nat/invalid-integer",
            ErrorCode::NatTooLarge => "nat/too-large",
            ErrorCode::CnfInvalidTerm => "cnf/invalid-term",
            ErrorCode::CnfCoefficientOverflow => "cnf/coefficient-overflow",
            ErrorCode::BmsInvalidTerm => "bms/invalid-term",
            ErrorCode::BmsHeightMismatch => "bms/height-mismatch",
            ErrorCode::BmsOutOfDomain => "bms/out-of-domain",
            ErrorCode::BmsValueOutOfRange => "bms/value-out-of-range",
            ErrorCode::BmsTooLarge => "bms/too-large",
            ErrorCode::PssInvalidTerm => "pss/invalid-term",
            ErrorCode::PssOutOfDomain => "pss/out-of-domain",
            ErrorCode::PssValueOutOfRange => "pss/value-out-of-range",
            ErrorCode::PssTooLarge => "pss/too-large",
            ErrorCode::VeblenInvalidTerm => "veblen/invalid-term",
            ErrorCode::VeblenTooLarge => "veblen/too-large",
            ErrorCode::BocfInvalidTerm => "bocf/invalid-term",
            ErrorCode::BocfNonStandard => "bocf/non-standard-term",
            ErrorCode::BocfOutOfDomain => "bocf/out-of-domain",
            ErrorCode::BocfTooLarge => "bocf/too-large",
            ErrorCode::MocfInvalidTerm => "mocf/invalid-term",
            ErrorCode::MocfNonStandard => "mocf/non-standard-term",
            ErrorCode::MocfOutOfDomain => "mocf/out-of-domain",
            ErrorCode::MocfTooLarge => "mocf/too-large",
            ErrorCode::HydraInvalidTerm => "hydra/invalid-term",
            ErrorCode::HydraTooLarge => "hydra/too-large",
            ErrorCode::GoodsteinInvalidTerm => "goodstein/invalid-term",
            ErrorCode::GoodsteinTooLarge => "goodstein/too-large",
            ErrorCode::ZeroYInvalidTerm => "0y/invalid-term",
            ErrorCode::ZeroYOutOfDomain => "0y/out-of-domain",
            ErrorCode::ZeroYValueOutOfRange => "0y/value-out-of-range",
            ErrorCode::ZeroYTooLarge => "0y/too-large",
            ErrorCode::CompareKindNotSupported => "compare/kind-not-supported",
            ErrorCode::DiagramUnsupported => "diagram/unsupported",
            ErrorCode::DiagramInvalidOption => "diagram/invalid-option",
            ErrorCode::BridgeUnregistered => "bridge/unregistered",
            ErrorCode::BridgeOutOfDomain => "bridge/out-of-domain",
            ErrorCode::RuleNotApplicable => "rule/not-applicable",
            ErrorCode::RuleUnavailable => "rule/unavailable",
            ErrorCode::BudgetExhausted => "budget/exhausted",
            ErrorCode::GrowthValueOverflow => "growth/value-overflow",
            ErrorCode::GrowthTooDeep => "growth/too-deep",
            ErrorCode::GrowthNotApplicable => "growth/no-fundamental-sequence",
            ErrorCode::NativeArgumentInvalid => "native/argument-invalid",
            ErrorCode::NativeUnavailable => "native/unavailable",
            ErrorCode::Internal => "internal",
        }
    }
}

/// A structured failure with a stable code.
#[derive(Debug, Clone, PartialEq)]
pub struct GogError {
    /// Stable code.
    pub code: ErrorCode,
    /// Human-readable technical detail. Display text is localized by the caller.
    pub message: String,
    /// Structured diagnostic attached by a typed capability error, if any.
    pub diagnostic: Option<DiagnosticReport>,
}

impl GogError {
    /// Creates a failure.
    pub fn new(code: ErrorCode, message: impl Into<String>) -> Self {
        Self { code, message: message.into(), diagnostic: None }
    }

    /// Attaches the structured diagnostic that the bindings must transport.
    pub fn with_diagnostic(mut self, diagnostic: DiagnosticReport) -> Self {
        self.diagnostic = Some(diagnostic);
        self
    }

    /// Convenience constructor for parse failures.
    pub fn parse(message: impl Into<String>) -> Self {
        Self::new(ErrorCode::InputParse, message)
    }

    /// Convenience constructor for out-of-domain input.
    pub fn out_of_domain(message: impl Into<String>) -> Self {
        Self::new(ErrorCode::InputOutOfDomain, message)
    }
}

impl fmt::Display for GogError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}: {}", self.code.as_str(), self.message)
    }
}

impl Diagnostic for GogError {
    fn code(&self) -> &'static str {
        self.code.as_str()
    }

    fn params(&self) -> serde_json::Value {
        self.diagnostic.as_ref().map_or_else(|| serde_json::json!({}), |report| report.params.clone())
    }
}

impl std::error::Error for GogError {}

/// Result alias used throughout the core.
pub type Result<T> = std::result::Result<T, GogError>;
