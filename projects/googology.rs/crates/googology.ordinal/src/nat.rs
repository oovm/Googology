//! Finite-integer notation: canonical decimal naturals.

use std::cmp::Ordering;

/// Version of this notation ruleset.
pub const VERSION: &str = "1";

use googology_types::{
    Diagnostic,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError},
};

/// Maximum decimal digits accepted for one finite integer.
pub const MAX_DIGITS: usize = 100_000;

/// Failure while parsing a finite integer.
///
/// Every variant owns its stable wire code and structured parameters; the
/// transitional [`GogError`] wrapper is produced at the boundary only.
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "nat")]
pub enum NatParseError {
    /// The input is empty.
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    /// The input is not written as non-negative decimal digits.
    InvalidInteger {
        /// The rejected input.
        text: String,
    },
    /// The decimal input exceeds the digit limit.
    TooLarge {
        /// Number of decimal digits written.
        digits: usize,
        /// Highest accepted digit count.
        limit: usize,
    },
}

impl NatParseError {
    /// Legacy code carried by the transitional [`GogError`] boundary.
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::InvalidInteger { .. } => ErrorCode::NatInvalidInteger,
            Self::TooLarge { .. } => ErrorCode::NatTooLarge,
        }
    }
}

impl From<NatParseError> for GogError {
    fn from(error: NatParseError) -> Self {
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

/// A non-negative finite integer in canonical decimal form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NatTerm {
    digits: String,
}

impl NatTerm {
    /// Parses a decimal finite integer.
    pub fn parse(text: &str) -> std::result::Result<Self, NatParseError> {
        let trimmed = text.trim();
        if trimmed.is_empty() {
            return Err(NatParseError::Empty);
        }
        if !trimmed.bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(NatParseError::InvalidInteger { text: trimmed.to_string() });
        }
        if trimmed.len() > MAX_DIGITS {
            return Err(NatParseError::TooLarge { digits: trimmed.len(), limit: MAX_DIGITS });
        }
        let digits = trimmed.trim_start_matches('0');
        Ok(Self { digits: if digits.is_empty() { "0".to_string() } else { digits.to_string() } })
    }

    /// Canonical decimal text.
    pub fn as_str(&self) -> &str {
        &self.digits
    }

    /// Whether the integer is zero.
    pub fn is_zero(&self) -> bool {
        self.digits == "0"
    }

    /// Converts to `u64` when it fits.
    pub fn to_u64(&self) -> Option<u64> {
        self.digits.parse().ok()
    }

    /// Compares by magnitude without materializing a big integer.
    pub fn compare(&self, other: &Self) -> Ordering {
        self.digits.len().cmp(&other.digits.len()).then_with(|| self.digits.cmp(&other.digits))
    }

    /// Canonical decimal text.
    pub fn display(&self) -> String {
        self.digits.clone()
    }
}

#[cfg(test)]
mod tests {
    use googology_types::diagnostic::Diagnostic;

    use super::*;

    #[test]
    fn leading_zeroes_are_stripped() {
        assert_eq!(NatTerm::parse("00042").unwrap().as_str(), "42");
        assert_eq!(NatTerm::parse("0000").unwrap().as_str(), "0");
    }

    #[test]
    fn comparison_uses_length_then_lexicographic_order() {
        let a = NatTerm::parse("999999999999999999999").unwrap();
        let b = NatTerm::parse("1000000000000000000000").unwrap();
        assert_eq!(a.compare(&b), Ordering::Less);
        assert_eq!(NatTerm::parse("42").unwrap().compare(&NatTerm::parse("42").unwrap()), Ordering::Equal);
        assert_eq!(NatTerm::parse("7").unwrap().compare(&NatTerm::parse("10").unwrap()), Ordering::Less);
    }

    #[test]
    fn negative_and_fractional_input_is_rejected() {
        for text in ["-1", "1.5"] {
            let error = NatTerm::parse(text).unwrap_err();
            assert_eq!(Diagnostic::code(&error), "nat/invalid-integer", "{text}");
            assert_eq!(Diagnostic::params(&error)["text"], text);
            assert_eq!(GogError::from(error).code, ErrorCode::NatInvalidInteger);
        }
    }

    #[test]
    fn empty_and_oversized_input_own_their_codes() {
        assert_eq!(Diagnostic::code(&NatTerm::parse("  ").unwrap_err()), "input/empty");
        let oversized = "1".repeat(MAX_DIGITS + 1);
        let error = NatTerm::parse(&oversized).unwrap_err();
        assert_eq!(Diagnostic::code(&error), "nat/too-large");
        assert_eq!(Diagnostic::params(&error)["digits"], MAX_DIGITS + 1);
        assert_eq!(Diagnostic::params(&error)["limit"], MAX_DIGITS);
    }
}
