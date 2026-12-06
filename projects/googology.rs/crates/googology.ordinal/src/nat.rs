//! Finite-integer notation: canonical decimal naturals.

use std::cmp::Ordering;

/// Version of this notation ruleset.
pub const VERSION: &str = "1";

use googology_types::error::{ErrorCode, GogError, Result};

/// Maximum decimal digits accepted for one finite integer.
pub const MAX_DIGITS: usize = 100_000;

/// A non-negative finite integer in canonical decimal form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NatTerm {
    digits: String,
}

impl NatTerm {
    /// Parses a decimal finite integer.
    pub fn parse(text: &str) -> Result<Self> {
        let trimmed = text.trim();
        if trimmed.is_empty() {
            return Err(GogError::new(ErrorCode::InputEmpty, "a finite integer is required"));
        }
        if !trimmed.bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(GogError::new(
                ErrorCode::NatInvalidInteger,
                format!("`{trimmed}` is not a non-negative decimal integer"),
            ));
        }
        if trimmed.len() > MAX_DIGITS {
            return Err(GogError::new(
                ErrorCode::NatTooLarge,
                format!("the integer has {} digits; the limit is {MAX_DIGITS}", trimmed.len()),
            ));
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
        assert_eq!(NatTerm::parse("-1").unwrap_err().code, ErrorCode::NatInvalidInteger);
        assert_eq!(NatTerm::parse("1.5").unwrap_err().code, ErrorCode::NatInvalidInteger);
    }
}
