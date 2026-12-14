//! 有限整数记法：规范十进制自然数。

use std::cmp::Ordering;

/// 本记法规则集的版本。
pub const VERSION: &str = "1";

use googology_types::{
    Diagnostic,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError},
};

/// 单个有限整数可接受的最大十进制位数。
pub const MAX_DIGITS: usize = 100_000;

/// 解析有限整数时的失败。
///
/// 每个变体都拥有自己稳定的传输码与结构化参数；
/// 过渡性的 [`GogError`] 包装只在边界处产生。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "nat")]
pub enum NatParseError {
    /// 输入为空。
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    /// 输入不是以非负十进制数字书写的。
    InvalidInteger {
        /// 被拒绝的输入。
        text: String,
    },
    /// 十进制输入超出了位数上限。
    TooLarge {
        /// 已书写的十进制位数。
        digits: usize,
        /// 可接受的最高位数。
        limit: usize,
    },
}

impl NatParseError {
    /// 由过渡性的 [`GogError`] 边界携带的旧版错误码。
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

/// 以规范十进制形式表示的非负有限整数。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NatTerm {
    digits: String,
}

impl NatTerm {
    /// 解析一个十进制有限整数。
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

    /// 规范十进制文本。
    pub fn as_str(&self) -> &str {
        &self.digits
    }

    /// 该整数是否为零。
    pub fn is_zero(&self) -> bool {
        self.digits == "0"
    }

    /// 在可容纳时转换为 `u64`。
    pub fn to_u64(&self) -> Option<u64> {
        self.digits.parse().ok()
    }

    /// 按数值大小比较，而不具体构造大整数。
    pub fn compare(&self, other: &Self) -> Ordering {
        self.digits.len().cmp(&other.digits.len()).then_with(|| self.digits.cmp(&other.digits))
    }

    /// 规范十进制文本。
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
