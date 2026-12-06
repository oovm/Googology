//! Goodstein hereditary base notation.
//!
//! The source definition is Goodstein's 1944 hereditary base representation:
//! a natural number is written in base `b` with every exponent also written in
//! base `b`, recursively. The text `g[b](E)` pairs a base `b >= 2` with a
//! Cantor normal form `E` whose coefficients are all below `b`; reading `ω` as
//! `b` evaluates `E` to the represented natural number, and the ordinal rank is
//! `E` itself (replace `b` by `ω`).
//!
//! Distinct base annotations can share an ordinal rank, so comparison is by
//! exact ordinal value, not by the natural number alone. The Goodstein step
//! bumps the base to `b + 1`, evaluates `E` at `b + 1`, subtracts one, and
//! rewrites the result in hereditary base `b + 1`. The ordinal rank of the next
//! term is strictly below the rank of the current term.
//!
//! Source: <https://en.wikipedia.org/wiki/Goodstein%27s_theorem>.

use std::cmp::Ordering;

/// Version of this notation ruleset.
pub const VERSION: &str = "1";

use googology_ordinal::cnf::{self, Cnf};
use googology_types::{
    Diagnostic,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
};

/// Smallest legal base.
pub const MIN_BASE: u64 = 2;

/// Largest base this build materializes.
pub const MAX_BASE: u64 = 1_000_000;

/// A hereditary base representation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Goodstein {
    /// Base of the hereditary representation.
    pub base: u64,
    /// Ordinal rank, whose coefficients are all below `base`.
    pub value: Cnf,
}

/// Result of one Goodstein step.
#[derive(Debug, Clone)]
pub enum StepOutcome {
    /// The step produced the next hereditary representation.
    Stepped(Goodstein),
    /// The term already denotes zero, so the sequence has ended.
    Finished,
}

/// Failure while parsing a hereditary base expression.
///
/// Every variant owns its stable wire code and structured parameters; the
/// transitional [`GogError`] wrapper is produced at the boundary only.
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "goodstein")]
pub enum GoodsteinParseError {
    /// The input is empty.
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    /// A token does not fit the grammar.
    InvalidTerm {
        /// One-based character position, or the input length at end of input.
        position: usize,
        /// What the parser expected at that position.
        expected: String,
        /// The character actually found, when one was read.
        found: Option<String>,
    },
    /// The base is not a decimal integer that fits `u64`.
    #[diagnostic(code = "invalid-term")]
    BaseInvalid {
        /// The rejected base text.
        text: String,
    },
    /// The base is outside the materialized range.
    #[diagnostic(code = "invalid-term")]
    BaseOutOfRange {
        /// Base written in the term.
        base: u64,
        /// Smallest accepted base.
        min: u64,
        /// Largest accepted base.
        max: u64,
    },
    /// A hereditary coefficient is not below the base.
    #[diagnostic(code = "invalid-term")]
    DigitNotBelowBase {
        /// Base written in the term.
        base: u64,
        /// First coefficient that violates the invariant.
        coefficient: u64,
    },
    /// The inner Cantor normal form failed to parse.
    #[diagnostic(transparent)]
    Cnf(GogError),
}

impl GoodsteinParseError {
    /// Legacy code carried by the transitional [`GogError`] boundary.
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::Cnf(inner) => inner.code,
            Self::InvalidTerm { .. }
            | Self::BaseInvalid { .. }
            | Self::BaseOutOfRange { .. }
            | Self::DigitNotBelowBase { .. } => ErrorCode::GoodsteinInvalidTerm,
        }
    }
}

impl From<GoodsteinParseError> for GogError {
    fn from(error: GoodsteinParseError) -> Self {
        if let GoodsteinParseError::Cnf(inner) = error {
            return inner;
        }
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

impl Goodstein {
    /// Builds a term after checking the hereditary digit invariant.
    pub fn new(base: u64, value: Cnf) -> Result<Self> {
        if !(MIN_BASE..=MAX_BASE).contains(&base) {
            return Err(GogError::new(
                ErrorCode::GoodsteinInvalidTerm,
                format!("the base must be between {MIN_BASE} and {MAX_BASE}"),
            ));
        }
        if !digits_below(&value, base) {
            return Err(GogError::new(
                ErrorCode::GoodsteinInvalidTerm,
                format!("every coefficient of a hereditary base-{base} term must be below {base}"),
            ));
        }
        Ok(Self { base, value })
    }

    /// The ordinal rank of this term.
    pub fn to_cnf(&self) -> Cnf {
        self.value.clone()
    }

    /// Compares two terms by ordinal rank.
    pub fn compare(&self, other: &Self) -> Ordering {
        self.value.compare(&other.value)
    }

    /// Canonical text.
    pub fn display(&self) -> String {
        format!("g[{}]({})", self.base, self.value.display())
    }

    /// Evaluates the hereditary representation at its own base.
    pub fn evaluate(&self) -> Result<u128> {
        eval(&self.value, self.base)
    }

    /// Performs one Goodstein step.
    pub fn step(&self) -> Result<StepOutcome> {
        if self.value.is_zero() {
            return Ok(StepOutcome::Finished);
        }
        let next_base =
            self.base.checked_add(1).ok_or_else(|| GogError::new(ErrorCode::GoodsteinTooLarge, "the next base overflowed"))?;
        if next_base > MAX_BASE {
            return Err(GogError::new(
                ErrorCode::GoodsteinTooLarge,
                format!("the next base exceeds the {MAX_BASE} representation limit"),
            ));
        }
        let bumped = eval(&self.value, next_base)?;
        let previous = bumped.checked_sub(1).ok_or_else(|| {
            GogError::new(ErrorCode::GoodsteinTooLarge, "the bumped hereditary representation evaluated to zero")
        })?;
        let value = to_hereditary(previous, next_base)?;
        Ok(StepOutcome::Stepped(Self { base: next_base, value }))
    }
}

/// The least base that accepts every coefficient of `value`.
///
/// Returns `None` when the required base exceeds [`MAX_BASE`].
pub fn least_base(value: &Cnf) -> Option<u64> {
    let maximum = max_coefficient(value)?;
    let base = maximum.saturating_add(1).max(MIN_BASE);
    (base <= MAX_BASE).then_some(base)
}

fn max_coefficient(value: &Cnf) -> Option<u64> {
    let mut maximum = 0u64;
    for term in &value.terms {
        maximum = maximum.max(term.coeff).max(max_coefficient(&term.exp)?);
    }
    Some(maximum)
}

fn digits_below(value: &Cnf, base: u64) -> bool {
    first_digit_not_below(value, base).is_none()
}

fn first_digit_not_below(value: &Cnf, base: u64) -> Option<u64> {
    value.terms.iter().find_map(
        |term| {
            if term.coeff >= base { Some(term.coeff) } else { first_digit_not_below(&term.exp, base) }
        },
    )
}

fn eval(value: &Cnf, base: u64) -> Result<u128> {
    let mut total = 0u128;
    for term in &value.terms {
        let exponent = eval(&term.exp, base)?;
        let exponent = u32::try_from(exponent)
            .map_err(|_| GogError::new(ErrorCode::GoodsteinTooLarge, "a hereditary exponent is too large to evaluate"))?;
        let power = u128::from(base)
            .checked_pow(exponent)
            .ok_or_else(|| GogError::new(ErrorCode::GoodsteinTooLarge, "a hereditary power overflowed the working range"))?;
        let part = power
            .checked_mul(u128::from(term.coeff))
            .ok_or_else(|| GogError::new(ErrorCode::GoodsteinTooLarge, "a hereditary product overflowed the working range"))?;
        total = total
            .checked_add(part)
            .ok_or_else(|| GogError::new(ErrorCode::GoodsteinTooLarge, "a hereditary sum overflowed the working range"))?;
    }
    Ok(total)
}

/// Writes `value` in hereditary base `base`.
fn to_hereditary(value: u128, base: u64) -> Result<Cnf> {
    if value == 0 {
        return Ok(Cnf::zero());
    }
    let radix = u128::from(base);
    let mut digits = Vec::new();
    let mut rest = value;
    let mut exponent = 0u32;
    while rest > 0 {
        let digit = (rest % radix) as u64;
        rest /= radix;
        if digit > 0 {
            let exponent_ordinal = to_hereditary(u128::from(exponent), base)?;
            digits.push(cnf::Term { exp: Box::new(exponent_ordinal), coeff: digit });
        }
        exponent = exponent
            .checked_add(1)
            .ok_or_else(|| GogError::new(ErrorCode::GoodsteinTooLarge, "a hereditary exponent overflowed"))?;
    }
    digits.reverse();
    Ok(Cnf { terms: digits })
}

/// Parses `g[base](expression)`.
pub fn parse(text: &str) -> std::result::Result<Goodstein, GoodsteinParseError> {
    if text.trim().is_empty() {
        return Err(GoodsteinParseError::Empty);
    }
    let chars: Vec<char> = text.chars().collect();
    let mut position = 0usize;
    skip_space(&chars, &mut position);
    let start = position;
    while chars.get(position).is_some_and(|next| next.is_ascii_alphabetic()) {
        position += 1;
    }
    let word: String = chars[start..position].iter().collect();
    match word.to_ascii_lowercase().as_str() {
        "g" | "goodstein" | "hereditary" => {}
        _ => {
            return Err(goodstein_invalid(&chars, start, "`g[` or `goodstein[`", chars.get(start).copied()));
        }
    }
    skip_space(&chars, &mut position);
    if chars.get(position) != Some(&'[') {
        return Err(goodstein_invalid(&chars, position, "`[`", chars.get(position).copied()));
    }
    position += 1;
    skip_space(&chars, &mut position);
    let base_start = position;
    while chars.get(position).is_some_and(|next| next.is_ascii_digit()) {
        position += 1;
    }
    let base_text: String = chars[base_start..position].iter().collect();
    let base: u64 = base_text.parse().map_err(|_| GoodsteinParseError::BaseInvalid { text: base_text })?;
    skip_space(&chars, &mut position);
    if chars.get(position) != Some(&']') {
        return Err(goodstein_invalid(&chars, position, "`]`", chars.get(position).copied()));
    }
    position += 1;
    skip_space(&chars, &mut position);
    if chars.get(position) != Some(&'(') {
        return Err(goodstein_invalid(&chars, position, "`(`", chars.get(position).copied()));
    }
    position += 1;
    let expression_start = position;
    let mut depth = 1usize;
    while position < chars.len() {
        match chars[position] {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            _ => {}
        }
        position += 1;
    }
    if position >= chars.len() {
        return Err(goodstein_invalid(&chars, chars.len(), "`)`", None));
    }
    let expression: String = chars[expression_start..position].iter().collect();
    position += 1;
    skip_space(&chars, &mut position);
    if position < chars.len() {
        return Err(goodstein_invalid(&chars, position, "end of input", chars.get(position).copied()));
    }
    let value = cnf::parse(&expression).map_err(|error| GoodsteinParseError::Cnf(error.into()))?;
    if !(MIN_BASE..=MAX_BASE).contains(&base) {
        return Err(GoodsteinParseError::BaseOutOfRange { base, min: MIN_BASE, max: MAX_BASE });
    }
    if let Some(coefficient) = first_digit_not_below(&value, base) {
        return Err(GoodsteinParseError::DigitNotBelowBase { base, coefficient });
    }
    Ok(Goodstein { base, value })
}

fn goodstein_invalid(chars: &[char], position: usize, expected: impl Into<String>, found: Option<char>) -> GoodsteinParseError {
    GoodsteinParseError::InvalidTerm {
        position: if position >= chars.len() { chars.len() } else { position + 1 },
        expected: expected.into(),
        found: found.map(String::from),
    }
}

fn skip_space(chars: &[char], position: &mut usize) {
    while chars.get(*position).is_some_and(|next| next.is_whitespace()) {
        *position += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn term(text: &str) -> Goodstein {
        parse(text).unwrap()
    }

    #[test]
    fn parses_and_displays_hereditary_terms() {
        assert_eq!(term("g[2](ω^ω + ω + 1)").display(), "g[2](ω^ω + ω + 1)");
        assert_eq!(term("goodstein[4](3)").display(), "g[4](3)");
        assert_eq!(term(" hereditary [ 3 ] ( ω ) ").display(), "g[3](ω)");
        assert_eq!(term("g[2](0)").display(), "g[2](0)");
    }

    #[test]
    fn rejects_non_hereditary_digits_and_malformed_text() {
        for text in ["g[2](2)", "g[3](ω·3)", "g[1](ω)", "g[0](1)", "g[2]()", "g[2](ω", "2"] {
            assert!(parse(text).is_err(), "{text} must be rejected");
        }
    }

    #[test]
    fn parse_failures_own_their_codes_and_parameters() {
        use googology_types::diagnostic::Diagnostic;

        let empty = parse("  ").unwrap_err();
        assert_eq!(Diagnostic::code(&empty), "input/empty");

        let unterminated = parse("g[2](ω").unwrap_err();
        assert_eq!(Diagnostic::code(&unterminated), "goodstein/invalid-term");
        assert_eq!(Diagnostic::params(&unterminated)["expected"], "`)`");
        assert_eq!(Diagnostic::params(&unterminated)["position"], 6);
        assert_eq!(Diagnostic::params(&unterminated)["found"], serde_json::Value::Null);

        let missing_base = parse("g[](ω)").unwrap_err();
        assert_eq!(Diagnostic::code(&missing_base), "goodstein/invalid-term");
        assert_eq!(Diagnostic::params(&missing_base)["text"], "");

        let range = parse("g[1](ω)").unwrap_err();
        assert_eq!(Diagnostic::params(&range)["base"], 1);
        assert_eq!(Diagnostic::params(&range)["min"], MIN_BASE);
        assert_eq!(Diagnostic::params(&range)["max"], MAX_BASE);

        let digit = parse("g[3](ω·3)").unwrap_err();
        assert_eq!(Diagnostic::params(&digit)["base"], 3);
        assert_eq!(Diagnostic::params(&digit)["coefficient"], 3);

        let inner = parse("g[2](ω +)").unwrap_err();
        assert_eq!(Diagnostic::code(&inner), "cnf/invalid-term");
        assert_eq!(Diagnostic::params(&inner)["expected"], "a term");

        assert_eq!(GogError::from(empty).code, ErrorCode::InputEmpty);
        assert_eq!(GogError::from(inner).code, ErrorCode::CnfInvalidTerm);
    }

    #[test]
    fn evaluates_the_represented_number() {
        assert_eq!(term("g[2](ω^ω + ω + 1)").evaluate().unwrap(), 7);
        assert_eq!(term("g[3](ω)").evaluate().unwrap(), 3);
        assert_eq!(term("g[3](ω·2)").evaluate().unwrap(), 6);
        assert_eq!(term("g[4](3)").evaluate().unwrap(), 3);
    }

    #[test]
    fn hereditary_writing_round_trips() {
        for base in 2..=6 {
            for value in 0..200u128 {
                let ordinal = to_hereditary(value, base).unwrap();
                assert!(digits_below(&ordinal, base), "digits failed for {value} in base {base}");
                assert_eq!(eval(&ordinal, base).unwrap(), value, "round trip failed for {value} in base {base}");
                assert_eq!(Goodstein::new(base, ordinal).unwrap().evaluate().unwrap(), value);
            }
        }
    }

    #[test]
    fn one_step_matches_the_bumped_hereditary_definition() {
        let before = term("g[2](ω + 1)");
        let StepOutcome::Stepped(after) = before.step().unwrap() else {
            panic!("a nonzero term must step");
        };
        assert_eq!(after.display(), "g[3](ω)");
        assert_eq!(after.compare(&before), Ordering::Less);

        let StepOutcome::Stepped(after) = after.step().unwrap() else {
            panic!("a nonzero term must step");
        };
        assert_eq!(after.display(), "g[4](3)");
        assert_eq!(after.compare(&term("g[3](ω)")), Ordering::Less);
    }

    #[test]
    fn ranks_strictly_decrease_until_zero() {
        let mut current = term("g[2](ω + 1)");
        let mut previous = current.value.clone();
        for _ in 0..10 {
            match current.step().unwrap() {
                StepOutcome::Stepped(next) => {
                    assert_eq!(next.value.compare(&previous), Ordering::Less, "rank did not decrease at {}", next.display());
                    previous = next.value.clone();
                    current = next;
                }
                StepOutcome::Finished => return,
            }
        }
        panic!("the small sequence did not reach zero");
    }

    #[test]
    fn least_base_accepts_every_coefficient() {
        let cnf = cnf::parse("ω^ω + ω^2·3 + 4").unwrap();
        let base = least_base(&cnf).unwrap();
        assert_eq!(base, 5);
        let term = Goodstein::new(base, cnf.clone()).unwrap();
        assert_eq!(term.to_cnf(), cnf);
    }
}
