//! Binary Veblen normal form below the small Veblen ordinal.
//!
//! A term is a descending sum of principal terms `φ_index(arg)`. The
//! normalization collapses `φ_α(β)` to `β` when `β` is a principal fixed point
//! of `φ_α`; without that step `φ_0(φ_1(0))` and `φ_1(0)` would denote the same
//! ordinal with different texts.

use std::cmp::Ordering;

/// Version of this notation ruleset.
pub const VERSION: &str = "1";

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{ReasoningStep, StepKind},
};

/// Result of one fundamental-sequence observation.
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// The rule produced a strictly smaller term.
    Expanded(Veblen),
    /// The rule does not apply at this term.
    NotApplicable(Reason),
}

/// Failure while parsing a Veblen normal-form expression.
///
/// Every variant owns its stable wire code and structured parameters; the
/// transitional [`GogError`] wrapper is produced at the boundary only.
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "veblen")]
pub enum VeblenParseError {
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
    /// A decimal term does not fit `u64`.
    #[diagnostic(code = "too-large")]
    NumberTooLarge {
        /// The rejected decimal text.
        text: String,
    },
    /// A capability constructor rejected the term during parsing.
    #[diagnostic(transparent)]
    Other(GogError),
}

impl VeblenParseError {
    /// Legacy code carried by the transitional [`GogError`] boundary.
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::InvalidTerm { .. } => ErrorCode::VeblenInvalidTerm,
            Self::NumberTooLarge { .. } => ErrorCode::VeblenTooLarge,
            Self::Other(inner) => inner.code,
        }
    }
}

impl From<VeblenParseError> for GogError {
    fn from(error: VeblenParseError) -> Self {
        if let VeblenParseError::Other(inner) = error {
            return inner;
        }
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

impl From<GogError> for VeblenParseError {
    fn from(error: GogError) -> Self {
        Self::Other(error)
    }
}

use googology_types::reasoning::Reason;

/// One principal term `φ_index(arg)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Principal {
    /// Veblen index.
    pub index: Box<Veblen>,
    /// Veblen argument.
    pub arg: Box<Veblen>,
}

/// A descending sum of principal Veblen terms.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Veblen {
    /// Principal terms in non-increasing order.
    pub terms: Vec<Principal>,
}

impl Veblen {
    /// Zero.
    pub fn zero() -> Self {
        Self::default()
    }

    /// One, represented as `φ_0(0)`.
    pub fn one() -> Self {
        phi(Self::zero(), Self::zero())
    }

    /// Finite ordinal `value`.
    pub fn finite(value: u64) -> Result<Self> {
        let count = usize::try_from(value)
            .ok()
            .filter(|count| *count <= 100_000)
            .ok_or_else(|| GogError::new(ErrorCode::VeblenTooLarge, "the finite term is too large to materialize"))?;
        Ok(Self::normalized(vec![one_principal(); count]))
    }

    /// Sorts principal terms into non-increasing order.
    pub fn normalized(mut terms: Vec<Principal>) -> Self {
        terms.sort_by(|left, right| compare_principal(right, left));
        Self { terms }
    }

    /// Whether this is zero.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Whether this is exactly one.
    pub fn is_one(&self) -> bool {
        self.finite_value() == Some(1)
    }

    /// Returns the finite value when every principal term is one.
    pub fn finite_value(&self) -> Option<u64> {
        if self.terms.iter().all(Principal::is_one) { u64::try_from(self.terms.len()).ok() } else { None }
    }

    /// Whether this is a limit ordinal.
    pub fn is_limit(&self) -> bool {
        self.terms.last().is_some_and(|term| !term.is_one())
    }

    /// Predecessor of a successor ordinal.
    pub fn predecessor(&self) -> Option<Self> {
        let last = self.terms.last()?;
        if !last.is_one() {
            return None;
        }
        let mut terms = self.terms.clone();
        terms.pop();
        Some(Self::normalized(terms))
    }

    /// The only principal term, if this is not a sum.
    pub fn single_principal(&self) -> Option<&Principal> {
        (self.terms.len() == 1).then(|| &self.terms[0])
    }

    /// Compares two canonical terms in ordinal order.
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.terms.iter().zip(other.terms.iter()) {
            match compare_principal(left, right) {
                Ordering::Equal => {}
                order => return order,
            }
        }
        self.terms.len().cmp(&other.terms.len())
    }

    /// Canonical text.
    pub fn display(&self) -> String {
        if let Some(value) = self.finite_value() {
            return value.to_string();
        }
        let mut parts = Vec::new();
        let mut position = 0;
        while position < self.terms.len() {
            if self.terms[position].is_one() {
                let start = position;
                while position < self.terms.len() && self.terms[position].is_one() {
                    position += 1;
                }
                parts.push((position - start).to_string());
            } else {
                parts.push(self.terms[position].display());
                position += 1;
            }
        }
        parts.join(" + ")
    }
}

impl Principal {
    /// Whether this principal term is one.
    pub fn is_one(&self) -> bool {
        self.index.is_zero() && self.arg.is_zero()
    }

    /// Canonical text.
    pub fn display(&self) -> String {
        if self.is_one() {
            return "1".to_string();
        }
        format!("φ_{}({})", self.index.display(), self.arg.display())
    }
}

fn one_principal() -> Principal {
    Principal { index: Box::new(Veblen::zero()), arg: Box::new(Veblen::zero()) }
}

/// Builds `φ_index(arg)`, collapsing fixed points.
pub fn phi(index: Veblen, arg: Veblen) -> Veblen {
    if let Some(principal) = arg.single_principal() {
        if principal.index.compare(&index) == Ordering::Greater {
            return arg;
        }
    }
    Veblen { terms: vec![Principal { index: Box::new(index), arg: Box::new(arg) }] }
}

fn compare_principal(left: &Principal, right: &Principal) -> Ordering {
    match left.index.compare(&right.index) {
        Ordering::Equal => left.arg.compare(&right.arg),
        Ordering::Less => match compare_term_to_principal(&left.arg, right) {
            Ordering::Less => Ordering::Less,
            _ => Ordering::Greater,
        },
        Ordering::Greater => match compare_principal_to_term(left, &right.arg) {
            Ordering::Less => Ordering::Less,
            _ => Ordering::Greater,
        },
    }
}

fn compare_term_to_principal(term: &Veblen, principal: &Principal) -> Ordering {
    let Some(first) = term.terms.first() else {
        return Ordering::Less;
    };
    match compare_principal(first, principal) {
        Ordering::Equal if term.terms.len() == 1 => Ordering::Equal,
        Ordering::Equal => Ordering::Greater,
        order => order,
    }
}

fn compare_principal_to_term(principal: &Principal, term: &Veblen) -> Ordering {
    let Some(first) = term.terms.first() else {
        return Ordering::Greater;
    };
    match compare_principal(principal, first) {
        Ordering::Equal if term.terms.len() == 1 => Ordering::Equal,
        Ordering::Equal => Ordering::Less,
        order => order,
    }
}

/// Parses a Veblen normal-form expression.
pub fn parse(input: &str) -> std::result::Result<Veblen, VeblenParseError> {
    if input.trim().is_empty() {
        return Err(VeblenParseError::Empty);
    }
    let mut parser = Parser::new(input);
    let term = parser.parse_sum()?;
    parser.skip_space();
    if parser.peek().is_some() {
        return Err(parser.fail("`+` or the end of the term"));
    }
    Ok(term)
}

struct Parser<'a> {
    chars: Vec<char>,
    pos: usize,
    _input: &'a str,
}

impl<'a> Parser<'a> {
    fn new(input: &'a str) -> Self {
        Self { chars: input.chars().collect(), pos: 0, _input: input }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn skip_space(&mut self) {
        while self.peek().is_some_and(char::is_whitespace) {
            self.pos += 1;
        }
    }

    fn eat(&mut self, expected: char) -> bool {
        self.skip_space();
        if self.peek() == Some(expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn fail(&self, expected: impl Into<String>) -> VeblenParseError {
        VeblenParseError::InvalidTerm {
            position: if self.pos >= self.chars.len() { self.chars.len() } else { self.pos + 1 },
            expected: expected.into(),
            found: self.peek().map(String::from),
        }
    }

    fn expect(&mut self, expected: char) -> std::result::Result<(), VeblenParseError> {
        if self.eat(expected) { Ok(()) } else { Err(self.fail(format!("`{expected}`"))) }
    }

    fn word(&mut self) -> String {
        self.skip_space();
        let start = self.pos;
        while self.peek().is_some_and(|value| value.is_ascii_alphabetic()) {
            self.pos += 1;
        }
        self.chars[start..self.pos].iter().collect()
    }

    fn number(&mut self) -> std::result::Result<Veblen, VeblenParseError> {
        self.skip_space();
        let start = self.pos;
        while self.peek().is_some_and(|value| value.is_ascii_digit()) {
            self.pos += 1;
        }
        let text: String = self.chars[start..self.pos].iter().collect();
        let value = text.parse::<u64>().map_err(|_| VeblenParseError::NumberTooLarge { text })?;
        Ok(Veblen::finite(value)?)
    }

    fn parse_sum(&mut self) -> std::result::Result<Veblen, VeblenParseError> {
        let mut terms = self.parse_atom()?.terms;
        while self.eat('+') {
            terms.extend(self.parse_atom()?.terms);
        }
        Ok(Veblen::normalized(terms))
    }

    fn parse_atom(&mut self) -> std::result::Result<Veblen, VeblenParseError> {
        self.skip_space();
        match self.peek() {
            Some('(') => {
                self.pos += 1;
                let value = self.parse_sum()?;
                self.expect(')')?;
                Ok(value)
            }
            Some(value) if value.is_ascii_digit() => self.number(),
            Some('φ') => {
                self.pos += 1;
                self.parse_phi_tail()
            }
            Some('ω') | Some('w') | Some('W') => {
                self.pos += 1;
                Ok(phi(Veblen::zero(), Veblen::one()))
            }
            Some('ε') => {
                self.pos += 1;
                Ok(phi(Veblen::one(), Veblen::zero()))
            }
            Some(value) if value.is_ascii_alphabetic() => {
                let word = self.word().to_ascii_lowercase();
                match word.as_str() {
                    "phi" => self.parse_phi_tail(),
                    "omega" => Ok(phi(Veblen::zero(), Veblen::one())),
                    "epsilon" => Ok(phi(Veblen::one(), Veblen::zero())),
                    _ => Err(self.fail(format!("`phi`, `omega` or `epsilon`; found `{word}`"))),
                }
            }
            Some(value) => Err(self.fail(format!("a term instead of `{value}`"))),
            None => Err(self.fail("a term")),
        }
    }

    fn parse_phi_tail(&mut self) -> std::result::Result<Veblen, VeblenParseError> {
        if self.eat('_') {
            let index = self.parse_atom()?;
            self.expect('(')?;
            let arg = self.parse_sum()?;
            self.expect(')')?;
            return Ok(phi(index, arg));
        }
        self.expect('(')?;
        let index = self.parse_sum()?;
        self.expect(',')?;
        let arg = self.parse_sum()?;
        self.expect(')')?;
        Ok(phi(index, arg))
    }
}

/// Expands a limit Veblen term at observation index `index`.
pub fn expand(term: &Veblen, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let Some(last) = term.terms.last() else {
        return Ok(FsOutcome::NotApplicable(Reason::new(
            "rule/not-applicable",
            "zero has no fundamental sequence at observation index",
        )));
    };
    if last.is_one() {
        return Ok(FsOutcome::NotApplicable(Reason::new(
            "rule/not-applicable",
            "a successor ordinal has no fundamental sequence at observation index",
        )));
    }

    let prefix = term.terms[..term.terms.len() - 1].to_vec();
    let expanded = expand_principal(last, index, budget, trace)?;
    let mut terms = prefix;
    terms.extend(expanded.terms);
    let result = Veblen::normalized(terms);
    trace.push(ReasoningStep::new(
        "veblen/fundamental-sequence@1",
        StepKind::Expand,
        serde_json::json!({
            "from": term.display(),
            "index": index.to_string(),
            "to": result.display(),
        }),
    ));
    Ok(FsOutcome::Expanded(result))
}

fn expand_principal(principal: &Principal, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<Veblen> {
    let index_ordinal = principal.index.as_ref();
    let arg = principal.arg.as_ref();

    if arg.is_limit() {
        trace.push(ReasoningStep::new(
            "veblen/fundamental-sequence@1",
            StepKind::Expand,
            serde_json::json!({
                "rule": "limit-argument",
                "argument": arg.display(),
                "index": index.to_string(),
            }),
        ));
        return match expand(arg, index, budget, trace)? {
            FsOutcome::Expanded(value) => Ok(phi(index_ordinal.clone(), value)),
            FsOutcome::NotApplicable(reason) => Err(GogError::new(ErrorCode::RuleNotApplicable, reason.message)),
        };
    }

    if let Some(beta) = arg.predecessor() {
        if index_ordinal.is_zero() {
            let count = index.checked_add(1).ok_or_else(|| GogError::new(ErrorCode::VeblenTooLarge, "index is too large"))?;
            budget.spend(count)?;
            let base = phi(Veblen::zero(), beta);
            return Ok(repeat(base, count));
        }
        if let Some(alpha) = index_ordinal.predecessor() {
            let base = phi(index_ordinal.clone(), beta).successor();
            return iterate(alpha, base, index, budget, trace);
        }
        return match expand(index_ordinal, index, budget, trace)? {
            FsOutcome::Expanded(value) => Ok(phi(value, arg.clone())),
            FsOutcome::NotApplicable(reason) => Err(GogError::new(ErrorCode::RuleNotApplicable, reason.message)),
        };
    }

    if let Some(alpha) = index_ordinal.predecessor() {
        let base = phi(alpha.clone(), Veblen::zero());
        return iterate(alpha, base, index, budget, trace);
    }

    match expand(index_ordinal, index, budget, trace)? {
        FsOutcome::Expanded(value) => Ok(phi(value, Veblen::zero())),
        FsOutcome::NotApplicable(reason) => Err(GogError::new(ErrorCode::RuleNotApplicable, reason.message)),
    }
}

fn iterate(alpha: Veblen, base: Veblen, index: u64, budget: &mut Budget, _trace: &mut Vec<ReasoningStep>) -> Result<Veblen> {
    budget.spend(index)?;
    let count = usize::try_from(index).unwrap_or(usize::MAX);
    let mut current = base;
    for _ in 0..count {
        current = phi(alpha.clone(), current);
    }
    Ok(current)
}

fn repeat(principal: Veblen, count: u64) -> Veblen {
    let count = usize::try_from(count).unwrap_or(0);
    let mut terms = Vec::with_capacity(principal.terms.len().saturating_mul(count));
    for _ in 0..count {
        terms.extend(principal.terms.iter().cloned());
    }
    Veblen::normalized(terms)
}

impl Veblen {
    /// Appends one to this term.
    pub fn successor(&self) -> Self {
        let mut terms = self.terms.clone();
        terms.push(one_principal());
        Self::normalized(terms)
    }
}

#[cfg(test)]
mod tests {
    use googology_types::diagnostic::Diagnostic;

    use super::*;

    #[test]
    fn parse_failures_own_their_codes_and_parameters() {
        let empty = parse("  ").unwrap_err();
        assert_eq!(Diagnostic::code(&empty), "input/empty");

        let unterminated = parse("φ(0,φ(1,0)").unwrap_err();
        assert_eq!(Diagnostic::code(&unterminated), "veblen/invalid-term");
        assert_eq!(Diagnostic::params(&unterminated)["expected"], "`)`");
        assert_eq!(Diagnostic::params(&unterminated)["position"], 10);
        assert_eq!(Diagnostic::params(&unterminated)["found"], serde_json::Value::Null);

        let trailing = parse("φ(0,0) x").unwrap_err();
        assert_eq!(Diagnostic::params(&trailing)["expected"], "`+` or the end of the term");
        assert_eq!(Diagnostic::params(&trailing)["position"], 8);
        assert_eq!(Diagnostic::params(&trailing)["found"], "x");

        let oversized = parse("111111111111111111111").unwrap_err();
        assert_eq!(Diagnostic::code(&oversized), "veblen/too-large");
        assert_eq!(Diagnostic::params(&oversized)["text"], "111111111111111111111");

        assert_eq!(GogError::from(empty).code, ErrorCode::InputEmpty);
        assert_eq!(GogError::from(unterminated).code, ErrorCode::VeblenInvalidTerm);
    }

    fn term(text: &str) -> Veblen {
        parse(text).unwrap()
    }

    #[test]
    fn parses_and_normalizes_sums() {
        assert_eq!(term("φ(0,1) + 1").display(), "φ_0(1) + 1");
        assert_eq!(term("1 + φ(0,1)").display(), "φ_0(1) + 1");
        assert_eq!(term("1 + 1").display(), "2");
    }

    #[test]
    fn collapses_fixed_points() {
        assert_eq!(term("φ(0,φ(1,0))").display(), "φ_1(0)");
        assert_eq!(term("φ(0,φ(1,0)+1)").display(), "φ_0(φ_1(0) + 1)");
    }

    #[test]
    fn compares_the_expected_prefix() {
        assert_eq!(term("1").compare(&term("ω")), Ordering::Less);
        assert_eq!(term("ω").compare(&term("φ(1,0)")), Ordering::Less);
        assert_eq!(term("φ(1,0)").compare(&term("φ(1,1)")), Ordering::Less);
        assert_eq!(term("φ(0,ω)").compare(&term("φ(1,0)")), Ordering::Less);
    }

    #[test]
    fn expands_epsilon_zero() {
        let source = term("φ(1,0)");
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&source, 0, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(result.display(), "1");
        let FsOutcome::Expanded(result) = expand(&source, 2, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(result.display(), "φ_0(φ_0(1))");
    }

    #[test]
    fn expands_zeta_zero_from_epsilon_zero() {
        let source = term("φ(2,0)");
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&source, 0, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(result.display(), "φ_1(0)");
    }

    #[test]
    fn expands_omega_squared_by_the_cnf_convention() {
        let source = term("φ(0,2)");
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&source, 2, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(result.display(), "φ_0(1) + φ_0(1) + φ_0(1)");
    }

    #[test]
    fn rejects_successors() {
        let mut budget = Budget::new(10);
        let mut trace = Vec::new();
        assert!(matches!(expand(&term("ω + 1"), 0, &mut budget, &mut trace).unwrap(), FsOutcome::NotApplicable(_)));
    }
}
