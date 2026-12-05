//! Buchholz `ψ_ν` normal forms for `ν < ω`.
//!
//! The term layer follows Buchholz's 1986 definition with `Ω_0 = 1` and
//! `Ω_1 = Ω`. A term is a descending sum of principal terms `ψ_ν(α)`, and it is
//! accepted only when every principal satisfies `α ∈ C_ν(α)`, the standard-form
//! condition of the source definition. Input outside that fragment is rejected;
//! it is never rewritten into a guessed normal form.
//!
//! The declared fragment is `ν < ω`: every finite subscript is a Buchholz
//! cardinal index, while the `Ω_ω` hierarchy and the Mahlo extension remain
//! separate rule versions.

use std::cmp::Ordering;

use crate::budget::Budget;
use crate::error::{ErrorCode, GogError, Result};
use crate::reasoning::{Reason, ReasoningStep};

/// Result of one fundamental-sequence observation.
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// The rule produced a strictly smaller term.
    Expanded(Bocf),
    /// The rule does not apply at this term.
    NotApplicable(Reason),
}

/// One principal term `ψ_ν(α)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Principal {
    /// Collapsing subscript. Only `0` and `1` are implemented.
    pub nu: u32,
    /// Argument term.
    pub arg: Box<Bocf>,
}

/// A descending sum of principal Buchholz terms.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Bocf {
    /// Principal terms in non-increasing order.
    pub terms: Vec<Principal>,
}

impl Bocf {
    /// Zero.
    pub fn zero() -> Self {
        Self::default()
    }

    /// The principal term `ψ_0(0)`, which denotes one.
    pub fn one() -> Self {
        Self { terms: vec![one_principal()] }
    }

    /// Finite ordinal `value`, written as a sum of `value` copies of `ψ_0(0)`.
    pub fn finite(value: u64) -> Result<Self> {
        let count = usize::try_from(value)
            .ok()
            .filter(|count| *count <= 100_000)
            .ok_or_else(|| GogError::new(ErrorCode::BocfTooLarge, "the finite term is too large to materialize"))?;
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

    /// Whether this is exactly one, i.e. `ψ_0(0)`.
    pub fn is_one(&self) -> bool {
        self.terms.len() == 1 && self.terms[0].is_one()
    }

    /// Returns the finite value when every principal term is `ψ_0(0)`.
    pub fn finite_value(&self) -> Option<u64> {
        if self.terms.iter().all(Principal::is_one) { u64::try_from(self.terms.len()).ok() } else { None }
    }

    /// Compares two standard terms in ordinal order.
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.terms.iter().zip(other.terms.iter()) {
            match compare_principal(left, right) {
                Ordering::Equal => {}
                order => return order,
            }
        }
        self.terms.len().cmp(&other.terms.len())
    }

    /// Whether this term uses only `ψ_0`, i.e. denotes an ordinal below ε₀.
    pub fn is_elementary(&self) -> bool {
        self.terms.iter().all(|principal| principal.nu == 0 && principal.arg.is_elementary())
    }

    /// Predecessor of a successor term.
    pub fn predecessor(&self) -> Option<Self> {
        let last = self.terms.last()?;
        if !last.is_one() {
            return None;
        }
        let mut terms = self.terms.clone();
        terms.pop();
        Some(Self::normalized(terms))
    }

    /// Whether every principal `ψ_ν(α)` satisfies `α ∈ C_ν(α)`.
    pub fn is_standard(&self) -> bool {
        self.terms
            .iter()
            .all(|principal| principal.arg.is_standard() && in_closure(principal.nu, &principal.arg, &principal.arg))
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
    /// Whether this principal term is `ψ_0(0)`, which denotes one.
    pub fn is_one(&self) -> bool {
        self.nu == 0 && self.arg.is_zero()
    }

    /// Canonical text.
    pub fn display(&self) -> String {
        if self.is_one() {
            return "1".to_string();
        }
        format!("ψ_{}({})", self.nu, self.arg.display())
    }
}

fn one_principal() -> Principal {
    Principal { nu: 0, arg: Box::new(Bocf::zero()) }
}

/// Builds a single principal `ψ_nu(arg)`.
pub fn psi(nu: u32, arg: Bocf) -> Bocf {
    Bocf { terms: vec![Principal { nu, arg: Box::new(arg) }] }
}

fn compare_principal(left: &Principal, right: &Principal) -> Ordering {
    left.nu.cmp(&right.nu).then_with(|| left.arg.compare(&right.arg))
}

/// Membership in the closure `C_ν(β)` used by the standard-form test.
///
/// The base of the closure is every ordinal below `Ω_ν`, the sum closure is
/// checked summand by summand, and a principal `ψ_μ(ξ)` enters only through the
/// source generator clause `ξ < β`, `ξ ∈ C_ν(β)` and `ξ ∈ C_μ(ξ)`.
fn in_closure(nu: u32, x: &Bocf, beta: &Bocf) -> bool {
    if x.is_zero() {
        return true;
    }
    x.terms.iter().all(|principal| in_closure_principal(nu, principal, beta))
}

fn in_closure_principal(nu: u32, principal: &Principal, beta: &Bocf) -> bool {
    // The base contains every ordinal below Ω_nu. Since
    // ψ_μ(ξ) < Ω_{μ+1} ≤ Ω_nu whenever μ < nu, such principals are base
    // elements; for nu = 0 there are none and only zero is in the base.
    if principal.nu < nu {
        return true;
    }
    let argument = &principal.arg;
    argument.compare(beta) == Ordering::Less && in_closure(nu, argument, beta) && in_closure(principal.nu, argument, argument)
}

/// Expands a `ψ_0`-only term at observation index `index`.
///
/// On that subdomain `ψ_0(α) = ω^α`, so the rule mirrors the Cantor
/// fundamental sequence: a successor argument `β + 1` yields
/// `ψ_0(β)·(index + 1)`, and a limit argument yields `ψ_0(α[index])`. Terms
/// containing `ψ_1` are outside the registered domain and are reported as
/// not applicable instead of being approximated.
pub fn expand(term: &Bocf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    if !term.is_elementary() {
        return Ok(FsOutcome::NotApplicable(Reason::new(
            "rule/not-applicable",
            "the fundamental-sequence rule is registered only for ψ_0-only terms, which denote ordinals below ε₀",
        )));
    }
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
    if let Some(beta) = last.arg.predecessor() {
        let tail = index.checked_add(1).ok_or_else(|| {
            GogError::new(ErrorCode::BocfTooLarge, "fundamental-sequence index is too large for a coefficient")
        })?;
        let count = usize::try_from(tail)
            .ok()
            .filter(|count| *count <= 100_000)
            .ok_or_else(|| GogError::new(ErrorCode::BocfTooLarge, "the finite coefficient is too large to materialize"))?;
        let principal = Principal { nu: 0, arg: Box::new(beta) };
        let mut terms = prefix;
        terms.extend(std::iter::repeat_n(principal, count));
        let result = Bocf::normalized(terms);
        trace.push(ReasoningStep {
            rule: "bocf/fundamental-sequence@1".to_string(),
            statement: format!("expanded a successor argument at index {index}"),
            detail: Some(format!("{}[{}] = {}", term.display(), index, result.display())),
        });
        return Ok(FsOutcome::Expanded(result));
    }

    trace.push(ReasoningStep {
        rule: "bocf/fundamental-sequence@1".to_string(),
        statement: format!("expanded a limit argument at index {index}"),
        detail: Some(format!("argument {}", last.arg.display())),
    });
    match expand(&last.arg, index, budget, trace)? {
        FsOutcome::Expanded(argument) => {
            let mut terms = prefix;
            terms.extend(psi(0, argument).terms);
            let result = Bocf::normalized(terms);
            trace.push(ReasoningStep {
                rule: "bocf/fundamental-sequence@1".to_string(),
                statement: format!("rebuilt the principal term at index {index}"),
                detail: Some(format!("{}[{}] = {}", term.display(), index, result.display())),
            });
            Ok(FsOutcome::Expanded(result))
        }
        FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
    }
}

/// Parses a Buchholz normal-form expression in the declared fragment.
pub fn parse(input: &str) -> Result<Bocf> {
    if input.trim().is_empty() {
        return Err(GogError::new(ErrorCode::InputEmpty, "a Buchholz ψ expression is required"));
    }
    let mut parser = Parser::new(input);
    let term = parser.parse_sum()?;
    parser.skip_space();
    if parser.peek().is_some() {
        return Err(invalid("unexpected trailing input; expected `+` or the end of the term"));
    }
    if !term.is_standard() {
        return Err(GogError::new(
            ErrorCode::BocfNonStandard,
            format!("`{}` is outside the standard-form fragment: some principal ψ_ν(α) has α ∉ C_ν(α)", term.display()),
        ));
    }
    Ok(term)
}

fn invalid(message: impl Into<String>) -> GogError {
    GogError::new(ErrorCode::BocfInvalidTerm, message)
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
}

impl Parser {
    fn new(input: &str) -> Self {
        Self { chars: input.chars().collect(), pos: 0 }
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

    fn expect(&mut self, expected: char) -> Result<()> {
        if self.eat(expected) { Ok(()) } else { Err(invalid(format!("expected `{expected}`"))) }
    }

    fn word(&mut self) -> String {
        self.skip_space();
        let start = self.pos;
        while self.peek().is_some_and(|value| value.is_ascii_alphabetic()) {
            self.pos += 1;
        }
        self.chars[start..self.pos].iter().collect()
    }

    fn digits(&mut self) -> Option<u64> {
        let start = self.pos;
        while self.peek().is_some_and(|value| value.is_ascii_digit()) {
            self.pos += 1;
        }
        if start == self.pos {
            return None;
        }
        self.chars[start..self.pos].iter().collect::<String>().parse().ok()
    }

    fn number(&mut self) -> Result<Bocf> {
        self.skip_space();
        let value = self.digits().ok_or_else(|| invalid("expected a decimal finite term"))?;
        Bocf::finite(value)
    }

    fn parse_sum(&mut self) -> Result<Bocf> {
        let mut terms = self.parse_atom()?.terms;
        while self.eat('+') {
            terms.extend(self.parse_atom()?.terms);
        }
        Ok(Bocf::normalized(terms))
    }

    fn parse_atom(&mut self) -> Result<Bocf> {
        self.skip_space();
        match self.peek() {
            Some('(') => {
                self.pos += 1;
                let value = self.parse_sum()?;
                self.expect(')')?;
                Ok(value)
            }
            Some(value) if value.is_ascii_digit() => self.number(),
            Some('ψ') => {
                self.pos += 1;
                self.parse_psi_tail()
            }
            Some('Ω') => {
                self.pos += 1;
                self.parse_omega_tail()
            }
            Some(value) if value.is_ascii_alphabetic() => {
                let word = self.word();
                match word.as_str() {
                    "psi" => self.parse_psi_tail(),
                    "Omega" | "OMEGA" => self.parse_omega_tail(),
                    _ if word.eq_ignore_ascii_case("omega") => Ok(psi(0, Bocf::one())),
                    _ => Err(invalid(format!("unknown word `{word}`; expected `psi`, `omega` or `Omega`"))),
                }
            }
            Some('ω') => {
                self.pos += 1;
                Ok(psi(0, Bocf::one()))
            }
            Some(value) => Err(invalid(format!("unexpected character `{value}`"))),
            None => Err(invalid("expected a Buchholz ψ term")),
        }
    }

    fn parse_psi_tail(&mut self) -> Result<Bocf> {
        let mut nu = 0;
        if self.eat('_') {
            nu = self.digits().ok_or_else(|| invalid("expected a decimal subscript after `_`"))?;
        } else if self.peek().is_some_and(|value| value.is_ascii_digit()) {
            nu = self.digits().ok_or_else(|| invalid("expected a decimal subscript"))?;
        }
        let nu = u32::try_from(nu)
            .map_err(|_| GogError::new(ErrorCode::BocfOutOfDomain, format!("subscript {nu} is too large to represent")))?;
        self.expect('(')?;
        let argument = self.parse_sum()?;
        self.expect(')')?;
        Ok(psi(nu, argument))
    }

    fn parse_omega_tail(&mut self) -> Result<Bocf> {
        let mut nu = 1u64;
        if self.eat('_') {
            nu = self.digits().ok_or_else(|| invalid("expected a decimal subscript after `_`"))?;
        } else if self.peek().is_some_and(|value| value.is_ascii_digit()) {
            nu = self.digits().ok_or_else(|| invalid("expected a decimal subscript"))?;
        }
        let nu = u32::try_from(nu)
            .map_err(|_| GogError::new(ErrorCode::BocfOutOfDomain, format!("subscript {nu} is too large to represent")))?;
        Ok(psi(nu, Bocf::zero()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn term(text: &str) -> Bocf {
        parse(text).unwrap()
    }

    #[test]
    fn parses_and_displays_canonical_forms() {
        for text in [
            "0",
            "1",
            "42",
            "ψ_0(0)",
            "ψ_0(1)",
            "ψ_0(ψ_1(0))",
            "ψ_0(ψ_1(0)+1)",
            "ψ_1(0)",
            "ψ_1(1)",
            "ψ_1(ψ_1(0))",
            "ψ_0(ψ_1(ψ_1(0)))",
            "ψ_2(0)",
            "ψ_3(0)",
            "Ω_2",
            "omega",
            "Omega",
            "psi_0(psi_1(0))",
        ] {
            let parsed = term(text);
            let printed = parsed.display();
            let reparsed = term(&printed);
            assert_eq!(parsed, reparsed, "round trip failed for {text}");
        }
    }

    #[test]
    fn normalizes_unordered_summands() {
        let value = term("1 + ψ_0(ψ_1(0)) + ψ_0(1) + 1");
        assert_eq!(value.display(), "ψ_0(ψ_1(0)) + ψ_0(1) + 2");
    }

    #[test]
    fn orders_the_source_examples() {
        let chain = [
            "ψ_0(0)",
            "ψ_0(1)",
            "ψ_0(2)",
            "ψ_0(ψ_0(1))",
            "ψ_0(ψ_1(0))",
            "ψ_0(ψ_1(0)+1)",
            "ψ_0(ψ_1(0)+ψ_1(0))",
            "ψ_0(ψ_1(1))",
            "ψ_0(ψ_1(ψ_1(0)))",
            "ψ_1(0)",
            "ψ_2(0)",
        ];
        for window in chain.windows(2) {
            let left = term(window[0]);
            let right = term(window[1]);
            assert_eq!(left.compare(&right), Ordering::Less, "{} should be below {}", window[0], window[1]);
        }
    }

    #[test]
    fn rejects_collapsed_arguments() {
        // psi_0(psi_0(Omega)) is psi_0(epsilon_0) = epsilon_0 = psi_0(Omega), so
        // the argument is not in C_0(argument) and the text is not a normal form.
        assert_eq!(parse("ψ_0(ψ_0(ψ_1(0)))").unwrap_err().code, ErrorCode::BocfNonStandard);
    }

    #[test]
    fn orders_higher_cardinal_indices() {
        assert_eq!(term("ψ_1(0)").compare(&term("ψ_2(0)")), Ordering::Less);
        assert_eq!(term("Ω").compare(&term("Ω_2")), Ordering::Less);
        assert_eq!(term("Ω_2"), term("ψ_2(0)"));
        assert_eq!(term("ψ_0(ψ_2(0))").display(), "ψ_0(ψ_2(0))");
    }

    fn expanded(text: &str, index: u64) -> Option<String> {
        let mut budget = Budget::new(10_000);
        let mut trace = Vec::new();
        match expand(&term(text), index, &mut budget, &mut trace).unwrap() {
            FsOutcome::Expanded(value) => Some(value.display()),
            FsOutcome::NotApplicable(_) => None,
        }
    }

    #[test]
    fn expands_elementary_terms() {
        assert_eq!(expanded("ψ_0(1)", 0).as_deref(), Some("1"));
        assert_eq!(expanded("ψ_0(2)", 2).as_deref(), Some("ψ_0(1) + ψ_0(1) + ψ_0(1)"));
        assert_eq!(expanded("ψ_0(ψ_0(1))", 2).as_deref(), Some("ψ_0(3)"));
        assert_eq!(expanded("ψ_0(1)+ψ_0(1)", 2).as_deref(), Some("ψ_0(1) + 3"));
    }

    #[test]
    fn expansion_stays_inside_the_elementary_domain() {
        assert!(expanded("ψ_0(1)+1", 2).is_none());
        assert!(expanded("0", 2).is_none());
        assert!(expanded("ψ_0(ψ_1(0))", 2).is_none());
        assert!(expanded("ψ_1(0)", 2).is_none());
    }

    #[test]
    fn finite_terms_compare_by_value() {
        assert_eq!(term("7").compare(&term("8")), Ordering::Less);
        assert_eq!(term("7").compare(&term("7")), Ordering::Equal);
        assert_eq!(term("ψ_0(0)").finite_value(), Some(1));
        assert_eq!(term("ψ_0(1)").finite_value(), None);
    }
}
