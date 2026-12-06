//! Cantor normal form below epsilon-zero.
//!
//! A term is a descending sum of `omega^exponent * coefficient` components. The
//! parser accepts ASCII `w` as an alias for `omega`, `*` or `·` for
//! multiplication, and parenthesized exponents.

use std::cmp::Ordering;

/// Version of this notation ruleset.
pub const VERSION: &str = "1";

use googology_types::{
    budget::Budget,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// One Cantor normal form component.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Term {
    /// Exponent ordinal.
    pub exp: Box<Cnf>,
    /// Positive finite coefficient.
    pub coeff: u64,
}

/// A canonical Cantor normal form term below epsilon-zero.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Cnf {
    /// Components in strictly descending exponent order.
    pub terms: Vec<Term>,
}

/// Result of one fundamental-sequence observation.
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// The rule produced a strictly smaller term.
    Expanded(Cnf),
    /// The rule does not apply at this term.
    NotApplicable(Reason),
}

impl Cnf {
    /// Zero ordinal.
    pub fn zero() -> Self {
        Self::default()
    }

    /// Finite ordinal `value`.
    pub fn finite(value: u64) -> Self {
        if value == 0 {
            return Self::zero();
        }
        Self { terms: vec![Term { exp: Box::new(Self::zero()), coeff: value }] }
    }

    /// Builds `omega^exp * coeff`, normalizing when the exponent is zero.
    pub fn power(exp: Cnf, coeff: u64) -> Self {
        if coeff == 0 {
            return Self::zero();
        }
        if exp.is_zero() {
            return Self::finite(coeff);
        }
        Self { terms: vec![Term { exp: Box::new(exp), coeff }] }
    }

    /// Normalizes a list of components.
    pub fn normalized(mut terms: Vec<Term>) -> Result<Self> {
        terms.retain(|term| term.coeff > 0);
        terms.sort_by(|left, right| right.exp.compare(&left.exp));
        let mut merged: Vec<Term> = Vec::with_capacity(terms.len());
        for term in terms {
            if let Some(last) = merged.last_mut() {
                if last.exp == term.exp {
                    last.coeff = last.coeff.checked_add(term.coeff).ok_or_else(|| {
                        GogError::new(ErrorCode::CnfCoefficientOverflow, "coefficient addition overflowed u64")
                    })?;
                    continue;
                }
            }
            merged.push(term);
        }
        Ok(Self { terms: merged })
    }

    /// Whether this is zero.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Whether this is the ordinal one.
    pub fn is_one(&self) -> bool {
        self.terms.len() == 1 && self.terms[0].exp.is_zero() && self.terms[0].coeff == 1
    }

    /// Whether this ordinal is a limit ordinal.
    pub fn is_limit(&self) -> bool {
        self.terms.last().is_some_and(|term| !term.exp.is_zero())
    }

    /// Predecessor of a successor ordinal.
    pub fn predecessor(&self) -> Option<Self> {
        let last = self.terms.last()?;
        if !last.exp.is_zero() {
            return None;
        }
        let mut terms = self.terms[..self.terms.len() - 1].to_vec();
        if last.coeff > 1 {
            terms.push(Term { exp: Box::new(Self::zero()), coeff: last.coeff - 1 });
        }
        Some(Self { terms })
    }

    /// Compares two canonical terms in ordinal order.
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.terms.iter().zip(other.terms.iter()) {
            match left.exp.compare(&right.exp) {
                Ordering::Equal => match left.coeff.cmp(&right.coeff) {
                    Ordering::Equal => continue,
                    ordering => return ordering,
                },
                ordering => return ordering,
            }
        }
        self.terms.len().cmp(&other.terms.len())
    }

    /// Canonical text.
    pub fn display(&self) -> String {
        if self.terms.is_empty() {
            return "0".to_string();
        }
        self.terms.iter().map(display_term).collect::<Vec<_>>().join(" + ")
    }

    fn atomic_exponent(&self) -> bool {
        if self.terms.is_empty() {
            return true;
        }
        if self.terms.len() != 1 {
            return false;
        }
        let term = &self.terms[0];
        if term.exp.is_zero() {
            return true;
        }
        term.coeff == 1 && term.exp.atomic_exponent()
    }
}

fn display_term(term: &Term) -> String {
    if term.exp.is_zero() {
        return term.coeff.to_string();
    }
    let base = if term.exp.is_one() { "ω".to_string() } else { format!("ω^{}", display_exponent(&term.exp)) };
    if term.coeff == 1 { base } else { format!("{base}·{}", term.coeff) }
}

fn display_exponent(exp: &Cnf) -> String {
    if exp.atomic_exponent() { exp.display() } else { format!("({})", exp.display()) }
}

/// Parses a Cantor normal form expression.
pub fn parse(text: &str) -> Result<Cnf> {
    if text.trim().is_empty() {
        return Err(GogError::new(ErrorCode::InputEmpty, "a Cantor normal form expression is required"));
    }
    let mut parser = Parser::new(text);
    let value = parser.parse_ordinal()?;
    parser.skip_space();
    if !parser.eof() {
        return Err(GogError::new(
            ErrorCode::CnfInvalidTerm,
            format!("unexpected input at character {}", parser.position() + 1),
        ));
    }
    Ok(value)
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
}

impl Parser {
    fn new(text: &str) -> Self {
        Self { chars: text.chars().collect(), pos: 0 }
    }

    fn eof(&self) -> bool {
        self.pos >= self.chars.len()
    }

    fn position(&self) -> usize {
        self.pos
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<char> {
        let value = self.peek()?;
        self.pos += 1;
        Some(value)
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

    fn parse_ordinal(&mut self) -> Result<Cnf> {
        let mut terms = Vec::new();
        loop {
            let factor = self.parse_factor()?;
            terms.extend(factor.terms);
            self.skip_space();
            if self.eat('+') {
                continue;
            }
            break;
        }
        Cnf::normalized(terms)
    }

    fn parse_factor(&mut self) -> Result<Cnf> {
        self.skip_space();
        let Some(next) = self.peek() else {
            return Err(GogError::new(ErrorCode::CnfInvalidTerm, "expected a term"));
        };
        if next.is_ascii_digit() {
            let value = self.parse_number()?;
            if self.eat('*') || self.eat('·') {
                let mut term = self.parse_omega_term()?;
                if value == 0 {
                    return Ok(Cnf::zero());
                }
                term.coeff = value;
                return Ok(Cnf::power(*term.exp, term.coeff));
            }
            return Ok(Cnf::finite(value));
        }
        if self.starts_omega() {
            let mut term = self.parse_omega_term()?;
            if self.eat('*') || self.eat('·') {
                let value = self.parse_number()?;
                if value == 0 {
                    return Ok(Cnf::zero());
                }
                term.coeff = value;
            }
            return Ok(Cnf::power(*term.exp, term.coeff));
        }
        if next == '(' {
            self.bump();
            let value = self.parse_ordinal()?;
            if !self.eat(')') {
                return Err(GogError::new(ErrorCode::CnfInvalidTerm, "expected `)`"));
            }
            if self.eat('*') || self.eat('·') {
                return Err(GogError::new(
                    ErrorCode::CnfInvalidTerm,
                    "`*` must be applied to an omega power, not to a parenthesized sum",
                ));
            }
            return Ok(value);
        }
        Err(GogError::new(ErrorCode::CnfInvalidTerm, format!("unexpected character `{next}`")))
    }

    fn parse_omega_term(&mut self) -> Result<Term> {
        self.skip_space();
        if !self.eat_omega() {
            return Err(GogError::new(ErrorCode::CnfInvalidTerm, "expected `ω`, `w` or `omega`"));
        }
        let exponent = if self.eat('^') { self.parse_exponent()? } else { Cnf::finite(1) };
        Ok(Term { exp: Box::new(exponent), coeff: 1 })
    }

    fn starts_omega(&self) -> bool {
        match self.peek() {
            Some('ω') | Some('w') | Some('W') => true,
            Some('o') | Some('O') => self.chars.iter().skip(self.pos).take(5).collect::<String>().eq_ignore_ascii_case("omega"),
            _ => false,
        }
    }

    fn eat_omega(&mut self) -> bool {
        self.skip_space();
        let width = match self.peek() {
            Some('ω') | Some('w') | Some('W') => 1,
            Some('o') | Some('O') if self.starts_omega() => 5,
            _ => return false,
        };
        self.pos += width;
        true
    }

    fn parse_exponent(&mut self) -> Result<Cnf> {
        self.skip_space();
        if self.eat('(') {
            let value = self.parse_ordinal()?;
            if !self.eat(')') {
                return Err(GogError::new(ErrorCode::CnfInvalidTerm, "expected `)`"));
            }
            return Ok(value);
        }
        self.parse_exponent_atom()
    }

    fn parse_exponent_atom(&mut self) -> Result<Cnf> {
        self.skip_space();
        let Some(next) = self.peek() else {
            return Err(GogError::new(ErrorCode::CnfInvalidTerm, "expected an exponent"));
        };
        if next.is_ascii_digit() {
            return Ok(Cnf::finite(self.parse_number()?));
        }
        if self.starts_omega() {
            let term = self.parse_omega_term()?;
            return Ok(Cnf::power(*term.exp, term.coeff));
        }
        Err(GogError::new(ErrorCode::CnfInvalidTerm, format!("unexpected exponent character `{next}`")))
    }

    fn parse_number(&mut self) -> Result<u64> {
        self.skip_space();
        let start = self.pos;
        while self.peek().is_some_and(|next| next.is_ascii_digit()) {
            self.pos += 1;
        }
        if start == self.pos {
            return Err(GogError::new(ErrorCode::CnfInvalidTerm, "expected a decimal coefficient"));
        }
        let text: String = self.chars[start..self.pos].iter().collect();
        text.parse::<u64>()
            .map_err(|_| GogError::new(ErrorCode::CnfCoefficientOverflow, format!("coefficient `{text}` does not fit u64")))
    }
}

/// Expands a limit ordinal at observation index `index`.
pub fn expand(term: &Cnf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let Some(last) = term.terms.last() else {
        return Ok(FsOutcome::NotApplicable(Reason::new(
            "rule/not-applicable",
            "zero has no fundamental sequence at observation index",
        )));
    };
    if last.exp.is_zero() {
        return Ok(FsOutcome::NotApplicable(Reason::new(
            "rule/not-applicable",
            "a successor ordinal has no fundamental sequence at observation index",
        )));
    }
    let prefix = term.terms[..term.terms.len() - 1].to_vec();
    if let Some(beta) = last.exp.predecessor() {
        let tail = index.checked_add(1).ok_or_else(|| {
            GogError::new(ErrorCode::CnfCoefficientOverflow, "fundamental-sequence index is too large for a coefficient")
        })?;
        let mut terms = prefix;
        if last.coeff > 1 {
            terms.push(Term { exp: last.exp.clone(), coeff: last.coeff - 1 });
        }
        terms.push(Term { exp: Box::new(beta), coeff: tail });
        let result = Cnf::normalized(terms)?;
        trace.push(ReasoningStep::new(
            "cnf/fundamental-sequence@1",
            StepKind::Expand,
            serde_json::json!({
                "rule": "successor-exponent",
                "from": term.display(),
                "index": index,
                "to": result.display(),
            }),
        ));
        return Ok(FsOutcome::Expanded(result));
    }

    trace.push(ReasoningStep::new(
        "cnf/fundamental-sequence@1",
        StepKind::Expand,
        serde_json::json!({
            "rule": "limit-exponent",
            "exponent": last.exp.display(),
            "index": index,
        }),
    ));
    match expand(&last.exp, index, budget, trace)? {
        FsOutcome::Expanded(exponent) => {
            let mut terms = prefix;
            terms.push(Term { exp: Box::new(exponent), coeff: last.coeff });
            let result = Cnf::normalized(terms)?;
            trace.push(ReasoningStep::new(
                "cnf/fundamental-sequence@1",
                StepKind::Expand,
                serde_json::json!({
                    "rule": "rebuilt-principal",
                    "from": term.display(),
                    "index": index,
                    "to": result.display(),
                }),
            ));
            Ok(FsOutcome::Expanded(result))
        }
        FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_and_displays_canonical_forms() {
        for text in [
            "0",
            "1",
            "42",
            "ω",
            "ω^2",
            "ω^ω",
            "ω^(ω^2+1)",
            "ω^2·3 + ω·2 + 7",
            "w^2*3 + w*2 + 7",
            "omega^2 + omega",
            "OMEGA^(omega+1)",
        ] {
            let parsed = parse(text).unwrap();
            let printed = parsed.display();
            let reparsed = parse(&printed).unwrap();
            assert_eq!(parsed, reparsed, "round trip failed for {text}");
        }
    }

    #[test]
    fn normalizes_unordered_summands() {
        let value = parse("ω + ω^2 + 1 + ω").unwrap();
        assert_eq!(value.display(), "ω^2 + ω·2 + 1");
    }

    #[test]
    fn compares_by_exponent_then_coefficient() {
        assert_eq!(parse("ω^2").unwrap().compare(&parse("ω·3 + 50").unwrap()), Ordering::Greater);
        assert_eq!(parse("ω·2").unwrap().compare(&parse("ω·3").unwrap()), Ordering::Less);
        assert_eq!(parse("ω").unwrap().compare(&parse("ω + 1").unwrap()), Ordering::Less);
    }

    #[test]
    fn fundamental_sequences_for_successor_exponents() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&parse("ω^2").unwrap(), 2, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(result.display(), "ω·3");
    }

    #[test]
    fn fundamental_sequences_for_limit_exponents() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&parse("ω^ω").unwrap(), 2, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(result.display(), "ω^3");
    }

    #[test]
    fn successor_has_no_fundamental_sequence() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        assert!(matches!(expand(&parse("ω^2 + 1").unwrap(), 0, &mut budget, &mut trace).unwrap(), FsOutcome::NotApplicable(_)));
    }

    #[test]
    fn budget_exhaustion_is_reported() {
        let mut budget = Budget::new(0);
        let mut trace = Vec::new();
        assert_eq!(expand(&parse("ω^ω").unwrap(), 0, &mut budget, &mut trace).unwrap_err().code, ErrorCode::BudgetExhausted);
    }
}
