//! Buchholz `ψ_ν` normal forms for `ν ≤ ω`.
//!
//! The term layer follows Buchholz's 1986 definition with `Ω_0 = 1` and
//! `Ω_1 = Ω`. A term is a descending sum of principal terms `ψ_ν(α)`, and it is
//! accepted only when every principal satisfies `α ∈ C_ν(α)`, the standard-form
//! condition of the source definition. Input outside that fragment is rejected;
//! it is never rewritten into a guessed normal form.
//!
//! The declared fragment is `ν ≤ ω`: finite subscripts are Buchholz cardinal
//! indices, and `Ω_ω` is the singular limit reached by rule 3. The Mahlo
//! extension and the `Ω_ω`-row matrix comparison remain separate rule versions.
//!
//! Fundamental sequences follow the six rules listed for Buchholz ψ at
//! <https://neugierde.github.io/cantors-attic/Buchholz%27s_%CF%88_functions>.
//! The observation index is the source's `η`; a term with uncountable
//! cofinality `Ω_ν` has no ω-indexed sequence and is reported as not applicable.

use std::cmp::Ordering;

/// Version of this notation ruleset.
pub const VERSION: &str = "1";

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// Result of one fundamental-sequence observation.
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// The rule produced a strictly smaller term.
    Expanded(Bocf),
    /// The rule does not apply at this term.
    NotApplicable(Reason),
}

/// Failure while parsing a Buchholz normal-form expression.
///
/// Every variant owns its stable wire code and structured parameters; the
/// transitional [`GogError`] wrapper is produced at the boundary only.
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "bocf")]
pub enum BocfParseError {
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
    /// The parsed term is outside the standard-form fragment.
    #[diagnostic(code = "non-standard-term")]
    NonStandard {
        /// Canonical text of the rejected term.
        term: String,
    },
    /// A capability constructor rejected the term during parsing.
    #[diagnostic(transparent)]
    Other(GogError),
}

impl BocfParseError {
    /// Legacy code carried by the transitional [`GogError`] boundary.
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::InvalidTerm { .. } => ErrorCode::BocfInvalidTerm,
            Self::NonStandard { .. } => ErrorCode::BocfNonStandard,
            Self::Other(inner) => inner.code,
        }
    }
}

impl From<BocfParseError> for GogError {
    fn from(error: BocfParseError) -> Self {
        if let BocfParseError::Other(inner) = error {
            return inner;
        }
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

impl From<GogError> for BocfParseError {
    fn from(error: GogError) -> Self {
        Self::Other(error)
    }
}

/// A Buchholz subscript: a finite index or the limit subscript `ω`.
///
/// The derived order places every finite index below `ω`, so comparisons and
/// closure membership reuse the source rule `ν < μ ⇒ ψ_ν(α) < ψ_μ(β)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Subscript {
    /// A finite subscript `ν`.
    Finite(u32),
    /// The limit subscript `ω`, which is above every finite index.
    Omega,
}

impl Subscript {
    /// TeX fragment for the subscript.
    pub fn tex(self) -> String {
        match self {
            Self::Finite(nu) => nu.to_string(),
            Self::Omega => "\\omega".to_string(),
        }
    }
}

impl std::fmt::Display for Subscript {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Finite(nu) => write!(formatter, "{nu}"),
            Self::Omega => formatter.write_str("ω"),
        }
    }
}

/// One principal term `ψ_ν(α)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Principal {
    /// Collapsing subscript.
    pub nu: Subscript,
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
        self.terms.iter().all(|principal| principal.nu == Subscript::Finite(0) && principal.arg.is_elementary())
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
        self.nu == Subscript::Finite(0) && self.arg.is_zero()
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
    Principal { nu: Subscript::Finite(0), arg: Box::new(Bocf::zero()) }
}

/// Builds a single principal `ψ_nu(arg)`.
pub fn psi(nu: Subscript, arg: Bocf) -> Bocf {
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
fn in_closure(nu: Subscript, x: &Bocf, beta: &Bocf) -> bool {
    if x.is_zero() {
        return true;
    }
    x.terms.iter().all(|principal| in_closure_principal(nu, principal, beta))
}

fn in_closure_principal(nu: Subscript, principal: &Principal, beta: &Bocf) -> bool {
    // The base contains every ordinal below Ω_nu. Since
    // ψ_μ(ξ) < Ω_{μ+1} ≤ Ω_nu whenever μ < nu, such principals are base
    // elements; for nu = 0 there are none and only zero is in the base.
    if principal.nu < nu {
        return true;
    }
    let argument = &principal.arg;
    argument.compare(beta) == Ordering::Less && in_closure(nu, argument, beta) && in_closure(principal.nu, argument, argument)
}

/// Cofinality class used to select one of the source fundamental-sequence
/// rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Cof {
    /// Cofinality one: zero or a successor.
    One,
    /// Countable cofinality `ω`.
    Natural,
    /// Uncountable cofinality `Ω_ν` with `ν ≥ 1`.
    Omega(u32),
}

fn cofinality(term: &Bocf) -> Cof {
    term.terms.last().map_or(Cof::One, cofinality_principal)
}

fn cofinality_principal(principal: &Principal) -> Cof {
    let argument = &principal.arg;
    if argument.is_zero() {
        return match principal.nu {
            Subscript::Finite(0) => Cof::One,
            Subscript::Finite(nu) => Cof::Omega(nu),
            // Ω_ω is singular: its cofinality is the countable sequence
            // ψ_0(0), ψ_1(0), ψ_2(0), … from rule 3.
            Subscript::Omega => Cof::Natural,
        };
    }
    if argument.predecessor().is_some() {
        return Cof::Natural;
    }
    match cofinality(argument) {
        Cof::One => Cof::One,
        Cof::Natural => Cof::Natural,
        // Rule 5 keeps the argument's cardinal cofinality only when it does not
        // exceed ν; rule 6 turns every larger cardinal cofinality into ω.
        Cof::Omega(nu) if Subscript::Finite(nu) <= principal.nu => Cof::Omega(nu),
        Cof::Omega(_) => Cof::Natural,
    }
}

/// The principal `Ω_ν`; `Ω_0` is the finite term one.
fn omega_principal(nu: Subscript) -> Bocf {
    if nu == Subscript::Finite(0) { Bocf::one() } else { psi(nu, Bocf::zero()) }
}

/// Result of a rule that can either expand or refuse.
fn expanded_or(reason: impl Into<String>) -> FsOutcome {
    FsOutcome::NotApplicable(Reason::new("rule/not-applicable", reason))
}

/// Evaluates the `index`-th element of `term` when the index is itself a term.
///
/// Source rule 6 reads `ψ_ν(β[γ[η]])`, so it needs `β[γ]` for transfinite
/// `γ`. Rules 1, 2 and 5 are valid at any index below the cofinality, which is
/// exactly what this function computes. An ω-indexed term is handed back to
/// [`expand`] when the index is finite.
fn expand_indexed(term: &Bocf, index: &Bocf, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    match cofinality(term) {
        Cof::Natural => match index.finite_value() {
            Some(value) => expand(term, value, budget, trace),
            None => Ok(expanded_or("a term of countable cofinality ω only has an ω-indexed sequence")),
        },
        Cof::One => {
            if index.is_zero() {
                Ok(FsOutcome::Expanded(term.predecessor().unwrap_or_else(Bocf::zero)))
            } else {
                Ok(expanded_or("cofinality one admits only index 0"))
            }
        }
        Cof::Omega(nu) => {
            let Some(last) = term.terms.last() else {
                return Ok(expanded_or("zero has no cardinal-cofinality fundamental sequence"));
            };
            let prefix = &term.terms[..term.terms.len() - 1];
            let inner = if last.arg.is_zero() {
                // Rule 2: Ω_ν[η] = η for η < Ω_ν.
                if index.compare(&omega_principal(Subscript::Finite(nu))) != Ordering::Less {
                    return Ok(expanded_or("the observation index must be below the uncountable cofinality Ω_ν"));
                }
                index.clone()
            } else {
                // Rule 5: ψ_ν(α)[η] = ψ_ν(α[η]).
                match expand_indexed(&last.arg, index, budget, trace)? {
                    FsOutcome::Expanded(argument) => psi(last.nu, argument),
                    FsOutcome::NotApplicable(reason) => return Ok(FsOutcome::NotApplicable(reason)),
                }
            };
            let mut terms = prefix.to_vec();
            terms.extend(inner.terms);
            Ok(FsOutcome::Expanded(Bocf::normalized(terms)))
        }
    }
}

/// Expands a standard term at observation index `index`.
///
/// The rule set is the six-rule list for Buchholz ψ: sums expand their last
/// principal, `ψ_ν(β+1)` expands to `ψ_ν(β)·index`, a countable-cofinality
/// argument expands pointwise, and a cardinal-cofinality argument larger than
/// `ν` uses the rule-6 iteration. Terms of uncountable cofinality, such as
/// `ψ_1(0)` or `ψ_1(ψ_1(0))`, have no ω-indexed sequence and are reported as
/// not applicable.
pub fn expand(term: &Bocf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let Some(last) = term.terms.last() else {
        return Ok(expanded_or("zero has no fundamental sequence at observation index"));
    };
    if last.is_one() {
        return Ok(expanded_or("a successor ordinal has no fundamental sequence at observation index"));
    }
    match cofinality(term) {
        Cof::One => Ok(expanded_or("a successor ordinal has no fundamental sequence at observation index")),
        Cof::Omega(nu) => {
            Ok(expanded_or(format!("the term has uncountable cofinality Ω_{nu}, so it has no ω-indexed fundamental sequence")))
        }
        Cof::Natural => {
            let prefix = &term.terms[..term.terms.len() - 1];
            match expand_principal(last, index, budget, trace)? {
                FsOutcome::Expanded(expanded) => {
                    let mut terms = prefix.to_vec();
                    terms.extend(expanded.terms);
                    let result = Bocf::normalized(terms);
                    if !result.is_standard() {
                        return Ok(expanded_or("the constructed observation lies outside the standard fragment"));
                    }
                    trace.push(ReasoningStep::new(
                        "bocf/fundamental-sequence@2",
                        StepKind::Expand,
                        serde_json::json!({
                            "from": term.display(),
                            "index": index.to_string(),
                            "to": result.display(),
                        }),
                    ));
                    Ok(FsOutcome::Expanded(result))
                }
                FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
            }
        }
    }
}

/// Expands one principal `ψ_ν(α)` at a natural index.
fn expand_principal(
    principal: &Principal,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<FsOutcome> {
    if principal.nu == Subscript::Omega && principal.arg.is_zero() {
        // Rule 3: ψ_ω(0)[η] = ψ_η(0).
        let finite = u32::try_from(index)
            .map_err(|_| GogError::new(ErrorCode::BocfTooLarge, "the observation index is too large for a finite subscript"))?;
        return Ok(FsOutcome::Expanded(psi(Subscript::Finite(finite), Bocf::zero())));
    }
    if let Some(argument) = principal.arg.predecessor() {
        // Rule 4: ψ_ν(β+1)[η] = ψ_ν(β)·η.
        let count = usize::try_from(index)
            .ok()
            .filter(|count| *count <= 100_000)
            .ok_or_else(|| GogError::new(ErrorCode::BocfTooLarge, "the finite coefficient is too large to materialize"))?;
        let repeated = Principal { nu: principal.nu, arg: Box::new(argument) };
        return Ok(FsOutcome::Expanded(Bocf::normalized(std::iter::repeat_n(repeated, count).collect())));
    }
    match cofinality(&principal.arg) {
        Cof::Natural => {
            // Rule 5 at a natural index: ψ_ν(β)[η] = ψ_ν(β[η]).
            match expand(&principal.arg, index, budget, trace)? {
                FsOutcome::Expanded(argument) => Ok(FsOutcome::Expanded(psi(principal.nu, argument))),
                FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
            }
        }
        Cof::Omega(cardinal) => {
            // Rule 6: β has cofinality Ω_cardinal and cardinal > ν. With
            // μ = cardinal - 1, γ[0] = Ω_μ, γ[η+1] = ψ_μ(β[γ[η]]) and
            // ψ_ν(β)[η] = ψ_ν(β[γ[η]]).
            if index > 10_000 {
                return Err(GogError::new(ErrorCode::BocfTooLarge, "the rule-6 iteration is too deep to materialize"));
            }
            let mu = Subscript::Finite(cardinal - 1);
            let mut gamma = omega_principal(mu);
            let mut argument = match expand_indexed(&principal.arg, &gamma, budget, trace)? {
                FsOutcome::Expanded(value) => value,
                FsOutcome::NotApplicable(reason) => return Ok(FsOutcome::NotApplicable(reason)),
            };
            for _ in 1..=index {
                budget.spend(1)?;
                gamma = psi(mu, argument);
                argument = match expand_indexed(&principal.arg, &gamma, budget, trace)? {
                    FsOutcome::Expanded(value) => value,
                    FsOutcome::NotApplicable(reason) => return Ok(FsOutcome::NotApplicable(reason)),
                };
            }
            Ok(FsOutcome::Expanded(psi(principal.nu, argument)))
        }
        Cof::One => Ok(expanded_or("a principal of cofinality one has no limit observation")),
    }
}

/// Parses a Buchholz normal-form expression in the declared fragment.
pub fn parse(input: &str) -> std::result::Result<Bocf, BocfParseError> {
    if input.trim().is_empty() {
        return Err(BocfParseError::Empty);
    }
    let mut parser = Parser::new(input);
    let term = parser.parse_sum()?;
    parser.skip_space();
    if parser.peek().is_some() {
        return Err(parser.fail("`+` or the end of the term"));
    }
    if !term.is_standard() {
        return Err(BocfParseError::NonStandard { term: term.display() });
    }
    Ok(term)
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

    fn fail(&self, expected: impl Into<String>) -> BocfParseError {
        BocfParseError::InvalidTerm {
            position: if self.pos >= self.chars.len() { self.chars.len() } else { self.pos + 1 },
            expected: expected.into(),
            found: self.peek().map(String::from),
        }
    }

    fn expect(&mut self, expected: char) -> std::result::Result<(), BocfParseError> {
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

    fn number(&mut self) -> std::result::Result<Bocf, BocfParseError> {
        self.skip_space();
        let value = self.digits().ok_or_else(|| self.fail("a decimal finite term"))?;
        Ok(Bocf::finite(value)?)
    }

    fn parse_sum(&mut self) -> std::result::Result<Bocf, BocfParseError> {
        let mut terms = self.parse_atom()?.terms;
        while self.eat('+') {
            terms.extend(self.parse_atom()?.terms);
        }
        Ok(Bocf::normalized(terms))
    }

    fn parse_atom(&mut self) -> std::result::Result<Bocf, BocfParseError> {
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
                    _ if word.eq_ignore_ascii_case("omega") => Ok(psi(Subscript::Finite(0), Bocf::one())),
                    _ => Err(self.fail(format!("`psi`, `omega` or `Omega`; found `{word}`"))),
                }
            }
            Some('ω') => {
                self.pos += 1;
                Ok(psi(Subscript::Finite(0), Bocf::one()))
            }
            Some(value) => Err(self.fail(format!("a term instead of `{value}`"))),
            None => Err(self.fail("a term")),
        }
    }

    fn parse_subscript(&mut self, default: Subscript) -> std::result::Result<Subscript, BocfParseError> {
        self.skip_space();
        let present = if self.eat('_') {
            self.skip_space();
            true
        } else {
            self.peek().is_some_and(|value| value.is_ascii_digit())
        };
        if !present {
            return Ok(default);
        }
        if self.peek() == Some('ω') {
            self.pos += 1;
            return Ok(Subscript::Omega);
        }
        if self.peek().is_some_and(|value| value.is_ascii_alphabetic()) {
            let word = self.word();
            if word.eq_ignore_ascii_case("omega") {
                return Ok(Subscript::Omega);
            }
            return Err(self.fail(format!("a decimal index or `ω`; found `{word}`")));
        }
        let nu = self.digits().ok_or_else(|| self.fail("a decimal subscript or `ω`"))?;
        let nu = u32::try_from(nu)
            .map_err(|_| GogError::new(ErrorCode::BocfOutOfDomain, format!("subscript {nu} is too large to represent")))?;
        Ok(Subscript::Finite(nu))
    }

    fn parse_psi_tail(&mut self) -> std::result::Result<Bocf, BocfParseError> {
        let nu = self.parse_subscript(Subscript::Finite(0))?;
        self.expect('(')?;
        let argument = self.parse_sum()?;
        self.expect(')')?;
        Ok(psi(nu, argument))
    }

    fn parse_omega_tail(&mut self) -> std::result::Result<Bocf, BocfParseError> {
        let nu = self.parse_subscript(Subscript::Finite(1))?;
        Ok(psi(nu, Bocf::zero()))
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

        let unterminated = parse("ψ_0(0").unwrap_err();
        assert_eq!(Diagnostic::code(&unterminated), "bocf/invalid-term");
        assert_eq!(Diagnostic::params(&unterminated)["expected"], "`)`");
        assert_eq!(Diagnostic::params(&unterminated)["position"], 5);
        assert_eq!(Diagnostic::params(&unterminated)["found"], serde_json::Value::Null);

        let non_standard = parse("ψ_0(ψ_0(ψ_1(0)))").unwrap_err();
        assert_eq!(Diagnostic::code(&non_standard), "bocf/non-standard-term");
        assert_eq!(Diagnostic::params(&non_standard)["term"], "ψ_0(ψ_0(ψ_1(0)))");

        let subscript = parse("ψ_4294967296(0)").unwrap_err();
        assert_eq!(Diagnostic::code(&subscript), "bocf/out-of-domain");

        assert_eq!(GogError::from(empty).code, ErrorCode::InputEmpty);
        assert_eq!(GogError::from(non_standard).code, ErrorCode::BocfNonStandard);
    }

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
            "ψ_ω(0)",
            "ψ_ω(1)",
            "ψ_0(ψ_ω(0))",
            "Ω_2",
            "Ω_ω",
            "omega",
            "Omega",
            "psi_0(psi_1(0))",
            "psi_omega(0)",
            "Omega_omega",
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
            "ψ_3(0)",
            "ψ_ω(0)",
            "ψ_ω(0)+1",
            "ψ_ω(1)",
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
        assert_eq!(GogError::from(parse("ψ_0(ψ_0(ψ_1(0)))").unwrap_err()).code, ErrorCode::BocfNonStandard);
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
    fn expands_elementary_terms_with_the_sourced_index_convention() {
        // Rule 4 reads ψ_ν(β+1)[η] = ψ_ν(β)·η, so index 0 is the empty sum.
        assert_eq!(expanded("ψ_0(1)", 0).as_deref(), Some("0"));
        assert_eq!(expanded("ψ_0(1)", 1).as_deref(), Some("1"));
        assert_eq!(expanded("ψ_0(2)", 2).as_deref(), Some("ψ_0(1) + ψ_0(1)"));
        assert_eq!(expanded("ψ_0(ψ_0(1))", 2).as_deref(), Some("ψ_0(2)"));
        assert_eq!(expanded("ψ_0(1)+ψ_0(1)", 2).as_deref(), Some("ψ_0(1) + 2"));
    }

    #[test]
    fn expands_cardinal_arguments_with_rule_six() {
        // ψ_0(Ω) is ε₀. Rule 6 gives γ[0] = 1, γ[η+1] = ψ_0(γ[η]), so the
        // observations are ω, ω^ω, ω^(ω^ω), ...
        assert_eq!(expanded("ψ_0(ψ_1(0))", 0).as_deref(), Some("ψ_0(1)"));
        assert_eq!(expanded("ψ_0(ψ_1(0))", 1).as_deref(), Some("ψ_0(ψ_0(1))"));
        assert_eq!(expanded("ψ_0(ψ_1(0))", 2).as_deref(), Some("ψ_0(ψ_0(ψ_0(1)))"));
        // ψ_0(Ω+1) = ω^(ε₀+1); rule 4 multiplies ψ_0(Ω).
        assert_eq!(expanded("ψ_0(ψ_1(0)+1)", 2).as_deref(), Some("ψ_0(ψ_1(0)) + ψ_0(ψ_1(0))"));
        // ψ_0(Ω·2) = ω^(ε₀·2); ψ_0(Ω+1) is its first observation.
        assert_eq!(expanded("ψ_0(ψ_1(0)+ψ_1(0))", 0).as_deref(), Some("ψ_0(ψ_1(0) + 1)"));
        // ψ_0(ψ_1(ψ_1(0))) is ζ₀ = φ(2,0); its observations are ε-towers.
        assert_eq!(expanded("ψ_0(ψ_1(ψ_1(0)))", 0).as_deref(), Some("ψ_0(ψ_1(1))"));
        assert_eq!(expanded("ψ_0(ψ_1(ψ_1(0)))", 1).as_deref(), Some("ψ_0(ψ_1(ψ_0(ψ_1(1))))"));
        // ψ_1(1) = Ω·ω; rule 4 repeats ψ_1(0).
        assert_eq!(expanded("ψ_1(1)", 2).as_deref(), Some("ψ_1(0) + ψ_1(0)"));
        // ψ_1(Ω) = Ω²; rule 5 keeps the cardinal cofinality Ω, so there is no
        // ω-indexed sequence.
        assert!(expanded("ψ_1(ψ_1(0))", 2).is_none());
    }

    #[test]
    fn expands_the_limit_subscript() {
        // Rule 3: ψ_ω(0)[η] = ψ_η(0).
        assert_eq!(expanded("ψ_ω(0)", 0).as_deref(), Some("1"));
        assert_eq!(expanded("ψ_ω(0)", 2).as_deref(), Some("ψ_2(0)"));
        // Ω_ω is singular, so ψ_0(Ω_ω) expands through rule 5.
        assert_eq!(expanded("ψ_0(ψ_ω(0))", 2).as_deref(), Some("ψ_0(ψ_2(0))"));
        // Rule 4 applies at the limit subscript as well.
        assert_eq!(expanded("ψ_ω(1)", 2).as_deref(), Some("ψ_ω(0) + ψ_ω(0)"));
        // cof(ψ_ω(Ω)) = Ω, so no ω-indexed sequence exists.
        assert!(expanded("ψ_ω(ψ_1(0))", 2).is_none());
    }

    #[test]
    fn orders_the_limit_subscript_above_every_finite_index() {
        assert_eq!(term("ψ_3(0)").compare(&term("ψ_ω(0)")), Ordering::Less);
        assert_eq!(term("Ω_ω"), term("ψ_ω(0)"));
        assert_eq!(term("ψ_ω(0)").compare(&term("ψ_ω(1)")), Ordering::Less);
    }

    #[test]
    fn expansion_refuses_uncountable_cofinality() {
        assert!(expanded("ψ_0(1)+1", 2).is_none());
        assert!(expanded("0", 2).is_none());
        assert!(expanded("ψ_1(0)", 2).is_none());
        assert!(expanded("ψ_2(0)", 2).is_none());
    }

    #[test]
    fn finite_terms_compare_by_value() {
        assert_eq!(term("7").compare(&term("8")), Ordering::Less);
        assert_eq!(term("7").compare(&term("7")), Ordering::Equal);
        assert_eq!(term("ψ_0(0)").finite_value(), Some(1));
        assert_eq!(term("ψ_0(1)").finite_value(), None);
    }
}
