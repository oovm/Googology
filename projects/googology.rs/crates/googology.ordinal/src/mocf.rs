//! Madore's ψ function in the normal forms of the source definition.
//!
//! The source definition is `C(α) = ⋃_n C_n(α)` with base `{0, 1, ω, Ω}`
//! closed under addition, multiplication, exponentiation and `ξ ↦ ψ(ξ)` for
//! `ξ < α`, and `ψ(α) = min {β < Ω : β ∉ C(α)}`
//! (<https://neugierde.github.io/cantors-attic/Madore%27s_%CF%88_function>).
//!
//! Every ordinal below `ε_{Ω+1}` has a normal form that is a non-increasing sum
//! of additively principal terms. The principal terms of this build are `Ω`,
//! the powers `Ω^n` with finite `n ≥ 2`, the powers `ω^β`, and the collapsing
//! terms `ψ(β)`. The source's `Ω^β·γ` clause is not a separate constructor: it
//! is subsumed by the `ω^β` sums, which keeps every representation unique.
//!
//! The standard-form predicate is the source's own: sums are non-increasing,
//! `β < ω^β` holds for every `ω^β`, no `ω^β` is a positive finite multiple of
//! `Ω` (those are written `Ω^n`), and every `ψ(β)` satisfies `β ∈ C(β)`. The
//! last condition is decided syntactically: `β ∈ C(β)` holds exactly when every
//! ψ-argument occurring in `β` is below `β`, because the base of `C(β)`
//! contains `0, 1, ω, Ω` and the closure is under addition and exponentiation.
//!
//! Comparison is structural. `ψ` is strictly increasing on standard arguments:
//! for `β ∈ C(β)` and `α < β` with `α ∈ C(α)`, monotonicity gives `α ∈ C(β)`
//! and therefore `ψ(α) ∈ C(β)`; then `ψ(α) = ψ(β)` would force
//! `ψ(β) ∈ C(β)`. The remaining cross-kind comparisons reduce to
//! `ω^α < Ω^n ⟺ α < Ω·n` and `ω^α < Ω ⟺ α < Ω`.
//!
//! Fundamental sequences are the source's rules 1–8, 10 and 11, indexed by the
//! source's `η`. Rule 9 expands `ε_{Ω+1}`, which has no finite normal form in
//! this fragment and therefore never arises. A term of cofinality `Ω`, such as
//! `Ω` or `Ω^2`, has no ω-indexed sequence; it is reported as not applicable
//! unless rule 11 supplies an ordinal index below `Ω`. Engine registration and
//! bridges are separate rule versions.

/// Version of this notation ruleset.
pub const VERSION: &str = "1";

use std::cmp::Ordering;

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// Hard representation limit for finite materialization.
const FINITE_LIMIT: usize = 100_000;

/// One additively principal Madore term.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Principal {
    /// The first uncountable ordinal `Ω`.
    Omega,
    /// A finite power `Ω^n` with `n ≥ 2`.
    OmegaPower(u32),
    /// A power of `ω`, including `ω^0 = 1` and `ω^1 = ω`.
    OmegaExp(Box<Mocf>),
    /// A collapsing term `ψ(argument)`.
    Psi(Box<Mocf>),
}

/// A non-increasing sum of principal Madore terms.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Mocf {
    /// Principal terms in non-increasing order.
    pub terms: Vec<Principal>,
}

impl Mocf {
    /// Zero.
    pub fn zero() -> Self {
        Self::default()
    }

    /// One, represented as the principal `ω^0`.
    pub fn one() -> Self {
        Self::principal(Principal::OmegaExp(Box::new(Self::zero())))
    }

    /// The ordinal `ω`, represented as the principal `ω^1`.
    pub fn omega() -> Self {
        Self::principal(Principal::OmegaExp(Box::new(Self::one())))
    }

    /// Finite ordinal `value`, written as `value` copies of `ω^0`.
    pub fn finite(value: u64) -> Result<Self> {
        let count = usize::try_from(value)
            .ok()
            .filter(|count| *count <= FINITE_LIMIT)
            .ok_or_else(|| GogError::new(ErrorCode::MocfTooLarge, "the finite term is too large to materialize"))?;
        Ok(Self::normalized(vec![one_principal(); count]))
    }

    /// A term consisting of one principal.
    pub fn principal(principal: Principal) -> Self {
        Self { terms: vec![principal] }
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

    /// Returns the finite value when every principal term is `ω^0`.
    pub fn finite_value(&self) -> Option<u64> {
        if self.terms.iter().all(Principal::is_one) { u64::try_from(self.terms.len()).ok() } else { None }
    }

    /// Whether this is a nonzero limit ordinal.
    pub fn is_limit(&self) -> bool {
        self.terms.last().is_some_and(|principal| !principal.is_one())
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

    /// Compares two terms in ordinal order.
    ///
    /// The comparison is only meaningful for standard terms; the parser rejects
    /// every input outside that fragment before this method is reached.
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.terms.iter().zip(other.terms.iter()) {
            match compare_principal(left, right) {
                Ordering::Equal => {}
                order => return order,
            }
        }
        self.terms.len().cmp(&other.terms.len())
    }

    /// Whether this is a standard Madore normal form.
    pub fn is_standard(&self) -> bool {
        self.terms.windows(2).all(|window| compare_principal(&window[0], &window[1]) != Ordering::Less)
            && self.terms.iter().all(Principal::is_standard)
    }

    /// The finite term `Ω·height`, used as the ω-exponent of `Ω^height`.
    fn omega_multiple(height: u32) -> Self {
        Self { terms: vec![Principal::Omega; height as usize] }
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
    /// Whether this principal term is `ω^0`, which denotes one.
    pub fn is_one(&self) -> bool {
        matches!(self, Principal::OmegaExp(exp) if exp.is_zero())
    }

    /// Whether this principal is a standard term of its kind.
    pub fn is_standard(&self) -> bool {
        match self {
            Principal::Omega => true,
            Principal::OmegaPower(height) => *height >= 2,
            Principal::OmegaExp(exp) => {
                exp.is_standard() && !is_omega_multiple(exp) && compare_term_to_principal(exp, self) == Ordering::Less
            }
            Principal::Psi(argument) => argument.is_standard() && psi_arguments_below(argument, argument),
        }
    }

    /// Canonical text.
    pub fn display(&self) -> String {
        match self {
            Principal::Omega => "Ω".to_string(),
            Principal::OmegaPower(height) => format!("Ω^{height}"),
            Principal::OmegaExp(exp) => {
                if exp.is_zero() {
                    "1".to_string()
                } else if exp.is_one() {
                    "ω".to_string()
                } else {
                    format!("ω^({})", exp.display())
                }
            }
            Principal::Psi(argument) => format!("ψ({})", argument.display()),
        }
    }
}

fn one_principal() -> Principal {
    Principal::OmegaExp(Box::new(Mocf::zero()))
}

/// Whether `term` is a positive finite multiple of `Ω`, i.e. `Ω·n` for `n ≥ 1`.
///
/// Every such term is written with the `Ω^n` principal instead, so an `ω^β`
/// whose exponent is one of them is rejected to keep the normal form unique.
fn is_omega_multiple(term: &Mocf) -> bool {
    !term.terms.is_empty() && term.terms.iter().all(|principal| matches!(principal, Principal::Omega))
}

/// Whether every ψ-argument occurring anywhere in `term` is below `bound`.
///
/// This is the syntactic form of the source condition `term ∈ C(term)`; the
/// caller passes the same term as `bound`.
fn psi_arguments_below(term: &Mocf, bound: &Mocf) -> bool {
    term.terms.iter().all(|principal| match principal {
        Principal::Psi(argument) => argument.compare(bound) == Ordering::Less && psi_arguments_below(argument, bound),
        Principal::OmegaExp(exp) => psi_arguments_below(exp, bound),
        Principal::Omega | Principal::OmegaPower(_) => true,
    })
}

fn compare_term_to_principal(term: &Mocf, principal: &Principal) -> Ordering {
    let Some(first) = term.terms.first() else {
        return Ordering::Less;
    };
    match compare_principal(first, principal) {
        Ordering::Equal if term.terms.len() == 1 => Ordering::Equal,
        Ordering::Equal => Ordering::Greater,
        order => order,
    }
}

fn compare_principal_to_term(principal: &Principal, term: &Mocf) -> Ordering {
    let Some(first) = term.terms.first() else {
        return Ordering::Greater;
    };
    match compare_principal(principal, first) {
        Ordering::Equal if term.terms.len() == 1 => Ordering::Equal,
        Ordering::Equal => Ordering::Less,
        order => order,
    }
}

/// Compares two additively principal terms.
///
/// Both `Ω^β·γ` and `ω^δ` are powers of `ω`, so a cross-kind comparison can
/// replace the principal by its ω-exponent. The only non-trivial case is
/// `ω^α` against an `Ω` power: `Ω^β = ω^(Ω·β)`, which reduces the question to
/// comparing `α` with the term `Ω·β`.
fn compare_principal(left: &Principal, right: &Principal) -> Ordering {
    match (left, right) {
        (Principal::Omega, Principal::Omega) => Ordering::Equal,
        (Principal::Omega, Principal::OmegaPower(_)) => Ordering::Less,
        (Principal::Omega, Principal::OmegaExp(exp)) => compare_term_to_principal(exp, &Principal::Omega).reverse(),
        (Principal::Omega, Principal::Psi(_)) => Ordering::Greater,
        (Principal::OmegaPower(_), Principal::Omega) => Ordering::Greater,
        (Principal::OmegaPower(left_height), Principal::OmegaPower(right_height)) => left_height.cmp(right_height),
        (Principal::OmegaPower(height), Principal::OmegaExp(exp)) => Mocf::omega_multiple(*height).compare(exp),
        (Principal::OmegaPower(_), Principal::Psi(_)) => Ordering::Greater,
        (Principal::OmegaExp(exp), Principal::Omega) => compare_term_to_principal(exp, &Principal::Omega),
        (Principal::OmegaExp(exp), Principal::OmegaPower(height)) => exp.compare(&Mocf::omega_multiple(*height)),
        (Principal::OmegaExp(left_exp), Principal::OmegaExp(right_exp)) => left_exp.compare(right_exp),
        (Principal::OmegaExp(exp), Principal::Psi(_)) => compare_term_to_principal(exp, right),
        (Principal::Psi(_), Principal::Omega) => Ordering::Less,
        (Principal::Psi(_), Principal::OmegaPower(_)) => Ordering::Less,
        (Principal::Psi(_), Principal::OmegaExp(exp)) => compare_principal_to_term(left, exp),
        (Principal::Psi(left_arg), Principal::Psi(right_arg)) => left_arg.compare(right_arg),
    }
}

/// Parses a Madore ψ normal form in the declared fragment.
///
/// Accepted surface forms are `0`, decimal numerals, `+`, `ω^α`, `Ω`,
/// `Ω^n` with finite `n`, and `ψ(α)`, in both Unicode and ASCII spellings.
pub fn parse(input: &str) -> std::result::Result<Mocf, MocfParseError> {
    if input.trim().is_empty() {
        return Err(MocfParseError::Empty);
    }
    let mut parser = Parser::new(input);
    let term = parser.parse_sum()?;
    parser.skip_space();
    if parser.peek().is_some() {
        return Err(parser.fail("`+` or the end of the term"));
    }
    if !term.is_standard() {
        return Err(MocfParseError::NonStandard { term: term.display() });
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

    fn fail(&self, expected: impl Into<String>) -> MocfParseError {
        MocfParseError::InvalidTerm {
            position: if self.pos >= self.chars.len() { self.chars.len() } else { self.pos + 1 },
            expected: expected.into(),
            found: self.peek().map(String::from),
        }
    }

    fn expect(&mut self, expected: char) -> std::result::Result<(), MocfParseError> {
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
        self.skip_space();
        let start = self.pos;
        while self.peek().is_some_and(|value| value.is_ascii_digit()) {
            self.pos += 1;
        }
        if start == self.pos {
            return None;
        }
        self.chars[start..self.pos].iter().collect::<String>().parse().ok()
    }

    fn number(&mut self) -> std::result::Result<Mocf, MocfParseError> {
        self.skip_space();
        let value = self.digits().ok_or_else(|| self.fail("a decimal finite term"))?;
        Ok(Mocf::finite(value)?)
    }

    fn parse_sum(&mut self) -> std::result::Result<Mocf, MocfParseError> {
        let mut terms = self.parse_atom()?.terms;
        while self.eat('+') {
            terms.extend(self.parse_atom()?.terms);
        }
        Ok(Mocf::normalized(terms))
    }

    fn parse_atom(&mut self) -> std::result::Result<Mocf, MocfParseError> {
        self.skip_space();
        match self.peek() {
            Some('(') => {
                self.pos += 1;
                let value = self.parse_sum()?;
                self.expect(')')?;
                Ok(value)
            }
            Some(value) if value.is_ascii_digit() => self.number(),
            Some('ω') => {
                self.pos += 1;
                self.parse_omega_tail()
            }
            Some('Ω') => {
                self.pos += 1;
                self.parse_capital_omega_tail()
            }
            Some('ψ') => {
                self.pos += 1;
                self.parse_psi_tail()
            }
            Some(value) if value.is_ascii_alphabetic() => {
                let word = self.word();
                match word.as_str() {
                    "Omega" | "OMEGA" => self.parse_capital_omega_tail(),
                    "psi" | "Psi" | "PSI" => self.parse_psi_tail(),
                    _ if word.eq_ignore_ascii_case("omega") => self.parse_omega_tail(),
                    _ => Err(self.fail(format!("`omega`, `Omega` or `psi`; found `{word}`"))),
                }
            }
            Some(value) => Err(self.fail(format!("a term instead of `{value}`"))),
            None => Err(self.fail("a term")),
        }
    }

    /// Tail after `ω`: an optional exponent.
    fn parse_omega_tail(&mut self) -> std::result::Result<Mocf, MocfParseError> {
        if !self.eat('^') {
            return Ok(Mocf::omega());
        }
        let exp = self.parse_atom()?;
        Ok(Mocf::principal(Principal::OmegaExp(Box::new(exp))))
    }

    /// Tail after `Ω`: the fragment only allows a finite height.
    fn parse_capital_omega_tail(&mut self) -> std::result::Result<Mocf, MocfParseError> {
        if !self.eat('^') {
            return Ok(Mocf::principal(Principal::Omega));
        }
        let height = self.digits().ok_or_else(|| {
            GogError::new(
                ErrorCode::MocfOutOfDomain,
                "an Ω-power in this fragment has a finite exponent; write larger exponents through ω^(...)",
            )
        })?;
        if height == 0 {
            return Ok(Mocf::one());
        }
        if height == 1 {
            return Ok(Mocf::principal(Principal::Omega));
        }
        let height = u32::try_from(height)
            .ok()
            .filter(|height| *height as usize <= FINITE_LIMIT)
            .ok_or_else(|| GogError::new(ErrorCode::MocfTooLarge, "the Ω-power height is too large to materialize"))?;
        Ok(Mocf::principal(Principal::OmegaPower(height)))
    }

    fn parse_psi_tail(&mut self) -> std::result::Result<Mocf, MocfParseError> {
        self.expect('(')?;
        let argument = self.parse_sum()?;
        self.expect(')')?;
        Ok(Mocf::principal(Principal::Psi(Box::new(argument))))
    }
}

/// Result of one fundamental-sequence observation.
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// The rule produced a strictly smaller term.
    Expanded(Mocf),
    /// The rule does not apply at this term.
    NotApplicable(Reason),
}

/// Failure while parsing a Madore normal-form expression.
///
/// Every variant owns its stable wire code and structured parameters; the
/// transitional [`GogError`] wrapper is produced at the boundary only.
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "mocf")]
pub enum MocfParseError {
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

impl MocfParseError {
    /// Legacy code carried by the transitional [`GogError`] boundary.
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::InvalidTerm { .. } => ErrorCode::MocfInvalidTerm,
            Self::NonStandard { .. } => ErrorCode::MocfNonStandard,
            Self::Other(inner) => inner.code,
        }
    }
}

impl From<MocfParseError> for GogError {
    fn from(error: MocfParseError) -> Self {
        if let MocfParseError::Other(inner) = error {
            return inner;
        }
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

impl From<GogError> for MocfParseError {
    fn from(error: GogError) -> Self {
        Self::Other(error)
    }
}

/// Cofinality class of a standard term below `ε_{Ω+1}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Cof {
    /// The zero ordinal.
    Zero,
    /// A successor ordinal.
    One,
    /// A limit ordinal of countable cofinality `ω`.
    Natural,
    /// A limit ordinal of cofinality `Ω`.
    Omega,
}

/// Cofinality of a standard term.
///
/// A sum keeps the cofinality of its last principal, a `ψ` term is always
/// countable (rules 4, 5, 10 and 11), and `ω^β` has cofinality `ω` when `β` is
/// a successor and `cof(β)` otherwise.
fn cofinality(term: &Mocf) -> Cof {
    let Some(principal) = term.terms.last() else {
        return Cof::Zero;
    };
    match principal {
        Principal::OmegaExp(exponent) => {
            if exponent.is_zero() {
                Cof::One
            } else if exponent.predecessor().is_some() {
                Cof::Natural
            } else {
                cofinality(exponent)
            }
        }
        Principal::Psi(_) => Cof::Natural,
        Principal::Omega | Principal::OmegaPower(_) => Cof::Omega,
    }
}

fn not_applicable(message: impl Into<String>) -> FsOutcome {
    FsOutcome::NotApplicable(Reason::new("rule/not-applicable", message))
}

/// Ordinal addition of two standard terms.
///
/// The sum keeps the left terms that are at least the leading term of the right
/// side and then appends the right side, exactly as in a normal-form sum.
fn add(left: &Mocf, right: &Mocf) -> Mocf {
    if right.is_zero() {
        return left.clone();
    }
    if left.is_zero() {
        return right.clone();
    }
    let leading = &right.terms[0];
    let mut terms: Vec<Principal> =
        left.terms.iter().take_while(|principal| compare_principal(principal, leading) != Ordering::Less).cloned().collect();
    terms.extend(right.terms.iter().cloned());
    Mocf { terms }
}

/// Whether `term` is left-divisible by `Ω`, i.e. of the form `Ω·γ`.
///
/// Every principal below `Ω` is `ω^β` with `β < Ω`; such a term cannot be a
/// multiple of `Ω`. Conversely, a nonzero sum whose principals are all at least
/// `Ω` is a multiple of `Ω`, because `Ω·(γ₁+γ₂)=Ω·γ₁+Ω·γ₂`.
fn is_divisible_by_omega(term: &Mocf) -> bool {
    !term.terms.is_empty()
        && term.terms.iter().all(|principal| compare_principal(principal, &Principal::Omega) != Ordering::Less)
}

/// The ω-exponent of an additively principal term, so that `principal = ω^exp`.
fn omega_exponent(principal: &Principal) -> Mocf {
    match principal {
        Principal::Omega => Mocf::principal(Principal::Omega),
        Principal::OmegaPower(height) => Mocf::omega_multiple(*height),
        Principal::OmegaExp(exponent) => (**exponent).clone(),
        Principal::Psi(_) => Mocf::principal(principal.clone()),
    }
}

/// Builds `ω^exponent` in the normal form of this fragment.
///
/// `ω^0 = 1` and `ω^(Ω·n) = Ω^n`; every other exponent is a principal `ω^β`.
fn omega_to(exponent: &Mocf) -> Result<Mocf> {
    if exponent.is_zero() {
        return Ok(Mocf::one());
    }
    if is_omega_multiple(exponent) {
        let height = u32::try_from(exponent.terms.len())
            .map_err(|_| GogError::new(ErrorCode::MocfTooLarge, "the Ω-power height is too large to materialize"))?;
        return Ok(if height == 1 {
            Mocf::principal(Principal::Omega)
        } else {
            Mocf::principal(Principal::OmegaPower(height))
        });
    }
    Ok(Mocf::principal(Principal::OmegaExp(Box::new(exponent.clone()))))
}

/// Builds `Ω^exponent` in the normal form of this fragment.
///
/// `Ω^0 = 1`, `Ω^1 = Ω`, `Ω^n` is a finite power, and `Ω^β = ω^(Ω·β)` for every
/// other exponent.
fn omega_power(exponent: &Mocf) -> Result<Mocf> {
    if exponent.is_zero() {
        return Ok(Mocf::one());
    }
    if let Some(value) = exponent.finite_value() {
        if value == 1 {
            return Ok(Mocf::principal(Principal::Omega));
        }
        let height = u32::try_from(value)
            .ok()
            .filter(|height| *height as usize <= FINITE_LIMIT)
            .ok_or_else(|| GogError::new(ErrorCode::MocfTooLarge, "the Ω-power height is too large to materialize"))?;
        return Ok(Mocf::principal(Principal::OmegaPower(height)));
    }
    Ok(Mocf::principal(Principal::OmegaExp(Box::new(mul_omega(exponent)?))))
}

/// Left multiplication by `Ω`.
///
/// `Ω·ω^β = ω^(Ω+β)`, and the sum is distributed term by term.
fn mul_omega(term: &Mocf) -> Result<Mocf> {
    let omega = Mocf::principal(Principal::Omega);
    let mut result = Mocf::zero();
    for principal in &term.terms {
        let exponent = add(&omega, &omega_exponent(principal));
        result = add(&result, &omega_to(&exponent)?);
    }
    Ok(result)
}

/// Left multiplication by an additively principal term.
///
/// `ω^a·ω^b = ω^(a+b)`; the right term is distributed over its principals.
fn mul_by_principal(left: &Mocf, right: &Mocf) -> Result<Mocf> {
    let Some(left_principal) = left.terms.first() else {
        return Ok(Mocf::zero());
    };
    let left_exponent = omega_exponent(left_principal);
    let mut result = Mocf::zero();
    for principal in &right.terms {
        let exponent = add(&left_exponent, &omega_exponent(principal));
        result = add(&result, &omega_to(&exponent)?);
    }
    Ok(result)
}

/// The left quotients `γ` with `principal = Ω·γ` for a principal at least `Ω`.
fn omega_quotient_of_principal(principal: &Principal) -> Result<Mocf> {
    match principal {
        Principal::Omega => Ok(Mocf::one()),
        Principal::OmegaPower(height) => omega_power(&Mocf::finite(u64::from(height.saturating_sub(1)))?),
        Principal::OmegaExp(exponent) => omega_to(&subtract_omega_left(exponent)),
        Principal::Psi(_) => Err(GogError::new(ErrorCode::MocfNonStandard, "a ψ term is not divisible by Ω")),
    }
}

/// The `β` with `Ω·β = term`, for a term left-divisible by `Ω`.
fn quotient_by_omega(term: &Mocf) -> Result<Mocf> {
    let mut quotient = Mocf::zero();
    for principal in &term.terms {
        quotient = add(&quotient, &omega_quotient_of_principal(principal)?);
    }
    Ok(quotient)
}

/// The unique `β` with `Ω+β = term`, for a term at least `Ω`.
///
/// If the leading principal is above `Ω`, adding `Ω` on the left is absorbed:
/// `Ω+term = term`. Otherwise one leading `Ω` is removed.
fn subtract_omega_left(term: &Mocf) -> Mocf {
    match term.terms.split_first() {
        Some((Principal::Omega, rest)) => Mocf { terms: rest.to_vec() },
        _ => term.clone(),
    }
}

/// Repeats one principal `count` times, as in rule 3's `ω^γ·n`.
fn repeat_principal(base: &Mocf, count: u64) -> Result<FsOutcome> {
    let count = usize::try_from(count)
        .ok()
        .filter(|count| *count <= FINITE_LIMIT)
        .ok_or_else(|| GogError::new(ErrorCode::MocfTooLarge, "the finite coefficient is too large to materialize"))?;
    let Some(principal) = base.terms.first() else {
        return Ok(FsOutcome::Expanded(Mocf::zero()));
    };
    Ok(FsOutcome::Expanded(Mocf { terms: vec![principal.clone(); count] }))
}

/// Iterates `x ↦ ω^x` from `start`, used by rules 4 and 5.
fn iterate_omega_power(start: Mocf, index: u64, budget: &mut Budget) -> Result<FsOutcome> {
    let mut value = start;
    for _ in 0..index {
        budget.spend(1)?;
        value = omega_to(&value)?;
    }
    Ok(FsOutcome::Expanded(value))
}

/// Expands a limit term at the source's observation index `η`.
pub fn expand(term: &Mocf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let Some(last) = term.terms.last() else {
        return Ok(not_applicable("zero has no fundamental sequence at observation index"));
    };
    if last.is_one() {
        return Ok(not_applicable("a successor ordinal has no fundamental sequence at observation index"));
    }
    match cofinality(term) {
        Cof::Omega => Ok(not_applicable("the term has uncountable cofinality Ω, so it has no ω-indexed fundamental sequence")),
        Cof::One => Ok(not_applicable("a successor ordinal has no fundamental sequence at observation index")),
        Cof::Zero => Ok(not_applicable("zero has no fundamental sequence at observation index")),
        Cof::Natural => {
            let prefix = &term.terms[..term.terms.len() - 1];
            match expand_principal(last, index, budget, trace)? {
                FsOutcome::Expanded(expanded) => {
                    let result = add(&Mocf { terms: prefix.to_vec() }, &expanded);
                    finish_expansion(term, &index.to_string(), result, trace)
                }
                FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
            }
        }
    }
}

/// Expands a term at an ordinal index below its cofinality.
///
/// Rule 11 reads `ψ(β[α[n]])`, so it needs `β[γ]` for ordinals `γ` below `Ω`.
/// Rules 1, 6, 7 and 8 define those observations for terms of cofinality `Ω`.
fn expand_indexed(term: &Mocf, index: &Mocf, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let Some(last) = term.terms.last() else {
        return Ok(not_applicable("zero has no fundamental sequence at observation index"));
    };
    if last.is_one() {
        if index.is_zero() {
            let prefix = &term.terms[..term.terms.len() - 1];
            return Ok(FsOutcome::Expanded(Mocf { terms: prefix.to_vec() }));
        }
        return Ok(not_applicable("cofinality one admits only index 0"));
    }
    match cofinality(term) {
        Cof::Natural => match index.finite_value() {
            Some(value) => expand(term, value, budget, trace),
            None => Ok(not_applicable("a term of countable cofinality only admits a finite observation index")),
        },
        Cof::Omega => {
            let prefix = &term.terms[..term.terms.len() - 1];
            match expand_principal_indexed(last, index, budget, trace)? {
                FsOutcome::Expanded(expanded) => {
                    let result = add(&Mocf { terms: prefix.to_vec() }, &expanded);
                    finish_expansion(term, &index.display(), result, trace)
                }
                FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
            }
        }
        Cof::One | Cof::Zero => Ok(not_applicable("this term has no fundamental sequence at the given index")),
    }
}

/// Expands one principal at a natural index.
fn expand_principal(
    principal: &Principal,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<FsOutcome> {
    match principal {
        Principal::Omega | Principal::OmegaPower(_) => {
            Ok(not_applicable("the term has uncountable cofinality Ω, so it has no ω-indexed fundamental sequence"))
        }
        Principal::OmegaExp(exponent) => expand_omega_exp(exponent, index, budget, trace),
        Principal::Psi(argument) => expand_psi(argument, index, budget, trace),
    }
}

/// Rules 2, 3 and 8 for a principal `ω^β`.
fn expand_omega_exp(exponent: &Mocf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    if exponent.is_zero() {
        return Ok(not_applicable("a successor ordinal has no fundamental sequence at observation index"));
    }
    if let Some(predecessor) = exponent.predecessor() {
        // Rule 3: (ω^(γ+1))[n] = ω^γ·n.
        return repeat_principal(&omega_to(&predecessor)?, index);
    }
    if !is_divisible_by_omega(exponent) {
        // Rule 2: (ω^β)[n] = ω^(β[n]) for a countable limit β.
        return match expand(exponent, index, budget, trace)? {
            FsOutcome::Expanded(value) => Ok(FsOutcome::Expanded(omega_to(&value)?)),
            FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
        };
    }
    // ω^(Ω·β) = Ω^β; rule 8 applies when β is a limit of countable cofinality.
    let quotient = quotient_by_omega(exponent)?;
    if quotient.is_one() || quotient.predecessor().is_some() {
        return Ok(not_applicable("the term has uncountable cofinality Ω, so it has no ω-indexed fundamental sequence"));
    }
    match cofinality(&quotient) {
        Cof::Natural => match expand(&quotient, index, budget, trace)? {
            FsOutcome::Expanded(value) => Ok(FsOutcome::Expanded(omega_power(&value)?)),
            FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
        },
        _ => Ok(not_applicable("the term has uncountable cofinality Ω, so it has no ω-indexed fundamental sequence")),
    }
}

/// Rules 4, 5, 10 and 11 for a principal `ψ(β)`.
fn expand_psi(argument: &Mocf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    if argument.is_zero() {
        // Rule 4: ψ(0)[0] = 1 and ψ(0)[n+1] = ω^(ψ(0)[n]).
        return iterate_omega_power(Mocf::one(), index, budget);
    }
    if let Some(predecessor) = argument.predecessor() {
        // Rule 5: ψ(β+1)[0] = ψ(β)+1 and ψ(β+1)[n+1] = ω^(ψ(β+1)[n]).
        let start = add(&Mocf::principal(Principal::Psi(Box::new(predecessor))), &Mocf::one());
        return iterate_omega_power(start, index, budget);
    }
    match cofinality(argument) {
        Cof::Natural => match expand(argument, index, budget, trace)? {
            // Rule 10: ψ(β)[n] = ψ(β[n]).
            FsOutcome::Expanded(value) => Ok(FsOutcome::Expanded(Mocf::principal(Principal::Psi(Box::new(value))))),
            FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
        },
        Cof::Omega => {
            // Rule 11: ψ(β)[0] = 1 and ψ(β)[n+1] = ψ(β[ψ(β)[n]]).
            let mut value = Mocf::one();
            for _ in 0..index {
                budget.spend(1)?;
                value = match expand_indexed(argument, &value, budget, trace)? {
                    FsOutcome::Expanded(next) => Mocf::principal(Principal::Psi(Box::new(next))),
                    FsOutcome::NotApplicable(reason) => return Ok(FsOutcome::NotApplicable(reason)),
                };
            }
            Ok(FsOutcome::Expanded(value))
        }
        _ => Ok(not_applicable("the ψ argument has no fundamental sequence at this index")),
    }
}

/// Expands one principal at an ordinal index below `Ω`, using rules 7 and 8.
fn expand_principal_indexed(
    principal: &Principal,
    index: &Mocf,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<FsOutcome> {
    match principal {
        // Rule 7 with β = 0: Ω[η] = η.
        Principal::Omega => Ok(FsOutcome::Expanded(index.clone())),
        // Rule 7: Ω^(k)[η] = Ω^(k-1)·η.
        Principal::OmegaPower(height) => {
            let base = omega_power(&Mocf::finite(u64::from(height.saturating_sub(1)))?)?;
            Ok(FsOutcome::Expanded(mul_by_principal(&base, index)?))
        }
        Principal::OmegaExp(exponent) => {
            if !is_divisible_by_omega(exponent) {
                return Ok(not_applicable("the term has countable cofinality, so it has no Ω-indexed fundamental sequence"));
            }
            let quotient = quotient_by_omega(exponent)?;
            if quotient.is_one() {
                return Ok(FsOutcome::Expanded(index.clone()));
            }
            if let Some(predecessor) = quotient.predecessor() {
                // Rule 7: Ω^((γ+1))[η] = Ω^γ·η.
                let base = omega_power(&predecessor)?;
                return Ok(FsOutcome::Expanded(mul_by_principal(&base, index)?));
            }
            match cofinality(&quotient) {
                // Rule 8: Ω^β[η] = Ω^(β[η]) for a limit β of cofinality Ω.
                Cof::Omega => match expand_indexed(&quotient, index, budget, trace)? {
                    FsOutcome::Expanded(value) => Ok(FsOutcome::Expanded(omega_power(&value)?)),
                    FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
                },
                _ => Ok(not_applicable("the term has countable cofinality, so it has no Ω-indexed fundamental sequence")),
            }
        }
        Principal::Psi(_) => Ok(not_applicable("ψ has countable cofinality, so it has no Ω-indexed fundamental sequence")),
    }
}

/// Records one observation after checking that it stays in the fragment.
fn finish_expansion(term: &Mocf, index: &str, result: Mocf, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    if !result.is_standard() {
        return Ok(not_applicable("the constructed observation lies outside the standard fragment"));
    }
    trace.push(ReasoningStep::new(
        "mocf/fundamental-sequence@1",
        StepKind::Expand,
        serde_json::json!({
            "from": term.display(),
            "index": index.to_string(),
            "to": result.display(),
        }),
    ));
    Ok(FsOutcome::Expanded(result))
}

#[cfg(test)]
mod tests {
    use googology_types::diagnostic::Diagnostic;

    use super::*;

    #[test]
    fn parse_failures_own_their_codes_and_parameters() {
        let empty = parse("  ").unwrap_err();
        assert_eq!(Diagnostic::code(&empty), "input/empty");

        let unterminated = parse("ψ(0").unwrap_err();
        assert_eq!(Diagnostic::code(&unterminated), "mocf/invalid-term");
        assert_eq!(Diagnostic::params(&unterminated)["expected"], "`)`");
        assert_eq!(Diagnostic::params(&unterminated)["position"], 3);
        assert_eq!(Diagnostic::params(&unterminated)["found"], serde_json::Value::Null);

        let non_standard = parse("ω^(Ω+Ω)").unwrap_err();
        assert_eq!(Diagnostic::code(&non_standard), "mocf/non-standard-term");
        assert_eq!(Diagnostic::params(&non_standard)["term"], "ω^(Ω + Ω)");

        let out_of_domain = parse("Ω^ω").unwrap_err();
        assert_eq!(Diagnostic::code(&out_of_domain), "mocf/out-of-domain");

        assert_eq!(GogError::from(empty).code, ErrorCode::InputEmpty);
        assert_eq!(GogError::from(non_standard).code, ErrorCode::MocfNonStandard);
    }

    fn term(text: &str) -> Mocf {
        parse(text).unwrap()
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
    fn parses_and_displays_canonical_forms() {
        for text in [
            "0",
            "1",
            "42",
            "ω",
            "ω^2",
            "ω^(ω)",
            "ω^(ω^2)",
            "ω^(Ω+1)",
            "Ω",
            "Ω^2",
            "Ω^3",
            "ψ(0)",
            "ψ(1)",
            "ψ(ω)",
            "ψ(Ω)",
            "ψ(Ω+1)",
            "ψ(Ω+Ω)",
            "ψ(ω^(Ω+1))",
            "ψ(ω^(Ω+1)) + Ω^2 + ω + 2",
            "Omega^3 + psi(Omega+1)",
        ] {
            let parsed = term(text);
            let printed = parsed.display();
            let reparsed = term(&printed);
            assert_eq!(parsed, reparsed, "round trip failed for {text} -> {printed}");
        }
    }

    #[test]
    fn normalizes_unordered_summands() {
        let value = term("1 + ψ(Ω) + ω + 1");
        assert_eq!(value.display(), "ψ(Ω) + ω + 2");
        assert_eq!(term("ω + Ω + ω"), term("Ω + ω + ω"));
    }

    #[test]
    fn orders_the_source_value_chain() {
        let chain = [
            "0",
            "1",
            "2",
            "ω",
            "ω^2",
            "ω^(ω)",
            "ω^(ω^2)",
            "ψ(0)",
            "ψ(1)",
            "ψ(ω)",
            "ψ(Ω)",
            "ψ(Ω^2)",
            "ψ(Ω^3)",
            "Ω",
            "Ω^2",
            "Ω^3",
            "Ω^4",
        ];
        for window in chain.windows(2) {
            let left = term(window[0]);
            let right = term(window[1]);
            assert_eq!(left.compare(&right), Ordering::Less, "{} should be below {}", window[0], window[1]);
        }
    }

    #[test]
    fn keeps_omega_powers_and_their_scaled_forms_unique() {
        assert_eq!(term("Ω^0"), term("1"));
        assert_eq!(term("Ω^1"), term("Ω"));
        assert_eq!(term("Ω^2").display(), "Ω^2");
        // Ω^2 is ω^(Ω·2); the exponent Ω+Ω is a finite multiple of Ω and is
        // therefore rejected instead of creating a second representation.
        assert_eq!(GogError::from(parse("ω^(Ω+Ω)").unwrap_err()).code, ErrorCode::MocfNonStandard);
        // ω^(Ω+1) = Ω·ω is not a multiple of Ω and stays a normal form.
        assert_eq!(term("ω^(Ω+1)").compare(&term("Ω")), Ordering::Greater);
        assert_eq!(term("ω^(Ω+1)").compare(&term("Ω^2")), Ordering::Less);
    }

    #[test]
    fn rejects_non_standard_terms() {
        // ω^Ω = Ω, so the exponent is not below the term.
        assert_eq!(GogError::from(parse("ω^Ω").unwrap_err()).code, ErrorCode::MocfNonStandard);
        // ψ(ζ₀) = ζ₀, but ψ(ζ₀) requires ζ₀ ∈ C(ζ₀), which fails.
        assert_eq!(GogError::from(parse("ψ(ψ(Ω))").unwrap_err()).code, ErrorCode::MocfNonStandard);
        assert_eq!(GogError::from(parse("ψ(ψ(Ω)+1)").unwrap_err()).code, ErrorCode::MocfNonStandard);
        // ψ(0) = ε₀ is a fixed point of ω^, so ω^(ψ(0)) is not a normal form.
        assert_eq!(GogError::from(parse("ω^(ψ(0))").unwrap_err()).code, ErrorCode::MocfNonStandard);
    }

    #[test]
    fn compares_cross_kind_principals() {
        assert_eq!(term("ψ(Ω)").compare(&term("Ω")), Ordering::Less);
        assert_eq!(term("Ω^2").compare(&term("ψ(Ω^2)")), Ordering::Greater);
        assert_eq!(term("ω^(ω^2)").compare(&term("Ω")), Ordering::Less);
        assert_eq!(term("ψ(Ω)").compare(&term("ψ(Ω+1)")), Ordering::Less);
        assert_eq!(term("ψ(Ω+1)").compare(&term("Ω")), Ordering::Less);
    }

    #[test]
    fn finite_terms_compare_by_value() {
        assert_eq!(term("7").compare(&term("8")), Ordering::Less);
        assert_eq!(term("7").finite_value(), Some(7));
        assert_eq!(term("ω").finite_value(), None);
        assert_eq!(term("0").finite_value(), Some(0));
        assert_eq!(term("3").predecessor().map(|value| value.display()).as_deref(), Some("2"));
        assert!(term("ω").is_limit());
        assert!(!term("ω+1").is_limit());
    }

    #[test]
    fn supports_ascii_spellings_and_reports_malformed_input() {
        assert_eq!(term("Omega + 1"), term("Ω + 1"));
        assert_eq!(term("psi(Omega+1)"), term("ψ(Ω+1)"));
        assert_eq!(term("omega^2"), term("ω^2"));
        assert_eq!(GogError::from(parse("").unwrap_err()).code, ErrorCode::InputEmpty);
        assert_eq!(GogError::from(parse("ω^").unwrap_err()).code, ErrorCode::MocfInvalidTerm);
        assert_eq!(GogError::from(parse("Ω^ω").unwrap_err()).code, ErrorCode::MocfOutOfDomain);
    }

    #[test]
    fn builds_omega_powers_and_quotients() {
        assert_eq!(omega_to(&Mocf::omega_multiple(1)).unwrap().display(), "Ω");
        assert_eq!(omega_to(&Mocf::omega_multiple(2)).unwrap().display(), "Ω^2");
        assert_eq!(omega_to(&term("ω")).unwrap().display(), "ω^(ω)");
        assert_eq!(omega_power(&term("2")).unwrap().display(), "Ω^2");
        assert_eq!(omega_power(&term("ω")).unwrap().display(), "ω^(ω^(Ω + 1))");
        assert_eq!(mul_omega(&Mocf::omega_multiple(2)).unwrap().display(), "Ω^2 + Ω^2");
        assert_eq!(quotient_by_omega(&Mocf::omega_multiple(3)).unwrap().display(), "3");
        assert_eq!(quotient_by_omega(&term("Ω^2")).unwrap().display(), "Ω");
        assert!(is_divisible_by_omega(&Mocf::omega_multiple(2)));
        assert!(!is_divisible_by_omega(&term("ω")));
    }

    #[test]
    fn adds_ordinals_with_normal_form_absorption() {
        assert_eq!(add(&term("ω"), &term("Ω")).display(), "Ω");
        assert_eq!(add(&term("Ω"), &term("ω")).display(), "Ω + ω");
        assert_eq!(add(&term("Ω + ω"), &term("Ω")).display(), "Ω + Ω");
    }

    #[test]
    fn expands_omega_powers_by_rules_two_and_three() {
        // Rule 3: (ω^2)[n] = ω·n.
        assert_eq!(expanded("ω^2", 0).as_deref(), Some("0"));
        assert_eq!(expanded("ω^2", 2).as_deref(), Some("ω + ω"));
        // Rule 2: (ω^ω)[n] = ω^(ω[n]) and ω[n] = n.
        assert_eq!(expanded("ω^(ω)", 2).as_deref(), Some("ω^(2)"));
        // Rule 3 at the exponent Ω+1 gives Ω·n.
        assert_eq!(expanded("ω^(Ω+1)", 2).as_deref(), Some("Ω + Ω"));
        // Rule 8: Ω^ω[n] = Ω^(ω[n]) = Ω^n.
        assert_eq!(expanded("ω^(ω^(Ω+1))", 2).as_deref(), Some("Ω^2"));
    }

    #[test]
    fn expands_psi_by_rules_four_five_ten_and_eleven() {
        // Rule 4.
        assert_eq!(expanded("ψ(0)", 0).as_deref(), Some("1"));
        assert_eq!(expanded("ψ(0)", 1).as_deref(), Some("ω"));
        assert_eq!(expanded("ψ(0)", 2).as_deref(), Some("ω^(ω)"));
        // Rule 5.
        assert_eq!(expanded("ψ(1)", 0).as_deref(), Some("ψ(0) + 1"));
        assert_eq!(expanded("ψ(1)", 1).as_deref(), Some("ω^(ψ(0) + 1)"));
        // Rule 10.
        assert_eq!(expanded("ψ(ω)", 2).as_deref(), Some("ψ(2)"));
        // Rule 11; Ω[η] = η.
        assert_eq!(expanded("ψ(Ω)", 0).as_deref(), Some("1"));
        assert_eq!(expanded("ψ(Ω)", 1).as_deref(), Some("ψ(1)"));
        assert_eq!(expanded("ψ(Ω)", 2).as_deref(), Some("ψ(ψ(1))"));
        // Rule 11 with an argument expanded by rule 7: Ω^2[η] = Ω·η.
        assert_eq!(expanded("ψ(Ω^2)", 1).as_deref(), Some("ψ(Ω)"));
    }

    #[test]
    fn rejects_terms_of_uncountable_cofinality() {
        assert!(expanded("Ω", 3).is_none());
        assert!(expanded("Ω^2", 3).is_none());
        // ω^(Ω^2) = Ω^Ω has cofinality Ω.
        assert!(expanded("ω^(Ω^2)", 3).is_none());
        // Rule 11 can still expand an argument of cofinality Ω.
        assert_eq!(expanded("ψ(ω^(Ω^2))", 1).as_deref(), Some("ψ(Ω)"));
        assert!(expanded("ω + 1", 0).is_none());
        // A sum keeps the cofinality of its last principal.
        assert_eq!(expanded("Ω^2 + ω", 3).as_deref(), Some("Ω^2 + 3"));
    }

    #[test]
    fn observations_stay_in_the_standard_fragment() {
        for (text, index) in [("ψ(Ω)", 2), ("ψ(Ω^2)", 1), ("ω^(ω^(Ω+1))", 2), ("ψ(ω^(Ω^2))", 1), ("Ω^2 + ω", 3), ("ψ(1)", 2)]
        {
            let value = expanded(text, index).expect("expected an expansion");
            assert_eq!(parse(&value).unwrap().display(), value, "observation from {text} is not a normal form");
        }
    }
}
