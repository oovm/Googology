//! 来源定义规范形下的 Madore ψ 函数。
//!
//! 来源定义是 `C(α) = ⋃_n C_n(α)`，其基为 `{0, 1, ω, Ω}`，
//! 并对加法、乘法、幂运算以及 `ξ < α` 时的 `ξ ↦ ψ(ξ)` 封闭，
//! 且 `ψ(α) = min {β < Ω : β ∉ C(α)}`
//! (<https://neugierde.github.io/cantors-attic/Madore%27s_%CF%88_function>)。
//!
//! `ε_{Ω+1}` 以下的每个序数都有一种规范形，即一个非递增的和，
//! 由加性主项构成。本实现的主项是 `Ω`、
//! 有限 `n ≥ 2` 的幂 `Ω^n`、幂 `ω^β`，以及塌缩项
//! `ψ(β)`。来源中的 `Ω^β·γ` 子句不是单独的构造器：
//! 它已被 `ω^β` 之和涵盖，从而保持每种表示唯一。
//!
//! 标准形谓词就是来源自身的：和式非递增，
//! 每个 `ω^β` 都满足 `β < ω^β`，没有 `ω^β` 是 `Ω` 的正有限倍数
//! （它们写成 `Ω^n`），且每个 `ψ(β)` 都满足 `β ∈ C(β)`。
//! 最后一个条件是语法判定的：`β ∈ C(β)` 成立当且仅当 `β` 中
//! 出现的每个 ψ 参数都小于 `β`，因为 `C(β)` 的基
//! 包含 `0, 1, ω, Ω`，且闭包对加法与幂运算封闭。
//!
//! 比较是结构性的。`ψ` 在标准参数上严格递增：
//! 对 `β ∈ C(β)` 与满足 `α ∈ C(α)` 的 `α < β`，单调性给出 `α ∈ C(β)`，
//! 从而 `ψ(α) ∈ C(β)`；于是 `ψ(α) = ψ(β)` 将迫使
//! `ψ(β) ∈ C(β)`。其余跨类别比较可归约为
//! `ω^α < Ω^n ⟺ α < Ω·n` 与 `ω^α < Ω ⟺ α < Ω`。
//!
//! 基本列是来源中的规则 1–8、10 和 11，按来源的
//! `η` 索引。规则 9 展开 `ε_{Ω+1}`，它在本片段中没有有限规范形，
//! 因此永远不会出现。共尾度为 `Ω` 的项，例如
//! `Ω` 或 `Ω^2`，没有 ω 索引的序列；它会被报告为不适用，
//! 除非规则 11 提供一个小于 `Ω` 的序数下标。引擎注册与
//! 桥属于独立的规则版本。

/// 本记法规则集的版本。
pub const VERSION: &str = "1";

use std::cmp::Ordering;

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// 有限具体化的硬性表示上限。
const FINITE_LIMIT: usize = 100_000;

/// 一个加性主 Madore 项。
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Principal {
    /// 第一个不可数序数 `Ω`。
    Omega,
    /// 有限幂 `Ω^n`，其中 `n ≥ 2`。
    OmegaPower(u32),
    /// `ω` 的幂，包括 `ω^0 = 1` 与 `ω^1 = ω`。
    OmegaExp(Box<Mocf>),
    /// 塌缩项 `ψ(argument)`。
    Psi(Box<Mocf>),
}

/// 主 Madore 项的非递增和。
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Mocf {
    /// 非递增排序的主项。
    pub terms: Vec<Principal>,
}

impl Mocf {
    /// 零。
    pub fn zero() -> Self {
        Self::default()
    }

    /// 一，表示为主项 `ω^0`。
    pub fn one() -> Self {
        Self::principal(Principal::OmegaExp(Box::new(Self::zero())))
    }

    /// 序数 `ω`，表示为主项 `ω^1`。
    pub fn omega() -> Self {
        Self::principal(Principal::OmegaExp(Box::new(Self::one())))
    }

    /// 有限序数 `value`，写成 `value` 个 `ω^0`。
    pub fn finite(value: u64) -> Result<Self> {
        let count = usize::try_from(value)
            .ok()
            .filter(|count| *count <= FINITE_LIMIT)
            .ok_or_else(|| GogError::new(ErrorCode::MocfTooLarge, "the finite term is too large to materialize"))?;
        Ok(Self::normalized(vec![one_principal(); count]))
    }

    /// 由单个主项构成的项。
    pub fn principal(principal: Principal) -> Self {
        Self { terms: vec![principal] }
    }

    /// 将主项按非递增顺序排序。
    pub fn normalized(mut terms: Vec<Principal>) -> Self {
        terms.sort_by(|left, right| compare_principal(right, left));
        Self { terms }
    }

    /// 是否为零。
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// 是否恰好为一。
    pub fn is_one(&self) -> bool {
        self.finite_value() == Some(1)
    }

    /// 当每个主项都是 `ω^0` 时返回其有限值。
    pub fn finite_value(&self) -> Option<u64> {
        if self.terms.iter().all(Principal::is_one) { u64::try_from(self.terms.len()).ok() } else { None }
    }

    /// 是否为非零极限序数。
    pub fn is_limit(&self) -> bool {
        self.terms.last().is_some_and(|principal| !principal.is_one())
    }

    /// 后继序数的前驱。
    pub fn predecessor(&self) -> Option<Self> {
        let last = self.terms.last()?;
        if !last.is_one() {
            return None;
        }
        let mut terms = self.terms.clone();
        terms.pop();
        Some(Self::normalized(terms))
    }

    /// 按序数顺序比较两个项。
    ///
    /// 该比较只对标准项有意义；解析器会在到达本方法之前
    /// 拒绝该片段之外的每个输入。
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.terms.iter().zip(other.terms.iter()) {
            match compare_principal(left, right) {
                Ordering::Equal => {}
                order => return order,
            }
        }
        self.terms.len().cmp(&other.terms.len())
    }

    /// 是否为标准 Madore 规范形。
    pub fn is_standard(&self) -> bool {
        self.terms.windows(2).all(|window| compare_principal(&window[0], &window[1]) != Ordering::Less)
            && self.terms.iter().all(Principal::is_standard)
    }

    /// 有限项 `Ω·height`，用作 `Ω^height` 的 ω 指数。
    fn omega_multiple(height: u32) -> Self {
        Self { terms: vec![Principal::Omega; height as usize] }
    }

    /// 规范文本。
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
            }
            else {
                parts.push(self.terms[position].display());
                position += 1;
            }
        }
        parts.join(" + ")
    }
}

impl Principal {
    /// 该主项是否为 `ω^0`，它表示一。
    pub fn is_one(&self) -> bool {
        matches!(self, Principal::OmegaExp(exp) if exp.is_zero())
    }

    /// 该主项是否是其所属类别的标准项。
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

    /// 规范文本。
    pub fn display(&self) -> String {
        match self {
            Principal::Omega => "Ω".to_string(),
            Principal::OmegaPower(height) => format!("Ω^{height}"),
            Principal::OmegaExp(exp) => {
                if exp.is_zero() {
                    "1".to_string()
                }
                else if exp.is_one() {
                    "ω".to_string()
                }
                else {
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

/// `term` 是否为 `Ω` 的正有限倍数，即 `n ≥ 1` 时的 `Ω·n`。
///
/// 这类项都改用 `Ω^n` 主项书写，因此指数为它们的 `ω^β`
/// 会被拒绝，以保持规范形唯一。
fn is_omega_multiple(term: &Mocf) -> bool {
    !term.terms.is_empty() && term.terms.iter().all(|principal| matches!(principal, Principal::Omega))
}

/// `term` 中出现的每个 ψ 参数是否都小于 `bound`。
///
/// 这是来源条件 `term ∈ C(term)` 的语法形式；
/// 调用方把同一个项作为 `bound` 传入。
fn psi_arguments_below(term: &Mocf, bound: &Mocf) -> bool {
    term.terms.iter().all(|principal| match principal {
        Principal::Psi(argument) => argument.compare(bound) == Ordering::Less && psi_arguments_below(argument, bound),
        Principal::OmegaExp(exp) => psi_arguments_below(exp, bound),
        Principal::Omega | Principal::OmegaPower(_) => true,
    })
}

fn compare_term_to_principal(term: &Mocf, principal: &Principal) -> Ordering {
    let Some(first) = term.terms.first()
    else {
        return Ordering::Less;
    };
    match compare_principal(first, principal) {
        Ordering::Equal if term.terms.len() == 1 => Ordering::Equal,
        Ordering::Equal => Ordering::Greater,
        order => order,
    }
}

fn compare_principal_to_term(principal: &Principal, term: &Mocf) -> Ordering {
    let Some(first) = term.terms.first()
    else {
        return Ordering::Greater;
    };
    match compare_principal(principal, first) {
        Ordering::Equal if term.terms.len() == 1 => Ordering::Equal,
        Ordering::Equal => Ordering::Less,
        order => order,
    }
}

/// 比较两个加性主项。
///
/// `Ω^β·γ` 与 `ω^δ` 都是 `ω` 的幂，因此跨类别比较可以
/// 用主项的 ω 指数替换该主项。唯一非平凡的情形是
/// `ω^α` 与 `Ω` 的幂相比：`Ω^β = ω^(Ω·β)`，这把问题归约为
/// 比较 `α` 与项 `Ω·β`。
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

/// 在声明的片段内解析一个 Madore ψ 规范形。
///
/// 接受的表面形式是 `0`、十进制数字、`+`、`ω^α`、`Ω`、
/// 有限 `n` 的 `Ω^n` 以及 `ψ(α)`，Unicode 与 ASCII 拼写均可。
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
        }
        else {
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

    /// `ω` 之后的尾部：可选的指数。
    fn parse_omega_tail(&mut self) -> std::result::Result<Mocf, MocfParseError> {
        if !self.eat('^') {
            return Ok(Mocf::omega());
        }
        let exp = self.parse_atom()?;
        Ok(Mocf::principal(Principal::OmegaExp(Box::new(exp))))
    }

    /// `Ω` 之后的尾部：本片段只允许有限高度。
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

/// 单次基本列观察的结果。
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// 该规则产生了严格更小的项。
    Expanded(Mocf),
    /// 该规则在此项上不适用。
    NotApplicable(Reason),
}

/// 解析 Madore 规范形表达式时的失败。
///
/// 每个变体都拥有自己稳定的传输码与结构化参数；
/// 过渡性的 [`GogError`] 包装只在边界处产生。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "mocf")]
pub enum MocfParseError {
    /// 输入为空。
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    /// 某个记号不符合文法。
    InvalidTerm {
        /// 从 1 开始的字符位置；输入结束时为输入长度。
        position: usize,
        /// 解析器在该位置期望的内容。
        expected: String,
        /// 实际读到的字符（若读到了字符）。
        found: Option<String>,
    },
    /// 解析得到的项位于标准形片段之外。
    #[diagnostic(code = "non-standard-term")]
    NonStandard {
        /// 被拒绝的项的规范文本。
        term: String,
    },
    /// 某个能力构造器在解析期间拒绝了该项。
    #[diagnostic(transparent)]
    Other(GogError),
}

impl MocfParseError {
    /// 由过渡性的 [`GogError`] 边界携带的旧版错误码。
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

/// `ε_{Ω+1}` 以下标准项的共尾度类别。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Cof {
    /// 零序数。
    Zero,
    /// 后继序数。
    One,
    /// 可数共尾度 `ω` 的极限序数。
    Natural,
    /// 共尾度 `Ω` 的极限序数。
    Omega,
}

/// 标准项的共尾度。
///
/// 和式保留其最后一个主项的共尾度，`ψ` 项总是
/// 可数的（规则 4、5、10、11），当 `β` 是后继时 `ω^β` 的共尾度为 `ω`，
/// 否则为 `cof(β)`。
fn cofinality(term: &Mocf) -> Cof {
    let Some(principal) = term.terms.last()
    else {
        return Cof::Zero;
    };
    match principal {
        Principal::OmegaExp(exponent) => {
            if exponent.is_zero() {
                Cof::One
            }
            else if exponent.predecessor().is_some() {
                Cof::Natural
            }
            else {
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

/// 两个标准项的序数加法。
///
/// 和式保留左侧不小于右侧首项的项，
/// 然后接上右侧，与规范形求和完全一致。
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

/// `term` 是否可被 `Ω` 左整除，即形如 `Ω·γ`。
///
/// `Ω` 以下的每个主项都是 `β < Ω` 的 `ω^β`；这样的项不可能是
/// `Ω` 的倍数。反之，若非零和式的所有主项都至少为
/// `Ω`，则该和式是 `Ω` 的倍数，因为 `Ω·(γ₁+γ₂)=Ω·γ₁+Ω·γ₂`。
fn is_divisible_by_omega(term: &Mocf) -> bool {
    !term.terms.is_empty()
        && term.terms.iter().all(|principal| compare_principal(principal, &Principal::Omega) != Ordering::Less)
}

/// 加性主项的 ω 指数，使得 `principal = ω^exp`。
fn omega_exponent(principal: &Principal) -> Mocf {
    match principal {
        Principal::Omega => Mocf::principal(Principal::Omega),
        Principal::OmegaPower(height) => Mocf::omega_multiple(*height),
        Principal::OmegaExp(exponent) => (**exponent).clone(),
        Principal::Psi(_) => Mocf::principal(principal.clone()),
    }
}

/// 在本片段的规范形中构造 `ω^exponent`。
///
/// `ω^0 = 1` 且 `ω^(Ω·n) = Ω^n`；其余指数都是主项 `ω^β`。
fn omega_to(exponent: &Mocf) -> Result<Mocf> {
    if exponent.is_zero() {
        return Ok(Mocf::one());
    }
    if is_omega_multiple(exponent) {
        let height = u32::try_from(exponent.terms.len())
            .map_err(|_| GogError::new(ErrorCode::MocfTooLarge, "the Ω-power height is too large to materialize"))?;
        return Ok(if height == 1 {
            Mocf::principal(Principal::Omega)
        }
        else {
            Mocf::principal(Principal::OmegaPower(height))
        });
    }
    Ok(Mocf::principal(Principal::OmegaExp(Box::new(exponent.clone()))))
}

/// 在本片段的规范形中构造 `Ω^exponent`。
///
/// `Ω^0 = 1`、`Ω^1 = Ω`，`Ω^n` 是有限幂，而对其余每个
/// 指数都有 `Ω^β = ω^(Ω·β)`。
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

/// 左乘 `Ω`。
///
/// `Ω·ω^β = ω^(Ω+β)`，并且和式逐项分配。
fn mul_omega(term: &Mocf) -> Result<Mocf> {
    let omega = Mocf::principal(Principal::Omega);
    let mut result = Mocf::zero();
    for principal in &term.terms {
        let exponent = add(&omega, &omega_exponent(principal));
        result = add(&result, &omega_to(&exponent)?);
    }
    Ok(result)
}

/// 左乘一个加性主项。
///
/// `ω^a·ω^b = ω^(a+b)`；右侧项按主项分配。
fn mul_by_principal(left: &Mocf, right: &Mocf) -> Result<Mocf> {
    let Some(left_principal) = left.terms.first()
    else {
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

/// 对至少为 `Ω` 的主项，满足 `principal = Ω·γ` 的左商 `γ`。
fn omega_quotient_of_principal(principal: &Principal) -> Result<Mocf> {
    match principal {
        Principal::Omega => Ok(Mocf::one()),
        Principal::OmegaPower(height) => omega_power(&Mocf::finite(u64::from(height.saturating_sub(1)))?),
        Principal::OmegaExp(exponent) => omega_to(&subtract_omega_left(exponent)),
        Principal::Psi(_) => Err(GogError::new(ErrorCode::MocfNonStandard, "a ψ term is not divisible by Ω")),
    }
}

/// 对可被 `Ω` 左整除的项，满足 `Ω·β = term` 的 `β`。
fn quotient_by_omega(term: &Mocf) -> Result<Mocf> {
    let mut quotient = Mocf::zero();
    for principal in &term.terms {
        quotient = add(&quotient, &omega_quotient_of_principal(principal)?);
    }
    Ok(quotient)
}

/// 对至少为 `Ω` 的项，满足 `Ω+β = term` 的唯一 `β`。
///
/// 若首项主项高于 `Ω`，则左加 `Ω` 会被吸收：
/// `Ω+term = term`。否则移除一个首部的 `Ω`。
fn subtract_omega_left(term: &Mocf) -> Mocf {
    match term.terms.split_first() {
        Some((Principal::Omega, rest)) => Mocf { terms: rest.to_vec() },
        _ => term.clone(),
    }
}

/// 像规则 3 的 `ω^γ·n` 那样，把一个主项重复 `count` 次。
fn repeat_principal(base: &Mocf, count: u64) -> Result<FsOutcome> {
    let count = usize::try_from(count)
        .ok()
        .filter(|count| *count <= FINITE_LIMIT)
        .ok_or_else(|| GogError::new(ErrorCode::MocfTooLarge, "the finite coefficient is too large to materialize"))?;
    let Some(principal) = base.terms.first()
    else {
        return Ok(FsOutcome::Expanded(Mocf::zero()));
    };
    Ok(FsOutcome::Expanded(Mocf { terms: vec![principal.clone(); count] }))
}

/// 从 `start` 开始迭代 `x ↦ ω^x`，供规则 4 与 5 使用。
fn iterate_omega_power(start: Mocf, index: u64, budget: &mut Budget) -> Result<FsOutcome> {
    let mut value = start;
    for _ in 0..index {
        budget.spend(1)?;
        value = omega_to(&value)?;
    }
    Ok(FsOutcome::Expanded(value))
}

/// 在来源的观察下标 `η` 处展开一个极限项。
pub fn expand(term: &Mocf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let Some(last) = term.terms.last()
    else {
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

/// 在低于其共尾度的序数下标处展开一个项。
///
/// 规则 11 读取 `ψ(β[α[n]])`，因此对小于 `Ω` 的序数 `γ` 需要 `β[γ]`。
/// 规则 1、6、7、8 为共尾度 `Ω` 的项定义这些观察值。
fn expand_indexed(term: &Mocf, index: &Mocf, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let Some(last) = term.terms.last()
    else {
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

/// 在自然数下标处展开一个主项。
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

/// 主项 `ω^β` 的规则 2、3 与 8。
fn expand_omega_exp(exponent: &Mocf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    if exponent.is_zero() {
        return Ok(not_applicable("a successor ordinal has no fundamental sequence at observation index"));
    }
    if let Some(predecessor) = exponent.predecessor() {
        // 规则 3：(ω^(γ+1))[n] = ω^γ·n。
        return repeat_principal(&omega_to(&predecessor)?, index);
    }
    if !is_divisible_by_omega(exponent) {
        // 规则 2：对可数极限 β，(ω^β)[n] = ω^(β[n])。
        return match expand(exponent, index, budget, trace)? {
            FsOutcome::Expanded(value) => Ok(FsOutcome::Expanded(omega_to(&value)?)),
            FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
        };
    }
    // ω^(Ω·β) = Ω^β；当 β 是可数共尾度的极限时适用规则 8。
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

/// 主项 `ψ(β)` 的规则 4、5、10 与 11。
fn expand_psi(argument: &Mocf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    if argument.is_zero() {
        // 规则 4：ψ(0)[0] = 1 且 ψ(0)[n+1] = ω^(ψ(0)[n])。
        return iterate_omega_power(Mocf::one(), index, budget);
    }
    if let Some(predecessor) = argument.predecessor() {
        // 规则 5：ψ(β+1)[0] = ψ(β)+1 且 ψ(β+1)[n+1] = ω^(ψ(β+1)[n])。
        let start = add(&Mocf::principal(Principal::Psi(Box::new(predecessor))), &Mocf::one());
        return iterate_omega_power(start, index, budget);
    }
    match cofinality(argument) {
        Cof::Natural => match expand(argument, index, budget, trace)? {
            // 规则 10：ψ(β)[n] = ψ(β[n])。
            FsOutcome::Expanded(value) => Ok(FsOutcome::Expanded(Mocf::principal(Principal::Psi(Box::new(value))))),
            FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
        },
        Cof::Omega => {
            // 规则 11：ψ(β)[0] = 1 且 ψ(β)[n+1] = ψ(β[ψ(β)[n]])。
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

/// 使用规则 7 与 8，在小于 `Ω` 的序数下标处展开一个主项。
fn expand_principal_indexed(
    principal: &Principal,
    index: &Mocf,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<FsOutcome> {
    match principal {
        // β = 0 的规则 7：Ω[η] = η。
        Principal::Omega => Ok(FsOutcome::Expanded(index.clone())),
        // 规则 7：Ω^(k)[η] = Ω^(k-1)·η。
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
                // 规则 7：Ω^((γ+1))[η] = Ω^γ·η。
                let base = omega_power(&predecessor)?;
                return Ok(FsOutcome::Expanded(mul_by_principal(&base, index)?));
            }
            match cofinality(&quotient) {
                // 规则 8：对共尾度 Ω 的极限 β，Ω^β[η] = Ω^(β[η])。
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

/// 在确认观察值仍留在片段内之后记录一次观察。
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
        // Ω^2 就是 ω^(Ω·2)；指数 Ω+Ω 是 Ω 的有限倍数，因此
        // 会被拒绝，而不会产生第二种表示。
        assert_eq!(GogError::from(parse("ω^(Ω+Ω)").unwrap_err()).code, ErrorCode::MocfNonStandard);
        // ω^(Ω+1) = Ω·ω 不是 Ω 的倍数，仍然保持为规范形。
        assert_eq!(term("ω^(Ω+1)").compare(&term("Ω")), Ordering::Greater);
        assert_eq!(term("ω^(Ω+1)").compare(&term("Ω^2")), Ordering::Less);
    }

    #[test]
    fn rejects_non_standard_terms() {
        // ω^Ω = Ω，因此指数不小于该项。
        assert_eq!(GogError::from(parse("ω^Ω").unwrap_err()).code, ErrorCode::MocfNonStandard);
        // ψ(ζ₀) = ζ₀，但 ψ(ζ₀) 要求 ζ₀ ∈ C(ζ₀)，这不成立。
        assert_eq!(GogError::from(parse("ψ(ψ(Ω))").unwrap_err()).code, ErrorCode::MocfNonStandard);
        assert_eq!(GogError::from(parse("ψ(ψ(Ω)+1)").unwrap_err()).code, ErrorCode::MocfNonStandard);
        // ψ(0) = ε₀ 是 ω^ 的不动点，因此 ω^(ψ(0)) 不是规范形。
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
        // 规则 3：(ω^2)[n] = ω·n。
        assert_eq!(expanded("ω^2", 0).as_deref(), Some("0"));
        assert_eq!(expanded("ω^2", 2).as_deref(), Some("ω + ω"));
        // 规则 2：(ω^ω)[n] = ω^(ω[n]) 且 ω[n] = n。
        assert_eq!(expanded("ω^(ω)", 2).as_deref(), Some("ω^(2)"));
        // 指数 Ω+1 处的规则 3 给出 Ω·n。
        assert_eq!(expanded("ω^(Ω+1)", 2).as_deref(), Some("Ω + Ω"));
        // 规则 8：Ω^ω[n] = Ω^(ω[n]) = Ω^n。
        assert_eq!(expanded("ω^(ω^(Ω+1))", 2).as_deref(), Some("Ω^2"));
    }

    #[test]
    fn expands_psi_by_rules_four_five_ten_and_eleven() {
        // 规则 4。
        assert_eq!(expanded("ψ(0)", 0).as_deref(), Some("1"));
        assert_eq!(expanded("ψ(0)", 1).as_deref(), Some("ω"));
        assert_eq!(expanded("ψ(0)", 2).as_deref(), Some("ω^(ω)"));
        // 规则 5。
        assert_eq!(expanded("ψ(1)", 0).as_deref(), Some("ψ(0) + 1"));
        assert_eq!(expanded("ψ(1)", 1).as_deref(), Some("ω^(ψ(0) + 1)"));
        // 规则 10。
        assert_eq!(expanded("ψ(ω)", 2).as_deref(), Some("ψ(2)"));
        // 规则 11；Ω[η] = η。
        assert_eq!(expanded("ψ(Ω)", 0).as_deref(), Some("1"));
        assert_eq!(expanded("ψ(Ω)", 1).as_deref(), Some("ψ(1)"));
        assert_eq!(expanded("ψ(Ω)", 2).as_deref(), Some("ψ(ψ(1))"));
        // 规则 11，其参数由规则 7 展开：Ω^2[η] = Ω·η。
        assert_eq!(expanded("ψ(Ω^2)", 1).as_deref(), Some("ψ(Ω)"));
    }

    #[test]
    fn rejects_terms_of_uncountable_cofinality() {
        assert!(expanded("Ω", 3).is_none());
        assert!(expanded("Ω^2", 3).is_none());
        // ω^(Ω^2) = Ω^Ω 的共尾度为 Ω。
        assert!(expanded("ω^(Ω^2)", 3).is_none());
        // 规则 11 仍可展开共尾度为 Ω 的参数。
        assert_eq!(expanded("ψ(ω^(Ω^2))", 1).as_deref(), Some("ψ(Ω)"));
        assert!(expanded("ω + 1", 0).is_none());
        // 和式保留其最后一个主项的共尾度。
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
