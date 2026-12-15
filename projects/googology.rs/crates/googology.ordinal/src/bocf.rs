//! 适用于 `ν ≤ ω` 的 Buchholz `ψ_ν` 规范形。
//!
//! 项层遵循 Buchholz 1986 年的定义，其中 `Ω_0 = 1`、
//! `Ω_1 = Ω`。项是主项 `ψ_ν(α)` 的递减和，
//! 仅当每个主项都满足 `α ∈ C_ν(α)`（即来源定义的标准形条件）
//! 时才被接受。该片段之外的输入会被拒绝；
//! 它们绝不会被重写成猜测出的规范形。
//!
//! 声明的片段是 `ν ≤ ω`：有限下标即 Buchholz 的基数下标，
//! 而 `Ω_ω` 是规则 3 所达到的奇异极限。
//! Mahlo 扩张与 `Ω_ω` 行的矩阵比较仍属于独立的规则版本。
//!
//! 基本列遵循为 Buchholz ψ 列出的六条规则，见
//! <https://neugierde.github.io/cantors-attic/Buchholz%27s_%CF%88_functions>。
//! 观察下标即来源中的 `η`；共尾度为不可数
//! `Ω_ν` 的项没有 ω 索引的序列，会被报告为不适用。

use std::cmp::Ordering;

/// 本记法规则集的版本。
pub const VERSION: &str = "1";

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// 单次基本列观察的结果。
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// 该规则产生了严格更小的项。
    Expanded(Bocf),
    /// 该规则在此项上不适用。
    NotApplicable(Reason),
}

/// 解析 Buchholz 规范形表达式时的失败。
///
/// 每个变体都拥有自己稳定的传输码与结构化参数；
/// 过渡性的 [`GogError`] 包装只在边界处产生。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "bocf")]
pub enum BocfParseError {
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

impl BocfParseError {
    /// 由过渡性的 [`GogError`] 边界携带的旧版错误码。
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

/// 一个 Buchholz 下标：有限下标或极限下标 `ω`。
///
/// 派生顺序把每个有限下标都排在 `ω` 之下，因此比较与
/// 闭包归属都复用来源规则 `ν < μ ⇒ ψ_ν(α) < ψ_μ(β)`。
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Subscript {
    /// 有限下标 `ν`。
    Finite(u32),
    /// 极限下标 `ω`，它大于每个有限下标。
    Omega,
}

impl Subscript {
    /// 该下标的 TeX 片段。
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

/// 一个主项 `ψ_ν(α)`。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Principal {
    /// 塌缩下标。
    pub nu: Subscript,
    /// 参数项。
    pub arg: Box<Bocf>,
}

/// 主 Buchholz 项的递减和。
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Bocf {
    /// 非递增排序的主项。
    pub terms: Vec<Principal>,
}

impl Bocf {
    /// 零。
    pub fn zero() -> Self {
        Self::default()
    }

    /// 主项 `ψ_0(0)`，它表示一。
    pub fn one() -> Self {
        Self { terms: vec![one_principal()] }
    }

    /// 有限序数 `value`，写成 `value` 个 `ψ_0(0)` 的和。
    pub fn finite(value: u64) -> Result<Self> {
        let count = usize::try_from(value)
            .ok()
            .filter(|count| *count <= 100_000)
            .ok_or_else(|| GogError::new(ErrorCode::BocfTooLarge, "the finite term is too large to materialize"))?;
        Ok(Self::normalized(vec![one_principal(); count]))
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

    /// 是否恰好为一，即 `ψ_0(0)`。
    pub fn is_one(&self) -> bool {
        self.terms.len() == 1 && self.terms[0].is_one()
    }

    /// 当每个主项都是 `ψ_0(0)` 时返回其有限值。
    pub fn finite_value(&self) -> Option<u64> {
        if self.terms.iter().all(Principal::is_one) { u64::try_from(self.terms.len()).ok() } else { None }
    }

    /// 按序数顺序比较两个标准项。
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.terms.iter().zip(other.terms.iter()) {
            match compare_principal(left, right) {
                Ordering::Equal => {}
                order => return order,
            }
        }
        self.terms.len().cmp(&other.terms.len())
    }

    /// 该项是否只使用 `ψ_0`，即表示 ε₀ 以下的序数。
    pub fn is_elementary(&self) -> bool {
        self.terms.iter().all(|principal| principal.nu == Subscript::Finite(0) && principal.arg.is_elementary())
    }

    /// 后继项的前驱。
    pub fn predecessor(&self) -> Option<Self> {
        let last = self.terms.last()?;
        if !last.is_one() {
            return None;
        }
        let mut terms = self.terms.clone();
        terms.pop();
        Some(Self::normalized(terms))
    }

    /// 是否每个主项 `ψ_ν(α)` 都满足 `α ∈ C_ν(α)`。
    pub fn is_standard(&self) -> bool {
        self.terms
            .iter()
            .all(|principal| principal.arg.is_standard() && in_closure(principal.nu, &principal.arg, &principal.arg))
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
    /// 该主项是否为 `ψ_0(0)`，它表示一。
    pub fn is_one(&self) -> bool {
        self.nu == Subscript::Finite(0) && self.arg.is_zero()
    }

    /// 规范文本。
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

/// 构造单个主项 `ψ_nu(arg)`。
pub fn psi(nu: Subscript, arg: Bocf) -> Bocf {
    Bocf { terms: vec![Principal { nu, arg: Box::new(arg) }] }
}

fn compare_principal(left: &Principal, right: &Principal) -> Ordering {
    left.nu.cmp(&right.nu).then_with(|| left.arg.compare(&right.arg))
}

/// 判断是否属于标准形检验所用的闭包 `C_ν(β)`。
///
/// 闭包的基包含所有小于 `Ω_ν` 的序数，和运算的闭包按
/// 求和项逐个检查，而主项 `ψ_μ(ξ)` 只能通过
/// 来源的生成子句 `ξ < β`、`ξ ∈ C_ν(β)` 与 `ξ ∈ C_μ(ξ)` 进入。
fn in_closure(nu: Subscript, x: &Bocf, beta: &Bocf) -> bool {
    if x.is_zero() {
        return true;
    }
    x.terms.iter().all(|principal| in_closure_principal(nu, principal, beta))
}

fn in_closure_principal(nu: Subscript, principal: &Principal, beta: &Bocf) -> bool {
    // 基包含所有小于 Ω_nu 的序数。由于
    // 当 μ < nu 时总有 ψ_μ(ξ) < Ω_{μ+1} ≤ Ω_nu，因此这类主项是基
    // 元素；当 nu = 0 时没有这类项，只有零属于基。
    if principal.nu < nu {
        return true;
    }
    let argument = &principal.arg;
    argument.compare(beta) == Ordering::Less && in_closure(nu, argument, beta) && in_closure(principal.nu, argument, argument)
}

/// 用于从来源基本列规则中选择一条的共尾度
/// 类别。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Cof {
    /// 共尾度为一：零或后继。
    One,
    /// 可数共尾度 `ω`。
    Natural,
    /// 不可数共尾度 `Ω_ν`，其中 `ν ≥ 1`。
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
            // Ω_ω 是奇异的：它的共尾度是来自规则 3 的可数序列
            // ψ_0(0)、ψ_1(0)、ψ_2(0)、…。
            Subscript::Omega => Cof::Natural,
        };
    }
    if argument.predecessor().is_some() {
        return Cof::Natural;
    }
    match cofinality(argument) {
        Cof::One => Cof::One,
        Cof::Natural => Cof::Natural,
        // 规则 5 只在参数的基数共尾度不超过 ν 时保留它；
        // 规则 6 把任何更大的基数共尾度都变成 ω。
        Cof::Omega(nu) if Subscript::Finite(nu) <= principal.nu => Cof::Omega(nu),
        Cof::Omega(_) => Cof::Natural,
    }
}

/// 主项 `Ω_ν`；其中 `Ω_0` 是有限项一。
fn omega_principal(nu: Subscript) -> Bocf {
    if nu == Subscript::Finite(0) { Bocf::one() } else { psi(nu, Bocf::zero()) }
}

/// 一条可能展开也可能拒绝的规则所返回的结果。
fn expanded_or(reason: impl Into<String>) -> FsOutcome {
    FsOutcome::NotApplicable(Reason::new("rule/not-applicable", reason))
}

/// 当下标本身是一个项时，求 `term` 的第 `index` 个元素。
///
/// 来源规则 6 读取 `ψ_ν(β[γ[η]])`，因此对超限的
/// `γ` 需要 `β[γ]`。规则 1、2、5 在共尾度以下的任意下标处都成立，这
/// 正是本函数所计算的内容。ω 索引的项会在下标有限时
/// 交回 [`expand`]。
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
            }
            else {
                Ok(expanded_or("cofinality one admits only index 0"))
            }
        }
        Cof::Omega(nu) => {
            let Some(last) = term.terms.last()
            else {
                return Ok(expanded_or("zero has no cardinal-cofinality fundamental sequence"));
            };
            let prefix = &term.terms[..term.terms.len() - 1];
            let inner = if last.arg.is_zero() {
                // 规则 2：η < Ω_ν 时 Ω_ν[η] = η。
                if index.compare(&omega_principal(Subscript::Finite(nu))) != Ordering::Less {
                    return Ok(expanded_or("the observation index must be below the uncountable cofinality Ω_ν"));
                }
                index.clone()
            }
            else {
                // 规则 5：ψ_ν(α)[η] = ψ_ν(α[η])。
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

/// 在观察下标 `index` 处展开一个标准项。
///
/// 规则集即 Buchholz ψ 的六条规则：和式展开其最后一个
/// 主项，`ψ_ν(β+1)` 展开为 `ψ_ν(β)·index`，可数共尾度的
/// 参数按点展开，而基数共尾度且大于
/// `ν` 的参数使用规则 6 的迭代。不可数共尾度的项，例如
/// `ψ_1(0)` 或 `ψ_1(ψ_1(0))`，没有 ω 索引的序列，会被报告为
/// 不适用。
pub fn expand(term: &Bocf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let Some(last) = term.terms.last()
    else {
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

/// 在自然数下标处展开一个主项 `ψ_ν(α)`。
fn expand_principal(
    principal: &Principal,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<FsOutcome> {
    if principal.nu == Subscript::Omega && principal.arg.is_zero() {
        // 规则 3：ψ_ω(0)[η] = ψ_η(0)。
        let finite = u32::try_from(index)
            .map_err(|_| GogError::new(ErrorCode::BocfTooLarge, "the observation index is too large for a finite subscript"))?;
        return Ok(FsOutcome::Expanded(psi(Subscript::Finite(finite), Bocf::zero())));
    }
    if let Some(argument) = principal.arg.predecessor() {
        // 规则 4：ψ_ν(β+1)[η] = ψ_ν(β)·η。
        let count = usize::try_from(index)
            .ok()
            .filter(|count| *count <= 100_000)
            .ok_or_else(|| GogError::new(ErrorCode::BocfTooLarge, "the finite coefficient is too large to materialize"))?;
        let repeated = Principal { nu: principal.nu, arg: Box::new(argument) };
        return Ok(FsOutcome::Expanded(Bocf::normalized(std::iter::repeat_n(repeated, count).collect())));
    }
    match cofinality(&principal.arg) {
        Cof::Natural => {
            // 自然数下标处的规则 5：ψ_ν(β)[η] = ψ_ν(β[η])。
            match expand(&principal.arg, index, budget, trace)? {
                FsOutcome::Expanded(argument) => Ok(FsOutcome::Expanded(psi(principal.nu, argument))),
                FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
            }
        }
        Cof::Omega(cardinal) => {
            // 规则 6：β 的共尾度为 Ω_cardinal 且 cardinal > ν。取
            // μ = cardinal - 1、γ[0] = Ω_μ、γ[η+1] = ψ_μ(β[γ[η]])，则
            // ψ_ν(β)[η] = ψ_ν(β[γ[η]])。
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

/// 在声明的片段内解析一个 Buchholz 规范形表达式。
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
        }
        else {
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
        }
        else {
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
        // psi_0(psi_0(Omega)) 就是 psi_0(epsilon_0) = epsilon_0 = psi_0(Omega)，所以
        // 该参数不在 C_0(argument) 中，这段文本不是规范形。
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
        // 规则 4 读取 ψ_ν(β+1)[η] = ψ_ν(β)·η，因此下标 0 是空和。
        assert_eq!(expanded("ψ_0(1)", 0).as_deref(), Some("0"));
        assert_eq!(expanded("ψ_0(1)", 1).as_deref(), Some("1"));
        assert_eq!(expanded("ψ_0(2)", 2).as_deref(), Some("ψ_0(1) + ψ_0(1)"));
        assert_eq!(expanded("ψ_0(ψ_0(1))", 2).as_deref(), Some("ψ_0(2)"));
        assert_eq!(expanded("ψ_0(1)+ψ_0(1)", 2).as_deref(), Some("ψ_0(1) + 2"));
    }

    #[test]
    fn expands_cardinal_arguments_with_rule_six() {
        // ψ_0(Ω) 就是 ε₀。规则 6 给出 γ[0] = 1、γ[η+1] = ψ_0(γ[η])，因此
        // 观察值为 ω、ω^ω、ω^(ω^ω)、……
        assert_eq!(expanded("ψ_0(ψ_1(0))", 0).as_deref(), Some("ψ_0(1)"));
        assert_eq!(expanded("ψ_0(ψ_1(0))", 1).as_deref(), Some("ψ_0(ψ_0(1))"));
        assert_eq!(expanded("ψ_0(ψ_1(0))", 2).as_deref(), Some("ψ_0(ψ_0(ψ_0(1)))"));
        // ψ_0(Ω+1) = ω^(ε₀+1)；规则 4 会重复相乘 ψ_0(Ω)。
        assert_eq!(expanded("ψ_0(ψ_1(0)+1)", 2).as_deref(), Some("ψ_0(ψ_1(0)) + ψ_0(ψ_1(0))"));
        // ψ_0(Ω·2) = ω^(ε₀·2)；ψ_0(Ω+1) 是它的第一个观察值。
        assert_eq!(expanded("ψ_0(ψ_1(0)+ψ_1(0))", 0).as_deref(), Some("ψ_0(ψ_1(0) + 1)"));
        // ψ_0(ψ_1(ψ_1(0))) 就是 ζ₀ = φ(2,0)；它的观察值是 ε 塔。
        assert_eq!(expanded("ψ_0(ψ_1(ψ_1(0)))", 0).as_deref(), Some("ψ_0(ψ_1(1))"));
        assert_eq!(expanded("ψ_0(ψ_1(ψ_1(0)))", 1).as_deref(), Some("ψ_0(ψ_1(ψ_0(ψ_1(1))))"));
        // ψ_1(1) = Ω·ω；规则 4 重复 ψ_1(0)。
        assert_eq!(expanded("ψ_1(1)", 2).as_deref(), Some("ψ_1(0) + ψ_1(0)"));
        // ψ_1(Ω) = Ω²；规则 5 保留基数共尾度 Ω，因此不存在
        // ω 索引的序列。
        assert!(expanded("ψ_1(ψ_1(0))", 2).is_none());
    }

    #[test]
    fn expands_the_limit_subscript() {
        // 规则 3：ψ_ω(0)[η] = ψ_η(0)。
        assert_eq!(expanded("ψ_ω(0)", 0).as_deref(), Some("1"));
        assert_eq!(expanded("ψ_ω(0)", 2).as_deref(), Some("ψ_2(0)"));
        // Ω_ω 是奇异的，因此 ψ_0(Ω_ω) 通过规则 5 展开。
        assert_eq!(expanded("ψ_0(ψ_ω(0))", 2).as_deref(), Some("ψ_0(ψ_2(0))"));
        // 规则 4 在极限下标处同样适用。
        assert_eq!(expanded("ψ_ω(1)", 2).as_deref(), Some("ψ_ω(0) + ψ_ω(0)"));
        // cof(ψ_ω(Ω)) = Ω，因此不存在 ω 索引的序列。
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
