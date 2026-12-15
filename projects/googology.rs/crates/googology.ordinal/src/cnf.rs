//! ε₀ 以下的 Cantor 规范形。
//!
//! 项是 `omega^exponent * coefficient` 分量的递减和。
//! 解析器接受 ASCII `w` 作为 `omega` 的别名，接受 `*` 或 `·` 表示
//! 乘法，并接受带括号的指数。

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

/// 一个 Cantor 规范形分量。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Term {
    /// 指数序数。
    pub exp: Box<Cnf>,
    /// 正有限系数。
    pub coeff: u64,
}

/// ε₀ 以下的规范 Cantor 规范形项。
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Cnf {
    /// 按指数严格递减排序的分量。
    pub terms: Vec<Term>,
}

/// 单次基本列观察的结果。
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// 该规则产生了严格更小的项。
    Expanded(Cnf),
    /// 该规则在此项上不适用。
    NotApplicable(Reason),
}

/// 解析 Cantor 规范形表达式时的失败。
///
/// 每个变体都拥有自己稳定的传输码与结构化参数；
/// 过渡性的 [`GogError`] 包装只在边界处产生。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "cnf")]
pub enum CnfParseError {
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
    /// 十进制系数无法用 `u64` 表示。
    CoefficientOverflow {
        /// 被拒绝的系数文本。
        coefficient: String,
    },
    /// 求同一指数的系数之和时溢出了 `u64`。
    #[diagnostic(code = "coefficient-overflow")]
    CoefficientSumOverflow {
        /// 该共享指数的规范文本。
        exponent: String,
    },
}

impl CnfParseError {
    /// 由过渡性的 [`GogError`] 边界携带的旧版错误码。
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::InvalidTerm { .. } => ErrorCode::CnfInvalidTerm,
            Self::CoefficientOverflow { .. } | Self::CoefficientSumOverflow { .. } => ErrorCode::CnfCoefficientOverflow,
        }
    }
}

impl From<CnfParseError> for GogError {
    fn from(error: CnfParseError) -> Self {
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

impl Cnf {
    /// 零序数。
    pub fn zero() -> Self {
        Self::default()
    }

    /// 有限序数 `value`。
    pub fn finite(value: u64) -> Self {
        if value == 0 {
            return Self::zero();
        }
        Self { terms: vec![Term { exp: Box::new(Self::zero()), coeff: value }] }
    }

    /// 构造 `omega^exp * coeff`，当指数为零时进行规范化。
    pub fn power(exp: Cnf, coeff: u64) -> Self {
        if coeff == 0 {
            return Self::zero();
        }
        if exp.is_zero() {
            return Self::finite(coeff);
        }
        Self { terms: vec![Term { exp: Box::new(exp), coeff }] }
    }

    /// 规范化一个分量列表。
    pub fn normalized(terms: Vec<Term>) -> Result<Self> {
        merge_terms(terms).map_err(|overflow| {
            GogError::new(
                ErrorCode::CnfCoefficientOverflow,
                format!("coefficient addition overflowed u64 at exponent `{}`", overflow.exponent),
            )
        })
    }

    /// 是否为零。
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// 是否为序数一。
    pub fn is_one(&self) -> bool {
        self.terms.len() == 1 && self.terms[0].exp.is_zero() && self.terms[0].coeff == 1
    }

    /// 该序数是否为极限序数。
    pub fn is_limit(&self) -> bool {
        self.terms.last().is_some_and(|term| !term.exp.is_zero())
    }

    /// 后继序数的前驱。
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

    /// 按序数顺序比较两个规范项。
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

    /// 规范文本。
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

/// 合并指数相同的分量时检测到的溢出。
struct MergeOverflow {
    exponent: String,
}

fn merge_terms(mut terms: Vec<Term>) -> std::result::Result<Cnf, MergeOverflow> {
    terms.retain(|term| term.coeff > 0);
    terms.sort_by(|left, right| right.exp.compare(&left.exp));
    let mut merged: Vec<Term> = Vec::with_capacity(terms.len());
    for term in terms {
        if let Some(last) = merged.last_mut() {
            if last.exp == term.exp {
                last.coeff =
                    last.coeff.checked_add(term.coeff).ok_or_else(|| MergeOverflow { exponent: term.exp.display() })?;
                continue;
            }
        }
        merged.push(term);
    }
    Ok(Cnf { terms: merged })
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

/// 解析一个 Cantor 规范形表达式。
pub fn parse(text: &str) -> std::result::Result<Cnf, CnfParseError> {
    if text.trim().is_empty() {
        return Err(CnfParseError::Empty);
    }
    let mut parser = Parser::new(text);
    let value = parser.parse_ordinal()?;
    parser.skip_space();
    if !parser.eof() {
        return Err(parser.fail("end of input", parser.peek()));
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
        }
        else {
            false
        }
    }

    fn fail(&self, expected: impl Into<String>, found: Option<char>) -> CnfParseError {
        CnfParseError::InvalidTerm {
            position: if self.eof() { self.chars.len() } else { self.pos + 1 },
            expected: expected.into(),
            found: found.map(String::from),
        }
    }

    fn parse_ordinal(&mut self) -> std::result::Result<Cnf, CnfParseError> {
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
        merge_terms(terms).map_err(|overflow| CnfParseError::CoefficientSumOverflow { exponent: overflow.exponent })
    }

    fn parse_factor(&mut self) -> std::result::Result<Cnf, CnfParseError> {
        self.skip_space();
        let Some(next) = self.peek()
        else {
            return Err(self.fail("a term", None));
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
                return Err(self.fail("`)`", self.peek()));
            }
            if self.eat('*') || self.eat('·') {
                return Err(self.fail("an omega power before `*`", Some('*')));
            }
            return Ok(value);
        }
        Err(self.fail("a term", Some(next)))
    }

    fn parse_omega_term(&mut self) -> std::result::Result<Term, CnfParseError> {
        self.skip_space();
        if !self.eat_omega() {
            return Err(self.fail("`ω`, `w` or `omega`", self.peek()));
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

    fn parse_exponent(&mut self) -> std::result::Result<Cnf, CnfParseError> {
        self.skip_space();
        if self.eat('(') {
            let value = self.parse_ordinal()?;
            if !self.eat(')') {
                return Err(self.fail("`)`", self.peek()));
            }
            return Ok(value);
        }
        self.parse_exponent_atom()
    }

    fn parse_exponent_atom(&mut self) -> std::result::Result<Cnf, CnfParseError> {
        self.skip_space();
        let Some(next) = self.peek()
        else {
            return Err(self.fail("an exponent", None));
        };
        if next.is_ascii_digit() {
            return Ok(Cnf::finite(self.parse_number()?));
        }
        if self.starts_omega() {
            let term = self.parse_omega_term()?;
            return Ok(Cnf::power(*term.exp, term.coeff));
        }
        Err(self.fail("an exponent", Some(next)))
    }

    fn parse_number(&mut self) -> std::result::Result<u64, CnfParseError> {
        self.skip_space();
        let start = self.pos;
        while self.peek().is_some_and(|next| next.is_ascii_digit()) {
            self.pos += 1;
        }
        if start == self.pos {
            return Err(self.fail("a decimal coefficient", self.peek()));
        }
        let text: String = self.chars[start..self.pos].iter().collect();
        text.parse::<u64>().map_err(|_| CnfParseError::CoefficientOverflow { coefficient: text })
    }
}

/// 在观察下标 `index` 处展开一个极限序数。
pub fn expand(term: &Cnf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let Some(last) = term.terms.last()
    else {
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
                "index": index.to_string(),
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
            "index": index.to_string(),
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
                    "index": index.to_string(),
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
    use googology_types::diagnostic::Diagnostic;

    use super::*;

    #[test]
    fn parse_failures_own_their_codes_and_parameters() {
        let empty = parse("  ").unwrap_err();
        assert_eq!(Diagnostic::code(&empty), "input/empty");

        let truncated = parse("ω +").unwrap_err();
        assert_eq!(Diagnostic::code(&truncated), "cnf/invalid-term");
        assert_eq!(Diagnostic::params(&truncated)["expected"], "a term");
        assert_eq!(Diagnostic::params(&truncated)["position"], 3);
        assert_eq!(Diagnostic::params(&truncated)["found"], serde_json::Value::Null);

        let trailing = parse("ω + 1)").unwrap_err();
        assert_eq!(Diagnostic::code(&trailing), "cnf/invalid-term");
        assert_eq!(Diagnostic::params(&trailing)["expected"], "end of input");
        assert_eq!(Diagnostic::params(&trailing)["position"], 6);
        assert_eq!(Diagnostic::params(&trailing)["found"], ")");

        let overflow = parse("ω*18446744073709551616").unwrap_err();
        assert_eq!(Diagnostic::code(&overflow), "cnf/coefficient-overflow");
        assert_eq!(Diagnostic::params(&overflow)["coefficient"], "18446744073709551616");

        let sum = parse("ω*18446744073709551615 + ω").unwrap_err();
        assert_eq!(Diagnostic::code(&sum), "cnf/coefficient-overflow");
        assert_eq!(Diagnostic::params(&sum)["exponent"], "1");

        assert_eq!(GogError::from(empty).code, ErrorCode::InputEmpty);
        assert_eq!(GogError::from(truncated).code, ErrorCode::CnfInvalidTerm);
        assert_eq!(GogError::from(sum).code, ErrorCode::CnfCoefficientOverflow);
    }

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
        let FsOutcome::Expanded(result) = expand(&parse("ω^2").unwrap(), 2, &mut budget, &mut trace).unwrap()
        else {
            panic!("expected an expansion");
        };
        assert_eq!(result.display(), "ω·3");
    }

    #[test]
    fn fundamental_sequences_for_limit_exponents() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&parse("ω^ω").unwrap(), 2, &mut budget, &mut trace).unwrap()
        else {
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
