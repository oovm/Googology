//! Pair Sequence System（PSS），两行子域。
//!
//! 表示、父关系、前驱与
//! 基本列遵循 p進大好きbot (2024) 的形式化 "ペア数列の停止性"
//! 第 5.1–5.3 节。本构建恰好接受
//! 由第 6.6 节的条件 (A) 与 (B) 所刻画的
//! 归约配对序列。此片段不注册任何序数值。

use std::cmp::Ordering;

/// 本记法规则集的版本。
pub const VERSION: &str = "1";

use serde::Serialize;

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// 已解析的配对序列为何落在归约片段之外。
///
/// 各变体命名第 6.6 节中被违反的条件，并保留
/// 违规的列、父列与条目，使调用方无需解析
/// 文字说明即可定位细节。
#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum PssDomainReason {
    /// 第 0 行中的条件 (A)：条目必须等于其父条目的值加一。
    RowZeroStep {
        /// 从零开始的列索引。
        column: usize,
        /// 从零开始的第 0 行父索引。
        parent: usize,
        /// 条件 (A) 所要求的条目。
        expected: u64,
        /// 项中写出的条目。
        found: u32,
    },
    /// 条件 (B)：没有第 0 行父列的列需要相等的条目。
    RowZeroEqual {
        /// 从零开始的列索引。
        column: usize,
        /// 第 0 行中的条目。
        row_zero: u32,
        /// 第 1 行中的条目。
        row_one: u32,
    },
    /// 第 1 行中的条件 (A)：条目必须等于其父条目的值加一。
    RowOneStep {
        /// 从零开始的列索引。
        column: usize,
        /// 从零开始的第 1 行父索引。
        parent: usize,
        /// 条件 (A) 所要求的条目。
        expected: u64,
        /// 项中写出的条目。
        found: u32,
    },
}

/// 解析配对序列时的失败。
///
/// 每个变体都拥有自己稳定的线路码与结构化参数；过渡性的
/// [`GogError`] 包装只在边界处产生。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "pss")]
pub enum PssParseError {
    /// 输入为空。
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    /// 某字符不符合预期语法。
    InvalidTerm {
        /// 从 1 开始的字符位置，若指整个输入则为零。
        position: usize,
        /// 解析器所期望的内容。
        expected: String,
    },
    /// 某列不是恰好两个条目。
    #[diagnostic(code = "invalid-term")]
    ColumnArity {
        /// 该列中找到的条目数量。
        found: usize,
    },
    /// 某个数值条目不符合配对表示。
    ValueOutOfRange {
        /// 被拒绝的条目。
        entry: String,
    },
    /// 该项超出归约的两行片段。
    OutOfDomain {
        /// 机器可读的原因。
        reason: PssDomainReason,
    },
}

impl PssParseError {
    /// 由过渡性 [`GogError`] 边界携带的旧版代码。
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::InvalidTerm { .. } | Self::ColumnArity { .. } => ErrorCode::PssInvalidTerm,
            Self::ValueOutOfRange { .. } => ErrorCode::PssValueOutOfRange,
            Self::OutOfDomain { .. } => ErrorCode::PssOutOfDomain,
        }
    }
}

impl From<PssParseError> for GogError {
    fn from(error: PssParseError) -> Self {
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

/// 配对序列项：由两个自然数构成的列。
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Pss {
    /// 按顺序排列的列。每列是 `[row 0, row 1]`。
    pub columns: Vec<[u32; 2]>,
}

impl Pss {
    /// 零项 `((0,0))`。
    pub fn zero() -> Self {
        Self { columns: vec![[0, 0]] }
    }

    /// 规范的括号文本。
    pub fn display(&self) -> String {
        self.columns.iter().map(|column| format!("({},{})", column[0], column[1])).collect()
    }

    /// 字典序比较：先比较列，再比较长度。
    ///
    /// 这是为归约片段声明的记法序；它不是
    /// 序数值的比较。
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.columns.iter().zip(other.columns.iter()) {
            match left.cmp(right) {
                Ordering::Equal => continue,
                ordering => return ordering,
            }
        }
        self.columns.len().cmp(&other.columns.len())
    }

    /// 描述对归约形式条件的首次违反（若有）。
    ///
    /// 条件 (A)：只要某列有行父列，其条目就是
    /// 父条目加一。条件 (B)：没有第 0 行父列的列
    /// 具有相等的条目。二者即来源形式化第
    /// 6.6 节中对 `RTPS` 的刻画。
    pub fn reduced_violation(&self) -> Option<PssDomainReason> {
        for (index, column) in self.columns.iter().enumerate() {
            if let Some(parent) = parent0(&self.columns, index) {
                let expected = u64::from(self.columns[parent][0]) + 1;
                if expected != u64::from(column[0]) {
                    return Some(PssDomainReason::RowZeroStep { column: index, parent, expected, found: column[0] });
                }
            }
            else if column[0] != column[1] {
                return Some(PssDomainReason::RowZeroEqual { column: index, row_zero: column[0], row_one: column[1] });
            }
            if let Some(parent) = parent1(&self.columns, index) {
                let expected = u64::from(self.columns[parent][1]) + 1;
                if expected != u64::from(column[1]) {
                    return Some(PssDomainReason::RowOneStep { column: index, parent, expected, found: column[1] });
                }
            }
        }
        None
    }

    /// 该项是否满足归约形式条件 (A) 与 (B)。
    pub fn is_reduced(&self) -> bool {
        self.reduced_violation().is_none()
    }
}

/// 某列在第 0 行中的父列。
///
/// 之前最靠右、且条目严格更小的列满足
/// 第 5.1 节的 `<Next` 条件：两列之间的每一列
/// 的条目都至少与目标一样大。
pub fn parent0(columns: &[[u32; 2]], index: usize) -> Option<usize> {
    if index == 0 {
        return None;
    }
    (0..index).rev().find(|&candidate| columns[candidate][0] < columns[index][0])
}

/// 第 0 行中 `(0, earlier) <=_M (0, later)` 是否成立。
///
/// `<=_M` 是第 5.1 节的自反链关系：单元素链
/// 给出 `(0,j) <=_M (0,j)`，更长的链则是一串 `<Next_M`
/// 链接。第 0 行中每列至多有一个父列，因此该链就是父
/// 链。
pub fn le0(columns: &[[u32; 2]], earlier: usize, later: usize) -> bool {
    if later >= columns.len() || earlier > later {
        return false;
    }
    if earlier == later {
        return true;
    }
    let mut current = later;
    while current > earlier {
        match parent0(columns, current) {
            Some(parent) if parent >= earlier => current = parent,
            _ => return false,
        }
    }
    current == earlier
}

/// 某列在第 1 行中的父列。
///
/// 满足以下条件的最靠右候选：更小、在第 0 行中通过
/// `<=_M` 与目标相关，且与目标之间没有更小的相关条目。
pub fn parent1(columns: &[[u32; 2]], index: usize) -> Option<usize> {
    if index == 0 {
        return None;
    }
    (0..index).rev().find(|&candidate| columns[candidate][1] < columns[index][1] && le0(columns, candidate, index))
}

/// 解析配对序列。
///
/// 所声明的归约形式条件在语法检查之后检查，因此各
/// 绑定能报告带有违规列的 `pss/out-of-domain`。
pub fn parse(text: &str) -> std::result::Result<Pss, PssParseError> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(PssParseError::Empty);
    }
    if trimmed == "0" {
        return Ok(Pss::zero());
    }

    let chars: Vec<char> = trimmed.chars().collect();
    let mut position = 0;
    let mut columns: Vec<[u32; 2]> = Vec::new();
    while position < chars.len() {
        while position < chars.len() && (chars[position].is_whitespace() || chars[position] == ',') {
            position += 1;
        }
        if position >= chars.len() {
            break;
        }
        if chars[position] != '(' {
            return Err(PssParseError::InvalidTerm { position: position + 1, expected: "`(`".to_string() });
        }
        position += 1;
        let mut values: Vec<u32> = Vec::new();
        loop {
            while position < chars.len() && chars[position].is_whitespace() {
                position += 1;
            }
            if position >= chars.len() {
                return Err(PssParseError::InvalidTerm { position: chars.len(), expected: "`)`".to_string() });
            }
            if chars[position] == ')' {
                position += 1;
                break;
            }
            let start = position;
            while position < chars.len() && chars[position].is_ascii_digit() {
                position += 1;
            }
            if start == position {
                return Err(PssParseError::InvalidTerm { position: position + 1, expected: "a column entry".to_string() });
            }
            let raw: String = chars[start..position].iter().collect();
            let value = raw.parse::<u32>().map_err(|_| PssParseError::ValueOutOfRange { entry: raw.clone() })?;
            values.push(value);
            while position < chars.len() && chars[position].is_whitespace() {
                position += 1;
            }
            if position < chars.len() && chars[position] == ',' {
                position += 1;
                continue;
            }
            if position < chars.len() && chars[position] == ')' {
                position += 1;
                break;
            }
            return Err(PssParseError::InvalidTerm { position: position + 1, expected: "`,` or `)`".to_string() });
        }
        if values.len() != 2 {
            return Err(PssParseError::ColumnArity { found: values.len() });
        }
        columns.push([values[0], values[1]]);
    }

    if columns.is_empty() {
        return Err(PssParseError::InvalidTerm { position: 0, expected: "at least one column or the literal `0`".to_string() });
    }
    let term = Pss { columns };
    if let Some(reason) = term.reduced_violation() {
        return Err(PssParseError::OutOfDomain { reason });
    }
    Ok(term)
}

/// 一次基本列展开的结构化记录。
#[derive(Debug, Clone, Serialize)]
pub struct ExpansionRecord {
    /// 最后一列中最高的正行。
    pub row: usize,
    /// 规则所使用的父列。
    pub parent: usize,
    /// 父列之前、保持不变的列。
    pub good: Vec<String>,
    /// 被规则复制的列。
    pub bad: Vec<String>,
    /// 追加的坏部副本数量。
    pub copies: u64,
    /// 按顺序追加的列。
    pub added: Vec<String>,
    /// 被删去的末列文本；单列不适用或删列的零列时按实际分支记录。
    pub removed: Option<String>,
    /// 活动行逐行的平移量（仅活动行之前各槽位有非零值）。
    pub delta: Vec<String>,
    /// 规范结果。
    pub result: String,
}

/// 两行各自的父地址表 `[row][column]`。
pub fn parent_table(term: &Pss) -> [Vec<Option<usize>>; 2] {
    let count = term.columns.len();
    let row0 = (0..count).map(|index| parent0(&term.columns, index)).collect();
    let row1 = (0..count).map(|index| parent1(&term.columns, index)).collect();
    [row0, row1]
}

/// 描述一次展开的好部、坏部、副本数与追加的列。
pub fn expansion_record(term: &Pss, index: u64, result: &Pss) -> Option<ExpansionRecord> {
    let last_index = term.columns.len().checked_sub(1)?;
    let last = term.columns[last_index];
    let cell = |column: &[u32; 2]| format!("({},{})", column[0], column[1]);
    if last == [0, 0] {
        return Some(ExpansionRecord {
            row: 0,
            parent: 0,
            good: term.columns[..last_index].iter().map(cell).collect(),
            bad: Vec::new(),
            copies: 0,
            added: Vec::new(),
            removed: Some(cell(&last)),
            delta: vec!["0".to_string(), "0".to_string()],
            result: result.display(),
        });
    }
    let row = if last[1] > 0 { 1 } else { 0 };
    let parent = if row == 1 { parent1(&term.columns, last_index) } else { parent0(&term.columns, last_index) };
    let Some(parent) = parent else {
        return Some(ExpansionRecord {
            row,
            parent: 0,
            good: term.columns[..last_index].iter().map(cell).collect(),
            bad: Vec::new(),
            copies: 0,
            added: Vec::new(),
            removed: Some(cell(&last)),
            delta: vec!["0".to_string(), "0".to_string()],
            result: result.display(),
        });
    };
    let good = term.columns[..parent].iter().map(cell).collect::<Vec<_>>();
    let bad = term.columns[parent..last_index].iter().map(cell).collect::<Vec<_>>();
    let copies = index.checked_add(1)?;
    let added = result.columns[parent..].iter().map(cell).collect();
    let mut delta = vec!["0".to_string(), "0".to_string()];
    for (offset, slot) in delta.iter_mut().enumerate().take(row) {
        *slot = (u64::from(last[offset]) - u64::from(term.columns[parent][offset])).to_string();
    }
    Some(ExpansionRecord {
        row,
        parent,
        good,
        bad,
        copies,
        added,
        removed: Some(cell(&last)),
        delta,
        result: result.display(),
    })
}

/// 一次 PSS 展开的结果。
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// 展开产生了一个真前驱。
    Expanded(Pss),
    /// 该规则不适用于此项。
    NotApplicable(Reason),
}

/// 在观察索引 `index`（从零开始）处展开归约配对序列。
///
/// 这是第 5.3 节的递归规则，其中从 1 开始的 `n` 写作
/// `index + 1`。
pub fn expand(term: &Pss, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    expand_recorded(term, index, budget, trace).map(|(outcome, _)| outcome)
}

/// 展开并返回结构化记录（不适用时记录为空）。
pub fn expand_recorded(
    term: &Pss,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<(FsOutcome, Option<ExpansionRecord>)> {
    let outcome = expand_inner(term, index, budget, trace)?;
    let record = match &outcome {
        FsOutcome::Expanded(result) => expansion_record(term, index, result),
        FsOutcome::NotApplicable(_) => None,
    };
    Ok((outcome, record))
}

fn expand_inner(term: &Pss, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let last_index = term
        .columns
        .len()
        .checked_sub(1)
        .ok_or_else(|| GogError::new(ErrorCode::Internal, "a parsed pair sequence must contain at least one column"))?;
    if last_index == 0 {
        return Ok(FsOutcome::NotApplicable(Reason::new(
            "rule/not-applicable",
            "a one-column pair sequence has no proper fundamental sequence",
        )));
    }
    let last = term.columns[last_index];
    if last == [0, 0] {
        let mut columns = term.columns.clone();
        columns.pop();
        return Ok(FsOutcome::Expanded(Pss { columns }));
    }

    let row = if last[1] > 0 { 1usize } else { 0usize };
    let parent = if row == 1 { parent1(&term.columns, last_index) } else { parent0(&term.columns, last_index) };
    let Some(parent) = parent
    else {
        let mut columns = term.columns.clone();
        columns.pop();
        return Ok(FsOutcome::Expanded(Pss { columns }));
    };

    let mut delta = [0u64; 2];
    for (offset, slot) in delta.iter_mut().enumerate().take(row) {
        *slot = u64::from(last[offset]) - u64::from(term.columns[parent][offset]);
    }
    let copies = index
        .checked_add(1)
        .ok_or_else(|| GogError::new(ErrorCode::BudgetExhausted, "observation index is too large for the copy count"))?;
    let bad_len = u64::try_from(last_index - parent)
        .map_err(|_| GogError::new(ErrorCode::PssTooLarge, "the bad part does not fit the platform index size"))?;
    let cost =
        copies.checked_mul(bad_len).ok_or_else(|| GogError::new(ErrorCode::PssTooLarge, "expansion size exceeds u64 units"))?;
    budget.spend(cost)?;

    let mut columns = term.columns[..parent].to_vec();
    for copy in 0..copies {
        for column in &term.columns[parent..last_index] {
            let mut next = [0u32; 2];
            for slot in 0..2 {
                let added = copy
                    .checked_mul(delta[slot])
                    .and_then(|added| u64::from(column[slot]).checked_add(added))
                    .filter(|value| *value <= u64::from(u32::MAX))
                    .ok_or_else(|| GogError::new(ErrorCode::PssTooLarge, "expanded entry exceeds the u32 range"))?;
                next[slot] = u32::try_from(added)
                    .map_err(|_| GogError::new(ErrorCode::PssTooLarge, "expanded entry exceeds the u32 range"))?;
            }
            columns.push(next);
        }
    }
    let result = Pss { columns };
    trace.push(ReasoningStep::new(
        "pss/fundamental-sequence@1",
        StepKind::Expand,
        serde_json::json!({
            "row": row,
            "parent": parent,
            "bad": last_index - parent,
            "copies": copies.to_string(),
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
    fn parses_reduced_pair_sequences() {
        assert_eq!(parse("0").unwrap().display(), "(0,0)");
        assert_eq!(parse("(0,0)").unwrap().display(), "(0,0)");
        assert_eq!(parse("(0,0)(1,1)").unwrap().display(), "(0,0)(1,1)");
        assert_eq!(parse("(0,0)(1,0)(2,0)").unwrap().display(), "(0,0)(1,0)(2,0)");
        assert_eq!(parse("(0,0) (1,1)").unwrap().display(), "(0,0)(1,1)");
    }

    fn legacy(error: PssParseError) -> GogError {
        GogError::from(error)
    }

    #[test]
    fn rejects_malformed_columns() {
        assert_eq!(legacy(parse("").unwrap_err()).code, ErrorCode::InputEmpty);
        assert_eq!(legacy(parse("(0)").unwrap_err()).code, ErrorCode::PssInvalidTerm);
        assert_eq!(legacy(parse("(0,0,0)").unwrap_err()).code, ErrorCode::PssInvalidTerm);
        assert_eq!(legacy(parse("(0,0").unwrap_err()).code, ErrorCode::PssInvalidTerm);
        assert_eq!(
            Diagnostic::code(&parse("(0,0,0)").unwrap_err()),
            "pss/invalid-term",
            "a column arity failure keeps the invalid-term code"
        );
        assert_eq!(Diagnostic::params(&parse("(0,0,0)").unwrap_err())["found"], 3);
    }

    #[test]
    fn rejects_entries_outside_the_representation() {
        let error = parse("(0,0)(1,4294967296)").unwrap_err();
        assert_eq!(Diagnostic::code(&error), "pss/value-out-of-range");
        assert_eq!(Diagnostic::params(&error)["entry"], "4294967296");
        assert_eq!(legacy(error).code, ErrorCode::PssValueOutOfRange);
    }

    #[test]
    fn rejects_forms_outside_the_reduced_fragment() {
        for text in ["(0,0)(2,0)", "(0,0)(0,1)", "(0,0)(1,1)(3,0)"] {
            assert_eq!(legacy(parse(text).unwrap_err()).code, ErrorCode::PssOutOfDomain, "{text}");
            assert_eq!(Diagnostic::code(&parse(text).unwrap_err()), "pss/out-of-domain", "{text}");
        }
        let reason = Diagnostic::params(&parse("(0,0)(2,0)").unwrap_err())["reason"].clone();
        assert_eq!(reason["row-zero-step"]["column"], 1);
        assert_eq!(reason["row-zero-step"]["found"], 2);
        let reason = Diagnostic::params(&parse("(0,0)(0,1)").unwrap_err())["reason"].clone();
        assert_eq!(reason["row-zero-equal"]["row_one"], 1);
        let reason = Diagnostic::params(&parse("(0,0)(1,1)(3,0)").unwrap_err())["reason"].clone();
        assert_eq!(reason["row-zero-step"]["parent"], 1);
    }

    #[test]
    fn parent_references_follow_the_two_row_rule() {
        let term = parse("(0,0)(1,1)").unwrap();
        assert_eq!(parent0(&term.columns, 1), Some(0));
        assert_eq!(parent1(&term.columns, 1), Some(0));

        let term = parse("(0,0)(1,0)").unwrap();
        assert_eq!(parent0(&term.columns, 1), Some(0));
        assert_eq!(parent1(&term.columns, 1), None);
    }

    #[test]
    fn compares_lexicographically() {
        assert_eq!(parse("(0,0)(1,0)").unwrap().compare(&parse("(0,0)(1,1)").unwrap()), Ordering::Less);
        assert_eq!(parse("(0,0)(1,1)").unwrap().compare(&parse("(0,0)(1,0)").unwrap()), Ordering::Greater);
        assert_eq!(parse("(0,0)(1,1)").unwrap().compare(&parse("(0,0)(1,1)(0,0)").unwrap()), Ordering::Less);
    }

    #[test]
    fn expands_to_expected_samples() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let term = parse("(0,0)(1,1)").unwrap();
        let FsOutcome::Expanded(first) = expand(&term, 0, &mut budget, &mut trace).unwrap()
        else {
            panic!("expected an expansion");
        };
        assert_eq!(first.display(), "(0,0)");

        let FsOutcome::Expanded(second) = expand(&term, 1, &mut budget, &mut trace).unwrap()
        else {
            panic!("expected an expansion");
        };
        assert_eq!(second.display(), "(0,0)(1,0)");

        let FsOutcome::Expanded(third) = expand(&term, 2, &mut budget, &mut trace).unwrap()
        else {
            panic!("expected an expansion");
        };
        assert_eq!(third.display(), "(0,0)(1,0)(2,0)");
    }

    #[test]
    fn last_zero_column_deletes_itself() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let term = parse("(0,0)(1,1)(0,0)").unwrap();
        let FsOutcome::Expanded(result) = expand(&term, 0, &mut budget, &mut trace).unwrap()
        else {
            panic!("expected an expansion");
        };
        assert_eq!(result.display(), "(0,0)(1,1)");
    }

    #[test]
    fn one_column_terms_are_not_applicable() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let term = parse("(0,0)").unwrap();
        assert!(matches!(expand(&term, 0, &mut budget, &mut trace).unwrap(), FsOutcome::NotApplicable(_)));
    }

    #[test]
    fn expansion_records_the_copied_columns() {
        let term = parse("(0,0)(1,1)").unwrap();
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&term, 1, &mut budget, &mut trace).unwrap()
        else {
            panic!("expected an expansion");
        };
        let record = expansion_record(&term, 1, &result).unwrap();
        assert_eq!(record.row, 1);
        assert_eq!(record.parent, 0);
        assert_eq!(record.good, Vec::<String>::new());
        assert_eq!(record.bad, vec!["(0,0)"]);
        assert_eq!(record.copies, 2);
        assert_eq!(record.added, vec!["(0,0)", "(1,0)"]);
        assert_eq!(record.result, "(0,0)(1,0)");
    }

    #[test]
    fn every_small_reduced_term_expands_strictly_and_stays_reduced() {
        let mut all: Vec<Pss> = vec![Pss::zero()];
        let mut frontier: Vec<Vec<[u32; 2]>> = vec![vec![[0, 0]]];
        for _ in 0..3 {
            let mut next = Vec::new();
            for columns in &frontier {
                let last = *columns.last().unwrap();
                let limit = last[0].max(last[1]) + 1;
                for row in 0..2u32 {
                    for value in 0..=limit {
                        let mut candidate = columns.clone();
                        let mut column = last;
                        column[row as usize] = value;
                        candidate.push(column);
                        next.push(candidate);
                    }
                }
            }
            for columns in &next {
                let term = Pss { columns: columns.clone() };
                if term.is_reduced() {
                    all.push(term);
                }
            }
            frontier = next;
        }
        for term in all.into_iter().filter(|term| term.columns.len() > 1) {
            let last = *term.columns.last().unwrap();
            if last == [0, 0] {
                continue;
            }
            let mut previous: Option<Pss> = None;
            for index in 0..3 {
                let mut budget = Budget::new(100_000);
                let mut trace = Vec::new();
                let FsOutcome::Expanded(result) = expand(&term, index, &mut budget, &mut trace).unwrap()
                else {
                    panic!("expected an expansion for {}", term.display());
                };
                assert!(result.is_reduced(), "{}[{index}] is not reduced: {}", term.display(), result.display());
                assert_eq!(term.compare(&result), Ordering::Greater, "{}[{index}] must be smaller", term.display());
                if let Some(previous) = &previous {
                    assert_eq!(previous.compare(&result), Ordering::Less, "{}[{index}] must increase", term.display());
                }
                previous = Some(result);
            }
        }
    }

    #[test]
    fn budget_caps_large_expansions() {
        let mut budget = Budget::new(1);
        let mut trace = Vec::new();
        let term = parse("(0,0)(1,1)").unwrap();
        assert_eq!(expand(&term, 10, &mut budget, &mut trace).unwrap_err().code, ErrorCode::BudgetExhausted);
    }
}
