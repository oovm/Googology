//! Primitive Sequence System（PrSS），一行规范原始序列。
//!
//! 输入域：以 1 开头的正整数词，首项为 1 且后项不超过前项加一；
//! 单独的 `0` 表示空词。展开遵循末项找最近的严格较小项作为父项、
//! 原样复制坏部 `index + 1` 份（保留原块一份并另写 `index` 份）并删去末项；
//! 没有父项时只删尾。与 BM4 一行规范形偏移一后在这个共同域上逐项一致，
//! 但本系统保留自己的规则 id、记录与输入域。

use std::cmp::Ordering;

use serde::Serialize;

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// 本记法规则集的版本。
pub const VERSION: &str = "1";

/// 一个原始序列词允许的最大项数。
pub const MAX_ENTRIES: usize = 4096;

/// 一次展开后允许的最大项数。
pub const MAX_EXPANDED_ENTRIES: u64 = 100_000;

/// 已解析的原始序列为何不在规范域内。
#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum PrssDomainReason {
    /// 首项不是 1。
    FirstNotOne {
        /// 写出的首项。
        found: u64,
    },
    /// 某个位置写成了零。
    ZeroEntry {
        /// 从零开始的列索引。
        column: usize,
    },
    /// 后项超过前项加一。
    StepTooLarge {
        /// 从零开始的列索引。
        column: usize,
        /// 前一项的值。
        previous: u64,
        /// 规范形式所允许的最大值。
        expected: u64,
        /// 写出的值。
        found: u64,
    },
}

/// 解析原始序列时的失败。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "prss")]
pub enum PrssParseError {
    /// 输入为空。
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    /// 某字符不符合预期语法。
    InvalidTerm {
        /// 从 1 开始的字符位置。
        position: usize,
        /// 解析器所期望的内容。
        expected: String,
    },
    /// 某个数值条目超出 `u64` 范围。
    ValueOutOfRange {
        /// 被拒绝的条目。
        entry: String,
    },
    /// 该项超出规范原始序列域。
    OutOfDomain {
        /// 机器可读的原因。
        reason: PrssDomainReason,
    },
    /// 词长超出硬性上限。
    TooLarge {
        /// 项数上限。
        limit: usize,
    },
}

impl PrssParseError {
    /// 过渡性 [`GogError`] 边界携带的旧版代码。
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::InvalidTerm { .. } => ErrorCode::PrssInvalidTerm,
            Self::ValueOutOfRange { .. } => ErrorCode::PrssValueOutOfRange,
            Self::OutOfDomain { .. } => ErrorCode::PrssOutOfDomain,
            Self::TooLarge { .. } => ErrorCode::PrssTooLarge,
        }
    }
}

impl From<PrssParseError> for GogError {
    fn from(error: PrssParseError) -> Self {
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

/// 原始序列项：以 1 开头的正整数词。
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Prss {
    /// 按顺序排列的项。
    pub entries: Vec<u64>,
}

impl Prss {
    /// 空词，写作 `0`。
    pub fn zero() -> Self {
        Self { entries: Vec::new() }
    }

    /// 规范的逗号分隔文本。
    pub fn display(&self) -> String {
        if self.entries.is_empty() {
            return "0".to_string();
        }
        self.entries.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
    }

    /// 字典序比较：先比较项，再比较长度。
    ///
    /// 这是本系统声明的记法序；不声称序数解释。
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.entries.iter().zip(other.entries.iter()) {
            match left.cmp(right) {
                Ordering::Equal => continue,
                ordering => return ordering,
            }
        }
        self.entries.len().cmp(&other.entries.len())
    }

    /// 某列在唯一一行中的父项：之前最近的严格较小项。
    pub fn parent(&self, column: usize) -> Option<usize> {
        (0..column).rev().find(|&candidate| self.entries[candidate] < self.entries[column])
    }
}

/// 解析规范原始序列。
pub fn parse(text: &str) -> std::result::Result<Prss, PrssParseError> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(PrssParseError::Empty);
    }
    if trimmed == "0" {
        return Ok(Prss::zero());
    }
    let chars: Vec<char> = trimmed.chars().collect();
    let mut position = 0usize;
    let mut entries: Vec<u64> = Vec::new();
    while position < chars.len() {
        while position < chars.len() && (chars[position].is_whitespace() || chars[position] == ',') {
            position += 1;
        }
        if position >= chars.len() {
            break;
        }
        let start = position;
        while position < chars.len() && chars[position].is_ascii_digit() {
            position += 1;
        }
        if start == position {
            return Err(PrssParseError::InvalidTerm {
                position: position + 1,
                expected: "a positive integer entry".to_string(),
            });
        }
        if position < chars.len() && !(chars[position].is_whitespace() || chars[position] == ',') {
            return Err(PrssParseError::InvalidTerm {
                position: position + 1,
                expected: "`,` or white space after an entry".to_string(),
            });
        }
        let raw: String = chars[start..position].iter().collect();
        let value = raw.parse::<u64>().map_err(|_| PrssParseError::ValueOutOfRange { entry: raw.clone() })?;
        if entries.len() >= MAX_ENTRIES {
            return Err(PrssParseError::TooLarge { limit: MAX_ENTRIES });
        }
        entries.push(value);
    }
    if entries.is_empty() {
        return Err(PrssParseError::InvalidTerm {
            position: 0,
            expected: "at least one entry or the literal `0`".to_string(),
        });
    }
    for (column, &entry) in entries.iter().enumerate() {
        if entry == 0 {
            return Err(PrssParseError::OutOfDomain { reason: PrssDomainReason::ZeroEntry { column } });
        }
    }
    if entries[0] != 1 {
        return Err(PrssParseError::OutOfDomain { reason: PrssDomainReason::FirstNotOne { found: entries[0] } });
    }
    for column in 1..entries.len() {
        let previous = entries[column - 1];
        let found = entries[column];
        let expected = previous.saturating_add(1);
        if found > expected {
            return Err(PrssParseError::OutOfDomain {
                reason: PrssDomainReason::StepTooLarge { column, previous, expected, found },
            });
        }
    }
    Ok(Prss { entries })
}

/// 一次基本列展开的结构化记录。
#[derive(Debug, Clone, Serialize)]
pub struct ExpansionRecord {
    /// 末项的父项；没有父项而只删尾时为空。
    pub root: Option<usize>,
    /// 决定复制块的唯一行（恒为 0）。
    pub active_row: usize,
    /// 坏部的宽度；删尾时为零。
    pub width: usize,
    /// 保留的列（父项之前）。
    pub good: Vec<String>,
    /// 被原样复制的坏部 `[parent, last)`。
    pub bad: Vec<String>,
    /// 追加的坏部副本总数（`index + 1`）。
    pub copies: u64,
    /// 被删去的末项文本。
    pub removed: Option<String>,
    /// 按顺序追加的列。
    pub added: Vec<String>,
    /// 规范结果。
    pub result: String,
}

/// 一次 PrSS 展开的结果。
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// 展开产生了一个更小的词。
    Expanded(Prss),
    /// 该规则不适用于此项。
    NotApplicable(Reason),
}

/// 在观察索引 `index`（从零开始）处展开规范原始序列。
pub fn expand_recorded(
    term: &Prss,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<(FsOutcome, Option<ExpansionRecord>)> {
    budget.spend(1)?;
    let Some(last) = term.entries.len().checked_sub(1) else {
        return Ok((
            FsOutcome::NotApplicable(Reason::new(
                "rule/not-applicable",
                "the empty primitive sequence denotes zero, so it has no fundamental sequence",
            )),
            None,
        ));
    };
    let removed = Some(term.entries[last].to_string());
    let Some(parent) = term.parent(last) else {
        let result = Prss { entries: term.entries[..last].to_vec() };
        trace.push(ReasoningStep::new(
            "prss/fundamental-sequence@1",
            StepKind::Expand,
            serde_json::json!({
                "root": serde_json::Value::Null,
                "from": term.display(),
                "index": index.to_string(),
                "to": result.display(),
            }),
        ));
        let record = ExpansionRecord {
            root: None,
            active_row: 0,
            width: 0,
            good: term.entries[..last].iter().map(u64::to_string).collect(),
            bad: Vec::new(),
            copies: 0,
            removed,
            added: Vec::new(),
            result: result.display(),
        };
        return Ok((FsOutcome::Expanded(result), Some(record)));
    };
    let copies = index
        .checked_add(1)
        .ok_or_else(|| GogError::new(ErrorCode::BudgetExhausted, "observation index is too large for the copy count"))?;
    let bad = &term.entries[parent..last];
    let width = bad.len();
    let cost = copies
        .checked_mul(u64::try_from(width).unwrap_or(u64::MAX))
        .ok_or_else(|| GogError::new(ErrorCode::PrssTooLarge, "expansion size exceeds u64 units"))?;
    let new_len = (parent as u64)
        .checked_add(cost)
        .ok_or_else(|| GogError::new(ErrorCode::PrssTooLarge, "expanded length exceeds u64 units"))?;
    if new_len > MAX_EXPANDED_ENTRIES {
        return Err(GogError::new(
            ErrorCode::PrssTooLarge,
            format!("the expanded sequence would exceed {MAX_EXPANDED_ENTRIES} entries"),
        ));
    }
    budget.spend(cost)?;
    let mut entries = term.entries[..parent].to_vec();
    for _ in 0..copies {
        entries.extend_from_slice(bad);
    }
    let result = Prss { entries };
    trace.push(ReasoningStep::new(
        "prss/fundamental-sequence@1",
        StepKind::Expand,
        serde_json::json!({
            "root": parent,
            "from": term.display(),
            "index": index.to_string(),
            "to": result.display(),
        }),
    ));
    let record = ExpansionRecord {
        root: Some(parent),
        active_row: 0,
        width,
        good: term.entries[..parent].iter().map(u64::to_string).collect(),
        bad: bad.iter().map(u64::to_string).collect(),
        copies,
        removed,
        added: result.entries[parent..].iter().map(u64::to_string).collect(),
        result: result.display(),
    };
    Ok((FsOutcome::Expanded(result), Some(record)))
}

/// 展开并丢弃结构化记录。
pub fn expand(term: &Prss, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    expand_recorded(term, index, budget, trace).map(|(outcome, _)| outcome)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expand_value(text: &str, index: u64) -> String {
        let term = parse(text).unwrap();
        let mut budget = Budget::new(100_000);
        let mut trace = Vec::new();
        match expand(&term, index, &mut budget, &mut trace).unwrap() {
            FsOutcome::Expanded(next) => next.display(),
            FsOutcome::NotApplicable(_) => "not-applicable".to_string(),
        }
    }

    #[test]
    fn parses_standard_primitive_sequences() {
        assert_eq!(parse("0").unwrap().display(), "0");
        assert_eq!(parse("1").unwrap().display(), "1");
        assert_eq!(parse("1, 2, 3").unwrap().display(), "1,2,3");
        assert_eq!(parse("1 2 1 2").unwrap().display(), "1,2,1,2");
    }

    #[test]
    fn rejects_forms_outside_the_standard_domain() {
        assert_eq!(GogError::from(parse("2,3").unwrap_err()).code, ErrorCode::PrssOutOfDomain);
        assert_eq!(GogError::from(parse("1,3").unwrap_err()).code, ErrorCode::PrssOutOfDomain);
        assert_eq!(GogError::from(parse("1,0").unwrap_err()).code, ErrorCode::PrssOutOfDomain);
        assert_eq!(GogError::from(parse("1,x").unwrap_err()).code, ErrorCode::PrssInvalidTerm);
        assert_eq!(googology_types::diagnostic::DiagnosticReport::from(&parse("1,3").unwrap_err()).code, "prss/out-of-domain");
    }

    #[test]
    fn expands_by_finding_the_nearest_parent_and_copying_verbatim() {
        assert_eq!(expand_value("1,2,3", 0), "1,2");
        assert_eq!(expand_value("1,2,3", 1), "1,2,2");
        assert_eq!(expand_value("1,2,3", 2), "1,2,2,2");
        // Multiple smaller candidates: the nearest candidate (column 2, value 1) is the parent.
        assert_eq!(expand_value("1,2,1,2", 0), "1,2,1");
        assert_eq!(expand_value("1,2,1,2", 1), "1,2,1,1");
        // Bad part wider than one: parent is column 1 (value 2), bad = [2, 3].
        assert_eq!(expand_value("1,2,3,3", 0), "1,2,3");
        assert_eq!(expand_value("1,2,3,3", 1), "1,2,3,2,3");
        // No parent: delete the tail.
        assert_eq!(expand_value("1,2,1", 0), "1,2");
        assert_eq!(expand_value("1,2,1", 2), "1,2");
        assert_eq!(expand_value("1", 2), "0");
        assert_eq!(expand_value("0", 0), "not-applicable");
    }

    #[test]
    fn records_root_good_bad_copies_and_removed_tail() {
        let term = parse("1,2,3,3").unwrap();
        let mut budget = Budget::new(1000);
        let mut trace = Vec::new();
        let (FsOutcome::Expanded(result), record) = expand_recorded(&term, 1, &mut budget, &mut trace).unwrap() else {
            panic!("expected expansion");
        };
        let record = record.unwrap();
        assert_eq!(record.root, Some(1));
        assert_eq!(record.active_row, 0);
        assert_eq!(record.width, 2);
        assert_eq!(record.good, vec!["1"]);
        assert_eq!(record.bad, vec!["2", "3"]);
        assert_eq!(record.copies, 2);
        assert_eq!(record.removed.as_deref(), Some("3"));
        assert_eq!(record.added, vec!["2", "3", "2", "3"]);
        assert_eq!(record.result, result.display());
        let delete_term = parse("1,2,1").unwrap();
        let (_, record) = expand_recorded(&delete_term, 0, &mut budget, &mut trace).unwrap();
        assert_eq!(record.unwrap().root, None);
    }

    #[test]
    fn matches_one_row_bm4_on_the_common_shifted_domain() {
        let mut words: Vec<Vec<u64>> = vec![vec![1]];
        for _ in 0..3 {
            let mut next = Vec::new();
            for word in &words {
                let last = *word.last().unwrap();
                for value in 1..=last + 1 {
                    if word.len() >= 4 {
                        continue;
                    }
                    let mut candidate = word.clone();
                    candidate.push(value);
                    next.push(candidate);
                }
            }
            words.extend(next);
        }
        let mut compared = 0usize;
        for word in words {
            let prss = Prss { entries: word.clone() };
            let text = word.iter().map(|value| format!("({})", value - 1)).collect::<String>();
            let Ok(matrix) = crate::bms::parse(&text) else {
                continue;
            };
            compared += 1;
            for index in 0..3u64 {
                let mut budget = Budget::new(1_000_000);
                let mut trace = Vec::new();
                let prss_out = expand(&prss, index, &mut budget, &mut trace).unwrap();
                let bms_out = crate::bms::expand(&matrix, index, &mut budget, &mut trace).unwrap();
                let bms_text = match bms_out {
                    crate::bms::FsOutcome::Expanded(result) => result,
                    crate::bms::FsOutcome::NotApplicable(_) => continue,
                };
                let expected: Vec<u64> = bms_text
                    .columns
                    .iter()
                    .map(|column| u64::from(column.first().copied().unwrap_or(0)) + 1)
                    .collect();
                match prss_out {
                    FsOutcome::Expanded(result) => assert_eq!(result.entries, expected, "{text}[{index}]"),
                    FsOutcome::NotApplicable(reason) => panic!("prss unexpectedly stopped for {text}: {reason:?}"),
                }
            }
        }
        assert!(compared > 5, "the shifted one-row BM4 domain must contain samples");
    }
}