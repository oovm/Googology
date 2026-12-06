//! Bashicu Matrix System, fourth official version (BM4), height-one subdomain.
//!
//! The matrix representation, all-zero bottom-row removal, lexicographic order
//! and expansion follow Definition 1.1 of the BM4 formalization. Taller arrays
//! are rejected explicitly instead of being approximated.

use std::cmp::Ordering;

/// Version of this notation ruleset.
pub const VERSION: &str = "1";

use serde::Serialize;

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep},
};

/// A matrix term: equal-height columns.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Matrix {
    /// Columns in order. Every column has the same height.
    pub columns: Vec<Vec<u32>>,
}

impl Matrix {
    /// Zero matrix.
    pub fn zero() -> Self {
        Self::default()
    }

    /// Whether this is the zero matrix.
    pub fn is_zero(&self) -> bool {
        self.columns.is_empty()
    }

    /// Height of the matrix.
    pub fn height(&self) -> usize {
        self.columns.first().map_or(0, Vec::len)
    }

    /// Removes all-zero bottom rows.
    pub fn normalize(&mut self) {
        loop {
            let Some(height) = self.columns.first().map(Vec::len) else {
                return;
            };
            if height == 0 {
                return;
            }
            if self.columns.iter().all(|column| column[height - 1] == 0) {
                for column in &mut self.columns {
                    column.pop();
                }
            } else {
                return;
            }
        }
    }

    /// Whether this term is a standard height-one form.
    ///
    /// The declared subdomain is the Primitive Sequence standard form: a
    /// height-one matrix starts with column 0 and each following entry is at
    /// most one greater than its predecessor. Height-zero matrices are finite
    /// ordinal terms produced by expansion and are always standard.
    pub fn is_standard(&self) -> bool {
        if self.columns.is_empty() {
            return true;
        }
        if self.height() == 0 {
            return true;
        }
        if self.height() != 1 || self.columns[0][0] != 0 {
            return false;
        }
        self.columns.windows(2).all(|pair| pair[1][0] <= pair[0][0].saturating_add(1))
    }

    /// Parent reference of every column under the height-one expansion rule.
    ///
    /// The parent of column `i` is the rightmost earlier column whose single
    /// entry is smaller. A zero column has the entry zero, so it can parent a
    /// positive column. The first column and columns with no smaller prefix
    /// have no parent. The returned vector is indexed by column.
    pub fn parents(&self) -> Vec<Option<usize>> {
        self.columns
            .iter()
            .enumerate()
            .map(|(index, column)| {
                let value = column.first().copied().unwrap_or(0);
                (0..index).rev().find(|&candidate| column_value(&self.columns[candidate]) < value)
            })
            .collect()
    }

    /// Compares matrices lexicographically, columns compared lexicographically.
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.columns.iter().zip(other.columns.iter()) {
            match left.cmp(right) {
                Ordering::Equal => continue,
                ordering => return ordering,
            }
        }
        self.columns.len().cmp(&other.columns.len())
    }

    /// Canonical parenthesized text.
    pub fn display(&self) -> String {
        if self.columns.is_empty() {
            return "0".to_string();
        }
        let mut text = String::new();
        for column in &self.columns {
            text.push('(');
            for (index, value) in column.iter().enumerate() {
                if index > 0 {
                    text.push(',');
                }
                text.push_str(&value.to_string());
            }
            text.push(')');
        }
        text
    }
}

/// Failure while parsing a BM4 matrix.
///
/// The typed variant owns its stable wire code and parameters. `Other` is the
/// transitional boundary for parse failures that still return a [`GogError`];
/// it delegates its diagnostic to the wrapped error instead of maintaining a
/// second code table.
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "bms")]
pub enum BmsParseError {
    /// A column declares a height outside the implemented height-one fragment.
    #[diagnostic(code = "unsupported-height")]
    UnsupportedHeight {
        /// Declared column height.
        actual: usize,
        /// Implemented column heights.
        supported: Vec<usize>,
    },
    /// A parse failure carried from the legacy error path.
    #[diagnostic(transparent)]
    Other(GogError),
}

impl From<BmsParseError> for GogError {
    fn from(error: BmsParseError) -> Self {
        match error {
            BmsParseError::Other(error) => error,
            error @ BmsParseError::UnsupportedHeight { .. } => {
                let report = DiagnosticReport::from(&error);
                let message = error.to_string();
                GogError::new(ErrorCode::BmsOutOfDomain, message).with_diagnostic(report)
            }
        }
    }
}

/// Parses a BM4 height-one matrix.
///
/// The declared height is checked before normalization so the bindings can
/// report `bms/unsupported-height` with the actual and supported heights.
pub fn parse(text: &str) -> std::result::Result<Matrix, BmsParseError> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(BmsParseError::Other(GogError::new(ErrorCode::InputEmpty, "a matrix term is required")));
    }
    if trimmed == "0" {
        return Ok(Matrix::zero());
    }

    let chars: Vec<char> = trimmed.chars().collect();
    let mut pos = 0;
    let mut columns: Vec<Vec<u32>> = Vec::new();
    while pos < chars.len() {
        while pos < chars.len() && (chars[pos].is_whitespace() || chars[pos] == ',') {
            pos += 1;
        }
        if pos >= chars.len() {
            break;
        }
        if chars[pos] != '(' {
            return Err(BmsParseError::Other(GogError::new(
                ErrorCode::BmsInvalidTerm,
                format!("expected `(` at character {}", pos + 1),
            )));
        }
        pos += 1;
        let mut values: Vec<u32> = Vec::new();
        loop {
            while pos < chars.len() && chars[pos].is_whitespace() {
                pos += 1;
            }
            if pos >= chars.len() {
                return Err(BmsParseError::Other(GogError::new(ErrorCode::BmsInvalidTerm, "unclosed column")));
            }
            if chars[pos] == ')' {
                pos += 1;
                break;
            }
            let start = pos;
            while pos < chars.len() && chars[pos].is_ascii_digit() {
                pos += 1;
            }
            if start == pos {
                return Err(BmsParseError::Other(GogError::new(
                    ErrorCode::BmsInvalidTerm,
                    format!("expected a column entry at character {}", pos + 1),
                )));
            }
            let raw: String = chars[start..pos].iter().collect();
            let value = raw.parse::<u32>().map_err(|_| {
                BmsParseError::Other(GogError::new(
                    ErrorCode::BmsValueOutOfRange,
                    format!("matrix entry `{raw}` does not fit u32"),
                ))
            })?;
            values.push(value);
            while pos < chars.len() && chars[pos].is_whitespace() {
                pos += 1;
            }
            if pos < chars.len() && chars[pos] == ',' {
                pos += 1;
                continue;
            }
            if pos < chars.len() && chars[pos] == ')' {
                pos += 1;
                break;
            }
            return Err(BmsParseError::Other(GogError::new(
                ErrorCode::BmsInvalidTerm,
                format!("expected `,` or `)` at character {}", pos + 1),
            )));
        }
        if values.len() > 1 {
            return Err(BmsParseError::UnsupportedHeight { actual: values.len(), supported: vec![1] });
        }
        columns.push(values);
    }

    if columns.is_empty() {
        return Err(BmsParseError::Other(GogError::new(
            ErrorCode::BmsInvalidTerm,
            "a matrix needs at least one column or the literal `0`",
        )));
    }
    let height = columns[0].len();
    if columns.iter().any(|column| column.len() != height) {
        return Err(BmsParseError::Other(GogError::new(
            ErrorCode::BmsHeightMismatch,
            "all columns in a matrix must have the same height",
        )));
    }
    let mut matrix = Matrix { columns };
    matrix.normalize();
    if !matrix.is_standard() {
        return Err(BmsParseError::Other(GogError::new(
            ErrorCode::BmsOutOfDomain,
            "standard height-one forms start with column 0 and each following entry is at most one greater than the previous entry",
        )));
    }
    let values: Vec<i64> = matrix.columns.iter().map(|column| i64::from(column.first().copied().unwrap_or(0))).collect();
    if !values.is_empty() {
        let standard = standardize_values(&values);
        if standard != values {
            return Err(BmsParseError::Other(GogError::new(
                ErrorCode::BmsOutOfDomain,
                format!(
                    "the matrix is not the canonical primitive-sequence form; its canonical form is {}",
                    display_values(&standard)
                ),
            )));
        }
    }
    Ok(matrix)
}

fn display_values(values: &[i64]) -> String {
    values.iter().map(|value| format!("({value})")).collect()
}

fn column_value(column: &[u32]) -> u32 {
    column.first().copied().unwrap_or(0)
}

fn column_text(column: &[u32]) -> String {
    let values = column.iter().map(u32::to_string).collect::<Vec<_>>().join(",");
    format!("({values})")
}

/// Structured record of one height-one expansion.
#[derive(Debug, Clone, Serialize)]
pub struct ExpansionRecord {
    /// Parent column of the last column.
    pub parent: usize,
    /// Columns before the parent, unchanged.
    pub good: Vec<String>,
    /// Columns copied by the rule.
    pub bad: Vec<String>,
    /// Number of appended bad-part copies.
    pub copies: u64,
    /// Appended columns in order.
    pub added: Vec<String>,
    /// Canonical result.
    pub result: String,
}

/// Finds the 0-parent of the last column, when the matrix is a limit term.
pub fn find_parent(matrix: &Matrix) -> Option<usize> {
    let last_index = matrix.columns.len().checked_sub(1)?;
    let last = &matrix.columns[last_index];
    if last.is_empty() {
        return None;
    }
    (0..last_index).rev().find(|&candidate| column_value(&matrix.columns[candidate]) < last[0])
}

/// Describes the good part, bad part, copies and added columns of one expansion.
pub fn expansion_record(matrix: &Matrix, index: u64, result: &Matrix) -> Option<ExpansionRecord> {
    let last_index = matrix.columns.len().checked_sub(1)?;
    let parent = find_parent(matrix)?;
    let good = matrix.columns[..parent].iter().map(|column| column_text(column)).collect::<Vec<_>>();
    let bad = matrix.columns[parent..last_index].iter().map(|column| column_text(column)).collect::<Vec<_>>();
    let copies = index.checked_add(1)?;
    let mut added = Vec::new();
    for _ in 0..copies {
        added.extend(bad.iter().cloned());
    }
    Some(ExpansionRecord { parent, good, bad, copies, added, result: result.display() })
}

/// Expands a BM4 height-one matrix at observation index `index`.
pub fn expand(matrix: &Matrix, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    let Some(last_index) = matrix.columns.len().checked_sub(1) else {
        return Ok(FsOutcome::NotApplicable(Reason::new(
            "rule/not-applicable",
            "the zero matrix has no fundamental sequence at observation index",
        )));
    };
    let last = &matrix.columns[last_index];
    if last.is_empty() {
        return Ok(FsOutcome::NotApplicable(Reason::new(
            "rule/not-applicable",
            "a finite ordinal matrix has no fundamental sequence at observation index",
        )));
    }
    let Some(parent) = find_parent(matrix) else {
        return Ok(FsOutcome::NotApplicable(Reason::new(
            "rule/not-applicable",
            "the last column has no 0-parent, so this matrix is a successor or a non-limit term",
        )));
    };

    let good = matrix.columns[..parent].to_vec();
    let bad = matrix.columns[parent..last_index].to_vec();
    let copies = index.checked_add(1).ok_or_else(|| {
        GogError::new(ErrorCode::BudgetExhausted, "observation index is too large for the expansion copy count")
    })?;
    let cost = copies
        .checked_mul(bad.len() as u64)
        .ok_or_else(|| GogError::new(ErrorCode::BudgetExhausted, "expansion size exceeds u64 units"))?;
    budget.spend(cost)?;

    let mut columns = good;
    for _ in 0..copies {
        columns.extend(bad.iter().cloned());
    }
    let mut result = Matrix { columns };
    result.normalize();
    trace.push(ReasoningStep {
        rule: "bms/fundamental-sequence@1".to_string(),
        statement: format!("expanded the last column at index {index}"),
        detail: Some(format!(
            "0-parent column {parent}; good part {} columns; bad part {} columns; {copies} copies; {}[{}] = {}",
            parent,
            bad.len(),
            matrix.display(),
            index,
            result.display()
        )),
    });
    Ok(FsOutcome::Expanded(result))
}

/// Result of one BM4 expansion.
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// The expansion produced a smaller matrix.
    Expanded(Matrix),
    /// The rule does not apply to this matrix.
    NotApplicable(Reason),
}

/// One pass of the standard-form normalization used by Fish's primitive-sequence analyzer.
///
/// Source: <https://github.com/kyodaisuu/primseq>, function `stand`.
fn standardize_once(sequence: &[i64]) -> Vec<i64> {
    let mut standard: Vec<i64> = Vec::new();
    let mut next_offset = sequence[0];
    let mut previous = 0i64;
    for index in 0..sequence.len() {
        let offset = next_offset;
        let mut value = sequence[index] - offset;
        if value < 0 {
            value = 0;
            next_offset = sequence[index];
        }
        if value == previous {
            if index == 0 {
                standard.push(0);
            } else {
                standard.push(standard[index - 1]);
            }
        }
        if value > previous {
            standard.push(standard[index - 1] + 1);
        }
        if value < previous {
            for earlier in (0..index).rev() {
                if value == sequence[earlier] - offset {
                    standard.push(standard[earlier]);
                    break;
                }
                if value > sequence[earlier] - offset {
                    standard.push(standard[earlier] + 1);
                    break;
                }
            }
        }
        previous = value;
    }
    if standard.len() < 2 {
        return standard;
    }
    let mut index = standard.len() - 1;
    while index > 1 {
        index -= 1;
        if standard[index - 1] == standard[index] {
            for later in index..standard.len() {
                if standard[later] < standard[index] {
                    break;
                }
                if standard[later] > standard[index] {
                    standard =
                        if index == 1 { standard[1..].to_vec() } else { [&standard[..index - 1], &standard[index..]].concat() };
                    break;
                }
            }
            if index >= standard.len() {
                break;
            }
        }
        if index < standard.len() && standard[index - 1] > standard[index] {
            let target = standard[index];
            let mut split = None;
            for earlier in (0..index).rev() {
                if standard[earlier] == target {
                    split = Some(earlier);
                    break;
                }
            }
            if let Some(split) = split {
                let left = standard[split..index].to_vec();
                let right = standard[index..].to_vec();
                let padding: Vec<i64> = (0..left[0]).collect();
                let padded = [padding.clone(), left.clone()].concat();
                let normalized = standardize_values(&padded);
                if padded != normalized {
                    return [&standard[..split], &normalized[left[0] as usize..], &right].concat();
                }
                let mut found = false;
                let mut equal = true;
                for offset in 0..left.len() {
                    if right.len() < offset + 1 {
                        continue;
                    }
                    if left[offset] < right[offset] {
                        found = true;
                    }
                    if left[offset] > right[offset] {
                        equal = false;
                        break;
                    }
                }
                if equal && !found && left.len() < right.len() && right[left.len()] > right[0] {
                    found = true;
                }
                if found {
                    if split == 0 {
                        return right;
                    }
                    standard = [&standard[..split], &right].concat();
                    index = split;
                }
            }
        }
    }
    standard
}

/// Normalizes a height-one value list to the canonical Primitive Sequence form.
///
/// The algorithm is Fish's `standard` conversion: redundant zeros and
/// absorbed sums are rewritten until the length is stable.
pub fn standardize_values(sequence: &[i64]) -> Vec<i64> {
    if sequence.is_empty() {
        return Vec::new();
    }
    let mut current = sequence.to_vec();
    let mut standard = standardize_once(&current);
    while standard.len() < current.len() {
        current = standard;
        standard = standardize_once(&current);
    }
    standard
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_and_normalizes_height_one_matrices() {
        assert_eq!(parse("(0)(1)(2)").unwrap().display(), "(0)(1)(2)");
        assert_eq!(parse("(0)").unwrap().display(), "()");
        assert_eq!(parse("(0)(0)").unwrap().display(), "()()");
        assert_eq!(parse("0").unwrap().display(), "0");
    }

    #[test]
    fn rejects_taller_matrices() {
        match parse("(0,1)(1,1)").unwrap_err() {
            BmsParseError::UnsupportedHeight { actual, supported } => {
                assert_eq!(actual, 2);
                assert_eq!(supported, vec![1]);
            }
            other => panic!("expected an unsupported-height failure, got `{other}`"),
        }
        assert_eq!(GogError::from(parse("(0,1)(1,1)").unwrap_err()).code, ErrorCode::BmsOutOfDomain);
    }

    #[test]
    fn unsupported_heights_carry_a_structured_diagnostic() {
        let error = BmsParseError::UnsupportedHeight { actual: 3, supported: vec![1] };
        let report = DiagnosticReport::from(&error);
        assert_eq!(report.code, "bms/unsupported-height");
        assert_eq!(
            serde_json::to_value(&report).unwrap(),
            serde_json::json!({
                "code": "bms/unsupported-height",
                "params": { "actual": 3, "supported": [1] },
            })
        );
        assert_eq!(GogError::from(error).diagnostic.unwrap().code, "bms/unsupported-height");
    }

    #[test]
    fn rejects_nonstandard_forms() {
        assert_eq!(GogError::from(parse("(1)").unwrap_err()).code, ErrorCode::BmsOutOfDomain);
        assert_eq!(GogError::from(parse("(0)(2)").unwrap_err()).code, ErrorCode::BmsOutOfDomain);
        assert_eq!(GogError::from(parse("(0)(1)(3)").unwrap_err()).code, ErrorCode::BmsOutOfDomain);
        assert!(parse("(0)(1)(2)(1)").is_ok());
        let error = GogError::from(parse("(0)(0)(1)").unwrap_err());
        assert_eq!(error.code, ErrorCode::BmsOutOfDomain);
        assert!(error.message.contains("canonical"), "{}", error.message);
        assert_eq!(parse("(0)(1)(1)(0)(1)").unwrap().display(), "(0)(1)(1)(0)(1)");
    }

    #[test]
    fn parent_references_follow_the_height_one_rule() {
        let matrix = parse("(0)(1)(2)(1)").unwrap();
        assert_eq!(matrix.parents(), vec![None, Some(0), Some(1), Some(0)]);
        assert_eq!(parse("(0)(1)(1)").unwrap().parents(), vec![None, Some(0), Some(0)]);
        assert_eq!(parse("(0)(1)(0)(1)").unwrap().parents(), vec![None, Some(0), None, Some(2)]);
    }

    #[test]
    fn interior_zero_columns_can_parent_the_last_column() {
        let matrix = parse("(0)(1)(0)(1)").unwrap();
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&matrix, 0, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(result.display(), "(0)(1)(0)");
    }

    #[test]
    fn normalized_empty_columns_have_no_parent() {
        assert_eq!(parse("(0)(0)").unwrap().parents(), vec![None, None]);
        assert_eq!(parse("0").unwrap().parents(), Vec::<Option<usize>>::new());
    }

    #[test]
    fn compares_lexicographically() {
        assert_eq!(parse("(0)(1)").unwrap().compare(&parse("(0)(1)(1)").unwrap()), Ordering::Less);
        assert_eq!(parse("(0)(1)(2)").unwrap().compare(&parse("(0)(1)(1)").unwrap()), Ordering::Greater);
        assert_eq!(parse("(0)(1)").unwrap().compare(&parse("(0)(1)").unwrap()), Ordering::Equal);
    }

    #[test]
    fn expands_to_expected_samples() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(first) = expand(&parse("(0)(1)").unwrap(), 0, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(first.display(), "()");

        let FsOutcome::Expanded(second) = expand(&parse("(0)(1)").unwrap(), 1, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(second.display(), "()()");

        let FsOutcome::Expanded(third) = expand(&parse("(0)(1)(2)").unwrap(), 2, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(third.display(), "(0)(1)(1)(1)");
    }

    #[test]
    fn expansion_records_the_copied_columns() {
        let matrix = parse("(0)(1)(2)").unwrap();
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&matrix, 1, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        let record = expansion_record(&matrix, 1, &result).unwrap();
        assert_eq!(record.parent, 1);
        assert_eq!(record.good, vec!["(0)"]);
        assert_eq!(record.bad, vec!["(1)"]);
        assert_eq!(record.copies, 2);
        assert_eq!(record.added, vec!["(1)", "(1)"]);
        assert_eq!(record.result, "(0)(1)(1)");
    }

    #[test]
    fn every_small_standard_form_expands_strictly_and_stays_standard() {
        let mut all = vec![Vec::<u8>::new()];
        let mut frontier = vec![Vec::<u8>::new()];
        for _ in 0..6 {
            let mut next = Vec::new();
            for sequence in &frontier {
                let max = sequence.last().map_or(0, |value| value + 1);
                for value in 0..=max {
                    let mut candidate = sequence.clone();
                    candidate.push(value);
                    next.push(candidate);
                }
            }
            all.extend(next.iter().cloned());
            frontier = next;
        }
        for values in all.into_iter().filter(|values| !values.is_empty() && values.iter().any(|value| *value > 0)) {
            let numeric: Vec<i64> = values.iter().map(|value| i64::from(*value)).collect();
            if standardize_values(&numeric) != numeric {
                continue;
            }
            let text = values.iter().map(|value| format!("({value})")).collect::<String>();
            let matrix = parse(&text).unwrap();
            assert_eq!(matrix.display(), text);
            assert!(matrix.is_standard());
            let limit = values.last().copied().unwrap_or(0) > 0;
            let mut previous: Option<Matrix> = None;
            for index in 0..3 {
                let mut budget = Budget::new(100_000);
                let mut trace = Vec::new();
                let outcome = expand(&matrix, index, &mut budget, &mut trace).unwrap();
                if !limit {
                    assert!(matches!(outcome, FsOutcome::NotApplicable(_)), "the successor {text} expanded at {index}");
                    continue;
                }
                let FsOutcome::Expanded(result) = outcome else {
                    panic!("expected an expansion for {text} at {index}");
                };
                assert!(result.is_standard(), "{text}[{index}] is not standard");
                let result_values: Vec<i64> =
                    result.columns.iter().map(|column| i64::from(column.first().copied().unwrap_or(0))).collect();
                assert_eq!(standardize_values(&result_values), result_values, "{text}[{index}] is not canonical");
                assert_eq!(matrix.compare(&result), Ordering::Greater, "{text}[{index}] must be smaller");
                if let Some(previous) = &previous {
                    assert_eq!(previous.compare(&result), Ordering::Less, "{text}[{index}] must increase");
                }
                previous = Some(result);
            }
        }
    }

    #[test]
    fn successors_are_not_applicable() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        assert!(matches!(expand(&parse("(0)(0)").unwrap(), 0, &mut budget, &mut trace).unwrap(), FsOutcome::NotApplicable(_)));
        assert!(matches!(
            expand(&parse("(0)(1)(0)").unwrap(), 0, &mut budget, &mut trace).unwrap(),
            FsOutcome::NotApplicable(_)
        ));
    }

    #[test]
    fn budget_caps_large_expansions() {
        let mut budget = Budget::new(4);
        let mut trace = Vec::new();
        assert_eq!(
            expand(&parse("(0)(1)").unwrap(), 10, &mut budget, &mut trace).unwrap_err().code,
            ErrorCode::BudgetExhausted
        );
    }
}
