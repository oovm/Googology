//! Pair Sequence System (PSS), two-row subdomain.
//!
//! The representation, the parent relation, the predecessor and the
//! fundamental sequence follow the formalization "ペア数列の停止性" by
//! p進大好きbot (2024), sections 5.1–5.3. This build accepts exactly the
//! reduced pair sequences characterized by conditions (A) and (B) of section
//! 6.6. No ordinal value is registered for this fragment.

use std::cmp::Ordering;

/// Version of this notation ruleset.
pub const VERSION: &str = "1";

use serde::Serialize;

use googology_types::{
    budget::Budget,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep},
};

/// A pair-sequence term: columns of two natural numbers.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Pss {
    /// Columns in order. Each column is `[row 0, row 1]`.
    pub columns: Vec<[u32; 2]>,
}

impl Pss {
    /// The zero term `((0,0))`.
    pub fn zero() -> Self {
        Self { columns: vec![[0, 0]] }
    }

    /// Canonical parenthesized text.
    pub fn display(&self) -> String {
        self.columns.iter().map(|column| format!("({},{})", column[0], column[1])).collect()
    }

    /// Lexicographic comparison: columns first, then length.
    ///
    /// This is the notation order declared for the reduced fragment; it is not
    /// an ordinal-value comparison.
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.columns.iter().zip(other.columns.iter()) {
            match left.cmp(right) {
                Ordering::Equal => continue,
                ordering => return ordering,
            }
        }
        self.columns.len().cmp(&other.columns.len())
    }

    /// Describes the first violation of the reduced-form conditions, if any.
    ///
    /// Condition (A): whenever a column has a row parent, its entry is the
    /// parent entry plus one. Condition (B): a column without a row-0 parent
    /// has equal entries. Both are the characterization of `RTPS` in section
    /// 6.6 of the source formalization.
    pub fn reduced_violation(&self) -> Option<String> {
        for (index, column) in self.columns.iter().enumerate() {
            if let Some(parent) = parent0(&self.columns, index) {
                let expected = u64::from(self.columns[parent][0]) + 1;
                if expected != u64::from(column[0]) {
                    return Some(format!(
                        "column {index} has row-0 parent {parent} with entry {}, but condition (A) needs entry {expected}, found {}",
                        self.columns[parent][0], column[0]
                    ));
                }
            } else if column[0] != column[1] {
                return Some(format!(
                    "column {index} has no row-0 parent, so condition (B) needs equal entries, found ({},{})",
                    column[0], column[1]
                ));
            }
            if let Some(parent) = parent1(&self.columns, index) {
                let expected = u64::from(self.columns[parent][1]) + 1;
                if expected != u64::from(column[1]) {
                    return Some(format!(
                        "column {index} has row-1 parent {parent} with entry {}, but condition (A) needs entry {expected}, found {}",
                        self.columns[parent][1], column[1]
                    ));
                }
            }
        }
        None
    }

    /// Whether the term satisfies the reduced-form conditions (A) and (B).
    pub fn is_reduced(&self) -> bool {
        self.reduced_violation().is_none()
    }
}

/// Parent of a column in row 0.
///
/// The rightmost earlier column with a strictly smaller entry satisfies the
/// `<Next` condition of section 5.1: every column between the two has an entry
/// at least as large as the target.
pub fn parent0(columns: &[[u32; 2]], index: usize) -> Option<usize> {
    if index == 0 {
        return None;
    }
    (0..index).rev().find(|&candidate| columns[candidate][0] < columns[index][0])
}

/// Whether `(0, earlier) <=_M (0, later)` holds in row 0.
///
/// `<=_M` is the reflexive chain relation of section 5.1: a one-element chain
/// gives `(0,j) <=_M (0,j)`, and a longer chain is a sequence of `<Next_M`
/// links. Row 0 has at most one parent per column, so the chain is the parent
/// chain.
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

/// Parent of a column in row 1.
///
/// The rightmost candidate that is smaller, related to the target through
/// `<=_M` in row 0, and separated from it by no smaller related entry.
pub fn parent1(columns: &[[u32; 2]], index: usize) -> Option<usize> {
    if index == 0 {
        return None;
    }
    (0..index).rev().find(|&candidate| columns[candidate][1] < columns[index][1] && le0(columns, candidate, index))
}

/// Parses a pair sequence.
pub fn parse(text: &str) -> Result<Pss> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(GogError::new(ErrorCode::InputEmpty, "a pair sequence term is required"));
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
            return Err(GogError::new(ErrorCode::PssInvalidTerm, format!("expected `(` at character {}", position + 1)));
        }
        position += 1;
        let mut values: Vec<u32> = Vec::new();
        loop {
            while position < chars.len() && chars[position].is_whitespace() {
                position += 1;
            }
            if position >= chars.len() {
                return Err(GogError::new(ErrorCode::PssInvalidTerm, "unclosed column"));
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
                return Err(GogError::new(
                    ErrorCode::PssInvalidTerm,
                    format!("expected a column entry at character {}", position + 1),
                ));
            }
            let raw: String = chars[start..position].iter().collect();
            let value = raw
                .parse::<u32>()
                .map_err(|_| GogError::new(ErrorCode::PssTooLarge, format!("pair entry `{raw}` does not fit u32")))?;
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
            return Err(GogError::new(ErrorCode::PssInvalidTerm, format!("expected `,` or `)` at character {}", position + 1)));
        }
        if values.len() != 2 {
            return Err(GogError::new(
                ErrorCode::PssInvalidTerm,
                format!("a pair-sequence column needs exactly two entries, found {}", values.len()),
            ));
        }
        columns.push([values[0], values[1]]);
    }

    if columns.is_empty() {
        return Err(GogError::new(ErrorCode::PssInvalidTerm, "a pair sequence needs at least one column or the literal `0`"));
    }
    let term = Pss { columns };
    if let Some(violation) = term.reduced_violation() {
        return Err(GogError::new(
            ErrorCode::PssOutOfDomain,
            format!("this build implements reduced pair sequences only; {violation}"),
        ));
    }
    Ok(term)
}

/// Structured record of one fundamental-sequence expansion.
#[derive(Debug, Clone, Serialize)]
pub struct ExpansionRecord {
    /// Highest positive row of the last column.
    pub row: usize,
    /// Parent column used by the rule.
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

/// Describes the good part, bad part, copies and added columns of one expansion.
pub fn expansion_record(term: &Pss, index: u64, result: &Pss) -> Option<ExpansionRecord> {
    let last_index = term.columns.len().checked_sub(1)?;
    let last = term.columns[last_index];
    if last == [0, 0] {
        return None;
    }
    let row = if last[1] > 0 { 1 } else { 0 };
    let parent = if row == 1 { parent1(&term.columns, last_index)? } else { parent0(&term.columns, last_index)? };
    let good = term.columns[..parent].iter().map(|column| format!("({},{})", column[0], column[1])).collect::<Vec<_>>();
    let bad =
        term.columns[parent..last_index].iter().map(|column| format!("({},{})", column[0], column[1])).collect::<Vec<_>>();
    let copies = index.checked_add(1)?;
    let added = result.columns[parent..].iter().map(|column| format!("({},{})", column[0], column[1])).collect();
    Some(ExpansionRecord { row, parent, good, bad, copies, added, result: result.display() })
}

/// Result of one PSS expansion.
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// The expansion produced a proper predecessor.
    Expanded(Pss),
    /// The rule does not apply to this term.
    NotApplicable(Reason),
}

/// Expands a reduced pair sequence at observation index `index` (zero based).
///
/// This is the recursive rule of section 5.3, with the one-based `n` written
/// as `index + 1`.
pub fn expand(term: &Pss, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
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
    let Some(parent) = parent else {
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
    trace.push(ReasoningStep {
        rule: "pss/fundamental-sequence@1".to_string(),
        statement: format!("expanded the last pair column at observation index {index}"),
        detail: Some(format!(
            "row {row} parent column {parent}; good part {} columns; bad part {} columns; {copies} copies; {}[{}] = {}",
            parent,
            last_index - parent,
            term.display(),
            index,
            result.display()
        )),
    });
    Ok(FsOutcome::Expanded(result))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_reduced_pair_sequences() {
        assert_eq!(parse("0").unwrap().display(), "(0,0)");
        assert_eq!(parse("(0,0)").unwrap().display(), "(0,0)");
        assert_eq!(parse("(0,0)(1,1)").unwrap().display(), "(0,0)(1,1)");
        assert_eq!(parse("(0,0)(1,0)(2,0)").unwrap().display(), "(0,0)(1,0)(2,0)");
        assert_eq!(parse("(0,0) (1,1)").unwrap().display(), "(0,0)(1,1)");
    }

    #[test]
    fn rejects_malformed_columns() {
        assert_eq!(parse("").unwrap_err().code, ErrorCode::InputEmpty);
        assert_eq!(parse("(0)").unwrap_err().code, ErrorCode::PssInvalidTerm);
        assert_eq!(parse("(0,0,0)").unwrap_err().code, ErrorCode::PssInvalidTerm);
        assert_eq!(parse("(0,0").unwrap_err().code, ErrorCode::PssInvalidTerm);
    }

    #[test]
    fn rejects_forms_outside_the_reduced_fragment() {
        assert_eq!(parse("(0,0)(2,0)").unwrap_err().code, ErrorCode::PssOutOfDomain);
        assert_eq!(parse("(0,0)(0,1)").unwrap_err().code, ErrorCode::PssOutOfDomain);
        assert_eq!(parse("(0,0)(1,1)(3,0)").unwrap_err().code, ErrorCode::PssOutOfDomain);
        let error = parse("(0,0)(0,1)").unwrap_err();
        assert!(error.message.contains("reduced"), "{}", error.message);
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
        let FsOutcome::Expanded(first) = expand(&term, 0, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(first.display(), "(0,0)");

        let FsOutcome::Expanded(second) = expand(&term, 1, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(second.display(), "(0,0)(1,0)");

        let FsOutcome::Expanded(third) = expand(&term, 2, &mut budget, &mut trace).unwrap() else {
            panic!("expected an expansion");
        };
        assert_eq!(third.display(), "(0,0)(1,0)(2,0)");
    }

    #[test]
    fn last_zero_column_deletes_itself() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let term = parse("(0,0)(1,1)(0,0)").unwrap();
        let FsOutcome::Expanded(result) = expand(&term, 0, &mut budget, &mut trace).unwrap() else {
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
        let FsOutcome::Expanded(result) = expand(&term, 1, &mut budget, &mut trace).unwrap() else {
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
                let FsOutcome::Expanded(result) = expand(&term, index, &mut budget, &mut trace).unwrap() else {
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
