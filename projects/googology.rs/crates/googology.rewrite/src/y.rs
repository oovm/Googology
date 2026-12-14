//! 0-Y numeric expansion over BM4 tapes.
//!
//! The term is a word of positive integers that starts with 1. Expansion
//! rebuilds the tape from the word, applies the block-copy instruction
//! `index` times and reads the tape back without the pending last column.
//! This is the rule of `Googology/Y/Zero.lean`: `mountain` reconstructs the
//! tape, `grow` inserts one copy and `word` reads it back.
//!
//! The declared domain is the written word itself. The cited formalization
//! generates a subset of these words from the seeds `[1,h+1]`; membership in
//! that generated subset is not decided here and no ordinal value is claimed.

use std::cmp::Ordering;

/// Version of this notation ruleset.
pub const VERSION: &str = "1";

/// Longest accepted word.
const MAX_WORD: usize = 4_096;
/// Largest accepted tape, counted in column rows.
const MAX_CELLS: usize = 100_000;
/// Largest accepted number of tape columns.
const MAX_COLUMNS: usize = 100_000;

use serde::Serialize;

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// One tape column: the absolute parent of every row below its height.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Column {
    parents: Vec<usize>,
}

impl Column {
    fn height(&self) -> usize {
        self.parents.len()
    }
}

/// A parsed 0-Y word. The empty word denotes zero.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ZeroY {
    /// Positive entries in order, starting with 1.
    pub entries: Vec<u64>,
}

impl ZeroY {
    /// Whether this word denotes zero.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Compares two words lexicographically; a proper prefix is smaller.
    pub fn compare(&self, other: &Self) -> Ordering {
        self.entries.cmp(&other.entries)
    }

    /// Canonical text. Zero prints as `0`.
    pub fn display(&self) -> String {
        if self.entries.is_empty() {
            return "0".to_string();
        }
        self.entries.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
    }
}

/// Why a parsed word lies outside the declared domain.
#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ZeroYDomainReason {
    /// The first entry must be 1.
    LeadingOne {
        /// The entry written first.
        found: u64,
    },
    /// Every entry must be positive.
    PositiveEntry {
        /// Zero-based position of the rejected entry.
        position: usize,
        /// The entry written at that position.
        found: u64,
    },
}

/// Failure while parsing a 0-Y word.
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "0y")]
pub enum ZeroYParseError {
    /// The input is empty.
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    /// A character does not fit the expected syntax.
    InvalidTerm {
        /// One-based character position, or zero when the whole input is meant.
        position: usize,
        /// What the parser expected.
        expected: String,
    },
    /// A numeric entry does not fit the representation.
    ValueOutOfRange {
        /// The rejected entry.
        entry: String,
    },
    /// The word has too many entries.
    TooLarge {
        /// Number of entries written.
        entries: usize,
        /// Largest accepted number of entries.
        limit: usize,
    },
    /// The word is outside the declared domain.
    OutOfDomain {
        /// Machine-readable reason.
        reason: ZeroYDomainReason,
    },
}

impl ZeroYParseError {
    /// Legacy code carried by the transitional [`GogError`] boundary.
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::InvalidTerm { .. } => ErrorCode::ZeroYInvalidTerm,
            Self::ValueOutOfRange { .. } => ErrorCode::ZeroYValueOutOfRange,
            Self::TooLarge { .. } => ErrorCode::ZeroYTooLarge,
            Self::OutOfDomain { .. } => ErrorCode::ZeroYOutOfDomain,
        }
    }
}

impl From<ZeroYParseError> for GogError {
    fn from(error: ZeroYParseError) -> Self {
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

/// Parses a comma- or whitespace-separated word of positive integers.
///
/// The single literal `0` is the empty word. Any other word must start with 1,
/// because a word that starts higher is not the reading of any tape column 0.
pub fn parse(text: &str) -> std::result::Result<ZeroY, ZeroYParseError> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(ZeroYParseError::Empty);
    }
    if trimmed == "0" {
        return Ok(ZeroY::default());
    }

    let chars: Vec<char> = trimmed.chars().collect();
    let mut entries: Vec<u64> = Vec::new();
    let mut position = 0;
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
            return Err(ZeroYParseError::InvalidTerm { position: position + 1, expected: "a decimal entry".to_string() });
        }
        let raw: String = chars[start..position].iter().collect();
        let value = raw.parse::<u64>().map_err(|_| ZeroYParseError::ValueOutOfRange { entry: raw.clone() })?;
        if value == 0 {
            return Err(ZeroYParseError::OutOfDomain {
                reason: ZeroYDomainReason::PositiveEntry { position: entries.len(), found: value },
            });
        }
        entries.push(value);
        if entries.len() > MAX_WORD {
            return Err(ZeroYParseError::TooLarge { entries: entries.len(), limit: MAX_WORD });
        }
        while position < chars.len() && (chars[position].is_whitespace() || chars[position] == ',') {
            position += 1;
        }
        if position < chars.len() && !chars[position].is_ascii_digit() {
            return Err(ZeroYParseError::InvalidTerm {
                position: position + 1,
                expected: "a comma, white space or the end of the word".to_string(),
            });
        }
    }
    if entries.is_empty() {
        return Err(ZeroYParseError::InvalidTerm {
            position: 0,
            expected: "at least one entry or the literal `0`".to_string(),
        });
    }
    if entries[0] != 1 {
        return Err(ZeroYParseError::OutOfDomain { reason: ZeroYDomainReason::LeadingOne { found: entries[0] } });
    }
    Ok(ZeroY { entries })
}

/// Result of one 0-Y expansion.
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// The instruction produced a lexicographically smaller word.
    Expanded(ZeroY),
    /// The word denotes zero, so no instruction applies.
    NotApplicable(Reason),
}

fn too_large(message: impl Into<String>) -> GogError {
    GogError::new(ErrorCode::ZeroYTooLarge, message)
}

/// Rebuilds the tape that reads as `word`, charging one unit per built row.
fn mountain(word: &[u64], budget: &mut Budget) -> Result<Vec<Column>> {
    let count = word.len();
    let mut columns: Vec<Column> = vec![Column { parents: Vec::new() }; count];
    let mut active = vec![true; count];
    let mut values = word.to_vec();
    let mut previous: Vec<usize> = (0..count).map(|index| index.saturating_sub(1)).collect();
    let mut cells = 0usize;

    loop {
        let parents = row_parents(&values, &previous);
        let mut extended = false;
        for index in 0..count {
            if !active[index] {
                continue;
            }
            match parents[index] {
                Some(parent) => {
                    columns[index].parents.push(parent);
                    cells += 1;
                    if cells > MAX_CELLS {
                        return Err(too_large(format!("the reconstructed tape exceeds {MAX_CELLS} rows")));
                    }
                    budget.spend(1)?;
                    extended = true;
                }
                None => active[index] = false,
            }
        }
        if !extended {
            return Ok(columns);
        }

        let mut next_values = vec![1u64; count];
        let mut next_previous: Vec<usize> = (0..count).collect();
        for index in 0..count {
            if let Some(parent) = parents[index] {
                next_values[index] = values[index] - values[parent];
                next_previous[index] = parent;
            }
        }
        values = next_values;
        previous = next_previous;
    }
}

/// Nearest earlier value below `values[index]`, following the previous links.
fn row_parents(values: &[u64], previous: &[usize]) -> Vec<Option<usize>> {
    (0..values.len())
        .map(|index| {
            let target = values[index];
            let mut cursor = index;
            loop {
                let candidate = previous[cursor];
                if candidate >= cursor {
                    return None;
                }
                if values[candidate] < target {
                    return Some(candidate);
                }
                cursor = candidate;
            }
        })
        .collect()
}

/// Inserts one copy of the block selected by the last active row.
fn grow(tape: &[Column], budget: &mut Budget) -> Result<Vec<Column>> {
    let Some(last) = tape.len().checked_sub(1)
    else {
        return Ok(Vec::new());
    };
    budget.spend(1)?;
    let column = &tape[last];
    if column.height() == 0 {
        return Ok(tape.to_vec());
    }
    let row = column.height() - 1;
    let root = column.parents[row];
    let width = last - root;
    let added = width + 1;
    if tape.len() + added > MAX_COLUMNS {
        return Err(too_large(format!("the tape exceeds {MAX_COLUMNS} columns")));
    }
    budget.spend(u64::try_from(added).unwrap_or(u64::MAX))?;

    let mut next = Vec::with_capacity(tape.len() + added);
    next.extend_from_slice(&tape[..last]);
    next.push(splice(row, &tape[root], column));
    for column in tape.iter().take(last + 1).skip(root + 1) {
        next.push(shift(root, width, column));
    }
    Ok(next)
}

/// Copies the lower rows from the tip and the upper rows from the block root.
fn splice(row: usize, root: &Column, tip: &Column) -> Column {
    let mut parents = tip.parents[..row].to_vec();
    parents.extend_from_slice(root.parents.get(row..).unwrap_or(&[]));
    Column { parents }
}

/// Moves every parent address at or after `root` by `width`.
fn shift(root: usize, width: usize, column: &Column) -> Column {
    Column { parents: column.parents.iter().map(|parent| if *parent < root { *parent } else { parent + width }).collect() }
}

/// Reads one word back from a tape.
fn read(tape: &[Column]) -> Result<ZeroY> {
    let count = tape.len();
    let tallest = tape.iter().map(Column::height).max().unwrap_or(0);
    let mut by_height: Vec<Vec<usize>> = vec![Vec::new(); tallest + 1];
    for (index, column) in tape.iter().enumerate() {
        by_height[column.height()].push(index);
    }
    // `row` holds R(i, level + 1) while descending from the tallest row.
    let mut row = vec![1u64; count];
    let mut active: Vec<usize> = Vec::new();
    for level in (0..tallest).rev() {
        active.extend_from_slice(&by_height[level + 1]);
        active.sort_unstable();
        for &index in &active {
            let parent = tape[index].parents[level];
            if parent >= index {
                continue;
            }
            row[index] =
                row[index].checked_add(row[parent]).ok_or_else(|| too_large("a read-back entry exceeds the u64 range"))?;
        }
    }
    Ok(ZeroY { entries: row })
}

/// Applies the 0-Y instruction `index` times and drops the pending last column.
pub fn expand(word: &ZeroY, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    budget.spend(1)?;
    if word.is_empty() {
        return Ok(FsOutcome::NotApplicable(Reason::new(
            "rule/not-applicable",
            "the empty 0-Y word denotes zero, so it has no fundamental sequence",
        )));
    }

    let mut tape = mountain(&word.entries, budget)?;
    for _ in 0..index {
        tape = grow(&tape, budget)?;
    }
    tape.pop();
    let result = read(&tape)?;
    trace.push(ReasoningStep::new(
        "0y/fundamental-sequence@1",
        StepKind::Expand,
        serde_json::json!({
            "copies": index.to_string(),
            "from": word.display(),
            "index": index.to_string(),
            "to": result.display(),
        }),
    ));
    Ok(FsOutcome::Expanded(result))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expand_value(text: &str, index: u64) -> String {
        let mut budget = Budget::new(1_000_000);
        let mut trace = Vec::new();
        match expand(&parse(text).unwrap(), index, &mut budget, &mut trace).unwrap() {
            FsOutcome::Expanded(result) => result.display(),
            FsOutcome::NotApplicable(reason) => panic!("expected an expansion, got `{}`", reason.code),
        }
    }

    #[test]
    fn parses_and_prints_words() {
        assert_eq!(parse("1,2,3").unwrap().display(), "1,2,3");
        assert_eq!(parse("1 2  3").unwrap().display(), "1,2,3");
        assert_eq!(parse("0").unwrap().display(), "0");
        assert!(parse("0").unwrap().is_empty());
    }

    #[test]
    fn rejects_words_outside_the_declared_domain() {
        assert!(matches!(parse("").unwrap_err(), ZeroYParseError::Empty));
        assert!(matches!(parse("2,3").unwrap_err(), ZeroYParseError::OutOfDomain { .. }));
        assert!(matches!(parse("1,0").unwrap_err(), ZeroYParseError::OutOfDomain { .. }));
        assert!(matches!(parse("1,x").unwrap_err(), ZeroYParseError::InvalidTerm { .. }));
        assert!(matches!(parse("1,18446744073709551616").unwrap_err(), ZeroYParseError::ValueOutOfRange { .. }));
        let report = DiagnosticReport::from(&parse("2,3").unwrap_err());
        assert_eq!(report.code, "0y/out-of-domain");
        assert_eq!(report.params["reason"]["leading-one"]["found"], 2);
    }

    #[test]
    fn seeds_expand_to_their_stairs() {
        assert_eq!(expand_value("1,3", 0), "1");
        assert_eq!(expand_value("1,3", 1), "1,2");
        assert_eq!(expand_value("1,3", 2), "1,2,3");
        assert_eq!(expand_value("1,3", 3), "1,2,3,4");
    }

    #[test]
    fn primitive_words_copy_their_last_block() {
        assert_eq!(expand_value("1,2,3", 0), "1,2");
        assert_eq!(expand_value("1,2,3", 1), "1,2,2");
        assert_eq!(expand_value("1,2,3", 2), "1,2,2,2");
        assert_eq!(expand_value("1", 3), "0");
    }

    #[test]
    fn taller_words_raise_the_copied_block() {
        assert_eq!(expand_value("1,3,5", 0), "1,3");
        assert_eq!(expand_value("1,3,5", 2), "1,3,4,6,7,9");
    }

    #[test]
    fn every_small_generated_word_decreases_lexicographically() {
        let mut frontier = vec![vec![1u64, 2], vec![1u64, 3], vec![1u64, 4]];
        for _ in 0..3 {
            let mut next = Vec::new();
            for word in &frontier {
                for index in 0..3 {
                    let text = word.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
                    let mut budget = Budget::new(1_000_000);
                    let mut trace = Vec::new();
                    let FsOutcome::Expanded(result) = expand(&parse(&text).unwrap(), index, &mut budget, &mut trace).unwrap()
                    else {
                        panic!("a non-empty word must expand");
                    };
                    assert!(&result.entries < word, "`{text}` at {index} did not decrease");
                    assert!(result.entries.len() <= 12);
                    if !result.entries.is_empty() {
                        next.push(result.entries);
                    }
                }
            }
            frontier = next;
        }
    }

    #[test]
    fn an_exhausted_budget_commits_nothing() {
        let mut budget = Budget::new(1);
        let mut trace = Vec::new();
        assert_eq!(
            expand(&parse("1,3,5").unwrap(), 100, &mut budget, &mut trace).unwrap_err().code,
            ErrorCode::BudgetExhausted
        );
        assert!(trace.is_empty());
    }

    #[test]
    fn oversized_tapes_are_rejected_instead_of_approximated() {
        let mut budget = Budget::new(1_000_000_000);
        let mut trace = Vec::new();
        let error = expand(&parse("1,200000").unwrap(), 0, &mut budget, &mut trace).unwrap_err();
        assert_eq!(error.code, ErrorCode::ZeroYTooLarge);
    }

    #[test]
    fn the_zero_word_has_no_sequence() {
        let mut budget = Budget::new(10);
        let mut trace = Vec::new();
        let outcome = expand(&parse("0").unwrap(), 0, &mut budget, &mut trace).unwrap();
        assert!(matches!(outcome, FsOutcome::NotApplicable(_)));
    }
}
