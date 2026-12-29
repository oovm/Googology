//! 基于 BM4 纸带的 0-Y 数值展开。
//!
//! 该项是以 1 开始的正整数词。展开
//! 从词重建纸带，应用块复制指令
//! `index` 次，并在读回纸带时丢弃待定的最后一列。
//! 这是 `Googology/Y/Zero.lean` 中的规则：`mountain` 重建
//! 纸带，`grow` 插入一份副本，`word` 将其读回。
//!
//! 所声明的域就是写出的词本身。所引用的形式化
//! 从种子 `[1,h+1]` 生成这些词的一个子集；属于
//! 该生成子集与否在此不判定，也不声明任何序数值。

use std::cmp::Ordering;

/// 本记法规则集的版本。
pub const VERSION: &str = "1";

/// 接受的最长词。
const MAX_WORD: usize = 4_096;
/// 接受的最大纸带，按列的行数计。
const MAX_CELLS: usize = 100_000;
/// 接受的最大纸带列数。
const MAX_COLUMNS: usize = 100_000;

use serde::{Deserialize, Serialize};

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// 一个纸带列：其高度以下每一行的绝对父列。
#[derive(Debug, Clone, PartialEq, Eq)]
struct Column {
    parents: Vec<usize>,
}

/// 从词重建的纸带，以及每行的 `[列, 父地址]` 对。
type Reconstructed = (Vec<Column>, Vec<Vec<[usize; 2]>>);

/// 一次复制选出的块根、活动行与块宽。
type Selection = (usize, usize, usize);

impl Column {
    fn height(&self) -> usize {
        self.parents.len()
    }
}

/// 已解析的 0-Y 词。空词表示零。
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ZeroY {
    /// 按顺序排列的正条目，以 1 开始。
    pub entries: Vec<u64>,
}

impl ZeroY {
    /// 该词是否表示零。
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// 按字典序比较两个词；真前缀更小。
    pub fn compare(&self, other: &Self) -> Ordering {
        self.entries.cmp(&other.entries)
    }

    /// 规范文本。零打印为 `0`。
    pub fn display(&self) -> String {
        if self.entries.is_empty() {
            return "0".to_string();
        }
        self.entries.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
    }
}

/// 已解析的词为何落在所声明的域之外。
#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum ZeroYDomainReason {
    /// 首个条目必须是 1。
    LeadingOne {
        /// 最先写出的条目。
        found: u64,
    },
    /// 每个条目都必须是正的。
    PositiveEntry {
        /// 被拒绝条目的从零开始的位置。
        position: usize,
        /// 在该位置写出的条目。
        found: u64,
    },
}

/// 解析 0-Y 词时的失败。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "0-y")]
pub enum ZeroYParseError {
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
    /// 某个数值条目不符合表示。
    ValueOutOfRange {
        /// 被拒绝的条目。
        entry: String,
    },
    /// 该词的条目过多。
    TooLarge {
        /// 写出的条目数量。
        entries: usize,
        /// 接受的最大条目数量。
        limit: usize,
    },
    /// 该词在所声明的域之外。
    OutOfDomain {
        /// 机器可读的原因。
        reason: ZeroYDomainReason,
    },
}

impl ZeroYParseError {
    /// 由过渡性 [`GogError`] 边界携带的旧版代码。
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

/// 解析以逗号或空白分隔的正整数词。
///
/// 单独的 `0` 字面量即空词。任何其他词必须以 1 开始，
/// 因为起始值更高的词不是任何纸带第 0 列的读回。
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

/// 一次 0-Y 展开的结果。
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// 该指令产生了一个字典序更小的词。
    Expanded(ZeroY),
    /// 该词表示零，因此没有指令适用。
    NotApplicable(Reason),
}

/// 一次 0-Y 块复制展开的结构化记录。
///
/// 记录由真实展开产生：纸带重建的行、块根、活动行、
/// 好部坏部、副本数与新增列都与已提交结果一致。
#[derive(Debug, Clone, Serialize)]
pub struct BlockRecord {
    /// 选根过程中沿前驱链检查过的候选列；被跳过的等值候选 `accepted = false`，最终父边只连 `accepted = true` 的列。
    pub candidates: Vec<BlockCandidate>,
    /// 从纸带删除的待定末列文本。
    pub removed: Option<String>,
    /// 末列在活动行上的父列，即块根。
    pub root: u32,
    /// 决定块头的最高有效行。
    pub active_row: u32,
    /// 块宽 `n - j`。
    pub width: u32,
    /// 保留的列（含块根），写成数字列文本。
    pub good: Vec<String>,
    /// 被复制且仍保留在纸带上的列 `(j, n)`，写成数字列文本。
    pub bad: Vec<String>,
    /// 追加的副本份数。
    pub copies: u64,
    /// 新块头的数字列文本。
    pub head: String,
    /// 按顺序追加的列，写成数字列文本。
    pub added: Vec<String>,
    /// 读回后的规范词。
    pub result: String,
}

/// 选根候选值与被比较目标值的大小关系。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "kebab-case")]
pub enum CandidateRelation {
    /// 候选值小于目标（成为父边）。
    Less,
    /// 候选值等于目标（被跳过）。
    Equal,
    /// 候选值大于目标（被拒绝）。
    Greater,
    /// 旧记录未携带该字段，不得臆断为相等。
    #[default]
    Unknown,
}

/// 选根时的一个候选列。
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct BlockCandidate {
    /// 候选列下标。
    pub column: usize,
    /// 该候选在该行的读回值。
    pub value: String,
    /// 是否成为最终父边（块根）；被跳过的候选为 false。
    pub accepted: bool,
    /// 候选值与目标值的大小关系；旧记录缺省为 [`CandidateRelation::Unknown`]。
    #[serde(default)]
    pub relation: CandidateRelation,
}

/// 读回后的纸带结构视图：行、高度与逐列各行父址。
#[derive(Debug, Clone, Serialize)]
pub struct Structure {
    /// 重建的逐行 `[列, 父地址]` 对。
    pub rows: Vec<Vec<[usize; 2]>>,
    /// 每列高度。
    pub heights: Vec<usize>,
    /// 每列的数字文本。
    pub digits: Vec<String>,
    /// `parents[column][row]`：第 column 列第 row 行的绝对父列。
    pub parents: Vec<Vec<usize>>,
    /// `grid[row][column]`：读回的数值，行高不足时读作 1。
    pub grid: Vec<Vec<u64>>,
}

/// 只重建纸带结构，不执行任何展开指令。
pub fn structure(word: &ZeroY, budget: &mut Budget) -> Result<Structure> {
    let (tape, rows) = mountain(&word.entries, budget)?;
    let grid = levels(&tape)?;
    let digits = (0..tape.len()).map(|column| column_digits(&tape, &grid, column)).collect::<Vec<_>>();
    Ok(Structure {
        rows,
        heights: tape.iter().map(Column::height).collect(),
        digits,
        parents: tape.iter().map(|column| column.parents.clone()).collect(),
        grid,
    })
}

/// 0-Y 山脉视图中的一个节点。
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct MountainNode {
    /// 行号（从 0 开始）。
    pub row: usize,
    /// 该格读回值的十进制文本。
    pub value: String,
    /// 同一行的父列下标；无父时为空。
    pub parent: Option<usize>,
}

/// 0-Y 山脉的逐列只读视图。
///
/// 高度为 0 的列仍保留其第 0 行读回值（规则读作 1）作为节点，
/// 缺位行以空父址占位，presentation 只按此视图排布，不再回推父链。
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct MountainView {
    /// 视图行数。
    pub row_count: usize,
    /// 逐列节点，`columns[column][row]`。
    pub columns: Vec<Vec<MountainNode>>,
}

impl Structure {
    /// 派生不丢首列与缺位的山脉视图。
    pub fn mountain_view(&self) -> MountainView {
        let row_count = self.heights.iter().copied().max().unwrap_or(0).max(1);
        let columns = (0..self.heights.len())
            .map(|column| {
                (0..row_count)
                    .map(|row| MountainNode {
                        row,
                        value: self.grid.get(row).and_then(|line| line.get(column)).copied().unwrap_or(1).to_string(),
                        parent: self.parents.get(column).and_then(|parents| parents.get(row)).copied(),
                    })
                    .collect()
            })
            .collect();
        MountainView { row_count, columns }
    }
}

fn candidate_chain(tape: &[Column], grid: &[Vec<u64>], last: usize, row: usize) -> Vec<BlockCandidate> {
    let mut out = Vec::new();
    let target = grid[row][last];
    let mut cursor = last;
    loop {
        let previous = if row == 0 {
            cursor.checked_sub(1)
        }
        else {
            tape.get(cursor).and_then(|column| column.parents.get(row - 1).copied()).filter(|parent| *parent < cursor)
        };
        let Some(candidate) = previous
        else {
            break;
        };
        let value = grid[row][candidate];
        let relation = match value.cmp(&target) {
            Ordering::Less => CandidateRelation::Less,
            Ordering::Equal => CandidateRelation::Equal,
            Ordering::Greater => CandidateRelation::Greater,
        };
        if value < target {
            out.push(BlockCandidate { column: candidate, value: value.to_string(), accepted: true, relation });
            break;
        }
        out.push(BlockCandidate { column: candidate, value: value.to_string(), accepted: false, relation });
        cursor = candidate;
    }
    out
}

fn too_large(message: impl Into<String>) -> GogError {
    GogError::new(ErrorCode::ZeroYTooLarge, message)
}

/// 重建读回为 `word` 的纸带，每构建一行扣一个单位。
/// 同时返回每一行的 `[列, 父地址]` 对，供推导记录使用。
fn mountain(word: &[u64], budget: &mut Budget) -> Result<Reconstructed> {
    let count = word.len();
    let mut columns: Vec<Column> = vec![Column { parents: Vec::new() }; count];
    let mut active = vec![true; count];
    let mut values = word.to_vec();
    let mut previous: Vec<usize> = (0..count).map(|index| index.saturating_sub(1)).collect();
    let mut cells = 0usize;
    let mut rows: Vec<Vec<[usize; 2]>> = Vec::new();

    loop {
        let parents = row_parents(&values, &previous);
        let mut extended = false;
        let mut row: Vec<[usize; 2]> = Vec::new();
        for index in 0..count {
            if !active[index] {
                continue;
            }
            match parents[index] {
                Some(parent) => {
                    columns[index].parents.push(parent);
                    row.push([index, parent]);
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
            return Ok((columns, rows));
        }
        rows.push(row);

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

/// 沿前驱链接找到低于 `values[index]` 的最近的先前值。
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

/// 插入由最后一个活动行所选块的一份副本，并返回选择信息。
fn grow_step(tape: &[Column], budget: &mut Budget) -> Result<(Vec<Column>, Option<Selection>)> {
    let Some(last) = tape.len().checked_sub(1)
    else {
        return Ok((Vec::new(), None));
    };
    budget.spend(1)?;
    let column = &tape[last];
    if column.height() == 0 {
        return Ok((tape.to_vec(), None));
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
    Ok((next, Some((root, row, width))))
}

/// 每行的读回值，`levels[r][i]` 是第 `i` 列第 `r` 行的数值。
///
/// 读回公式为 `R(i,r) = R(i,r+1) + R(parent_r(i), r)`，
/// 行高不足时读作 `1`。
fn levels(tape: &[Column]) -> Result<Vec<Vec<u64>>> {
    let count = tape.len();
    let tallest = tape.iter().map(Column::height).max().unwrap_or(0);
    let grid_rows = tallest.saturating_add(1);
    let rectangle =
        count.checked_mul(grid_rows).ok_or_else(|| too_large("the reconstructed read-back grid size overflows usize"))?;
    if rectangle > MAX_CELLS {
        return Err(too_large(format!(
            "the reconstructed read-back grid needs {count} columns x {grid_rows} rows = {rectangle} cells, exceeding {MAX_CELLS}"
        )));
    }
    let mut by_height: Vec<Vec<usize>> = vec![Vec::new(); tallest + 1];
    for (index, column) in tape.iter().enumerate() {
        by_height[column.height()].push(index);
    }
    let mut grid = vec![vec![1u64; count]; tallest + 1];
    let mut active: Vec<usize> = Vec::new();
    for level in (0..tallest).rev() {
        active.extend_from_slice(&by_height[level + 1]);
        active.sort_unstable();
        for &index in &active {
            let parent = tape[index].parents[level];
            if parent >= index {
                continue;
            }
            grid[level][index] = grid[level + 1][index]
                .checked_add(grid[level][parent])
                .ok_or_else(|| too_large("a read-back entry exceeds the u64 range"))?;
        }
    }
    grid.truncate(tallest.max(1));
    Ok(grid)
}

/// 把一列写成其高度以下各行数值的括号文本。
fn column_digits(tape: &[Column], grid: &[Vec<u64>], index: usize) -> String {
    let values = (0..tape[index].height()).map(|row| grid[row][index].to_string()).collect::<Vec<_>>().join(",");
    format!("({values})")
}

/// 从顶端复制较低的行，从块根复制较高的行。
fn splice(row: usize, root: &Column, tip: &Column) -> Column {
    let mut parents = tip.parents[..row].to_vec();
    parents.extend_from_slice(root.parents.get(row..).unwrap_or(&[]));
    Column { parents }
}

/// 将位于 `root` 及其之后的每个父地址移动 `width`。
fn shift(root: usize, width: usize, column: &Column) -> Column {
    Column { parents: column.parents.iter().map(|parent| if *parent < root { *parent } else { parent + width }).collect() }
}

/// 应用 0-Y 指令 `index` 次，并丢弃待定的最后一列。
///
/// 关联信息由真实展开产生：纸带重建的每一行父地址、
/// 每次复制的块根与块头、以及最终读回都进入推导记录。
pub fn expand_recorded(
    word: &ZeroY,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<(FsOutcome, Option<BlockRecord>)> {
    budget.spend(1)?;
    if word.is_empty() {
        return Ok((
            FsOutcome::NotApplicable(Reason::new(
                "rule/not-applicable",
                "the empty 0-Y word denotes zero, so it has no fundamental sequence",
            )),
            None,
        ));
    }

    let (mut tape, rows) = mountain(&word.entries, budget)?;
    trace.push(ReasoningStep::new(
        "0-y/fundamental-sequence@1",
        StepKind::Reconstruct,
        serde_json::json!({
            "word": word.display(),
            "rows": rows,
            "heights": tape.iter().map(Column::height).collect::<Vec<_>>(),
        }),
    ));
    let mut selection = None;
    for copy in 0..index {
        let (next, chosen) = grow_step(&tape, budget)?;
        tape = next;
        if let Some((root, row, width)) = chosen {
            selection = Some((root, row, width));
            let head = &tape[tape.len() - width - 1];
            trace.push(ReasoningStep::new(
                "0-y/fundamental-sequence@1",
                StepKind::Expand,
                serde_json::json!({
                    "copy": copy.to_string(),
                    "root": root.to_string(),
                    "row": row.to_string(),
                    "width": width.to_string(),
                    "head": head.parents,
                    "columns": tape.len().to_string(),
                }),
            ));
        }
    }
    let before_grid = levels(&tape)?;
    let removed = tape.len().checked_sub(1).map(|last| column_digits(&tape, &before_grid, last));
    let candidates = match selection {
        Some((_, row, _)) => {
            tape.len().checked_sub(1).map(|last| candidate_chain(&tape, &before_grid, last, row)).unwrap_or_default()
        }
        None => Vec::new(),
    };
    tape.pop();
    let grid = levels(&tape)?;
    let result = ZeroY { entries: grid.first().cloned().unwrap_or_default() };
    trace.push(ReasoningStep::new(
        "0-y/fundamental-sequence@1",
        StepKind::Reconstruct,
        serde_json::json!({
            "columns": tape.len().to_string(),
            "digits": (0..tape.len()).map(|column| column_digits(&tape, &grid, column)).collect::<Vec<_>>(),
            "word": result.display(),
        }),
    ));
    trace.push(ReasoningStep::new(
        "0-y/fundamental-sequence@1",
        StepKind::Expand,
        serde_json::json!({
            "copies": index.to_string(),
            "from": word.display(),
            "index": index.to_string(),
            "to": result.display(),
        }),
    ));
    let record = selection.map(|(root, row, width)| {
        let head_index = root + width;
        let good = (0..=root).map(|column| column_digits(&tape, &grid, column)).collect::<Vec<_>>();
        let bad = (root + 1..head_index).map(|column| column_digits(&tape, &grid, column)).collect::<Vec<_>>();
        let head = column_digits(&tape, &grid, head_index);
        let added = (head_index + 1..tape.len()).map(|column| column_digits(&tape, &grid, column)).collect::<Vec<_>>();
        BlockRecord {
            candidates,
            removed,
            root: root as u32,
            active_row: row as u32,
            width: width as u32,
            good,
            bad,
            copies: index,
            head,
            added,
            result: result.display(),
        }
    });
    Ok((FsOutcome::Expanded(result), record))
}

/// 应用 0-Y 指令 `index` 次，并丢弃待定的最后一列。
pub fn expand(word: &ZeroY, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    expand_recorded(word, index, budget, trace).map(|(outcome, _)| outcome)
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
        assert_eq!(report.code, "0-y/out-of-domain");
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
    fn the_recorded_trace_matches_the_hand_expansion() {
        // 手算依据 documentation/rules.md 的 `1,3,5` 例：
        // 重建行 `[[1←0, 2←1], [1←0, 2←0]]`，两次复制的块根分别为
        // 0 与 2，读回数字为 ()、(3,2)、(4)、(6,2)、(7)、(9,2)。
        let mut budget = Budget::new(1_000_000);
        let mut trace = Vec::new();
        let (outcome, record) = expand_recorded(&parse("1,3,5").unwrap(), 2, &mut budget, &mut trace).unwrap();
        let FsOutcome::Expanded(result) = outcome
        else {
            panic!("a non-empty word must expand");
        };
        assert_eq!(result.display(), "1,3,4,6,7,9");

        assert_eq!(trace[0].kind, StepKind::Reconstruct);
        assert_eq!(trace[0].params["rows"], serde_json::json!([[[1, 0], [2, 1]], [[1, 0], [2, 0]]]));
        assert_eq!(trace[0].params["heights"], serde_json::json!([0, 2, 2]));
        assert_eq!(trace[1].params["root"], "0");
        assert_eq!(trace[1].params["head"], serde_json::json!([1]));
        assert_eq!(trace[2].params["root"], "2");
        assert_eq!(trace[2].params["head"], serde_json::json!([3]));
        assert_eq!(trace[3].kind, StepKind::Reconstruct);
        assert_eq!(trace[3].params["digits"], serde_json::json!(["()", "(3,2)", "(4)", "(6,2)", "(7)", "(9,2)"]));

        let record = record.expect("an expanded word carries a block record");
        assert_eq!(record.root, 2);
        assert_eq!(record.active_row, 1);
        assert_eq!(record.width, 2);
        assert_eq!(record.good, vec!["()".to_string(), "(3,2)".to_string(), "(4)".to_string()]);
        assert_eq!(record.bad, vec!["(6,2)".to_string()]);
        assert_eq!(record.copies, 2);
        assert_eq!(record.head, "(7)");
        assert_eq!(record.added, vec!["(9,2)".to_string()]);
        assert_eq!(record.result, "1,3,4,6,7,9");
    }

    #[test]
    fn the_seed_record_splits_at_the_reconstructed_root() {
        // `1,3` 重建为 ()、(2,1)（列 1 高 2），两次复制后删尾读回 `1,2,3`。
        let mut budget = Budget::new(1_000_000);
        let mut trace = Vec::new();
        let (outcome, record) = expand_recorded(&parse("1,3").unwrap(), 2, &mut budget, &mut trace).unwrap();
        let FsOutcome::Expanded(result) = outcome
        else {
            panic!("a non-empty word must expand");
        };
        assert_eq!(result.display(), "1,2,3");
        assert_eq!(trace[0].params["heights"], serde_json::json!([0, 2]));
        let record = record.expect("an expanded word carries a block record");
        assert_eq!(record.root, 1);
        assert_eq!(record.active_row, 1);
        assert_eq!(record.good, vec!["()".to_string(), "(2)".to_string()]);
        assert_eq!(record.bad, Vec::<String>::new());
        assert_eq!(record.head, "(3)");
        assert_eq!(record.added, Vec::<String>::new());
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
    fn mountain_view_keeps_the_height_zero_first_column() {
        let mut budget = Budget::new(1_000_000);
        let structure = structure(&parse("1,2").unwrap(), &mut budget).unwrap();
        let view = structure.mountain_view();
        assert_eq!(view.row_count, 1);
        assert_eq!(view.columns.len(), 2);
        let first = &view.columns[0][0];
        assert_eq!(first.value, "1");
        assert_eq!(first.parent, None);
        let second = &view.columns[1][0];
        assert_eq!(second.value, "2");
        assert_eq!(second.parent, Some(0));
    }

    #[test]
    fn candidate_relation_marks_rejected_greater_not_equal() {
        let mut budget = Budget::new(1_000_000);
        let mut trace = Vec::new();
        let (outcome, record) = expand_recorded(&parse("1,2,5,3").unwrap(), 1, &mut budget, &mut trace).unwrap();
        let FsOutcome::Expanded(result) = outcome
        else {
            panic!("a non-empty word must expand");
        };
        assert_eq!(result.display(), "1,2,5,2,5");
        let record = record.expect("an expanded word carries a block record");
        assert_eq!(record.removed, Some("(3)".to_string()));
        assert_eq!(record.candidates.len(), 2);
        let rejected = &record.candidates[0];
        assert_eq!(rejected.column, 4);
        assert_eq!(rejected.value, "5");
        assert!(!rejected.accepted);
        assert_eq!(rejected.relation, CandidateRelation::Greater);
        let accepted = &record.candidates[1];
        assert_eq!(accepted.column, 3);
        assert_eq!(accepted.value, "2");
        assert!(accepted.accepted);
        assert_eq!(accepted.relation, CandidateRelation::Less);
    }

    #[test]
    fn the_zero_word_has_no_sequence() {
        let mut budget = Budget::new(10);
        let mut trace = Vec::new();
        let outcome = expand(&parse("0").unwrap(), 0, &mut budget, &mut trace).unwrap();
        assert!(matches!(outcome, FsOutcome::NotApplicable(_)));
    }
}
