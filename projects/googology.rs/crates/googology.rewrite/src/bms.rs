//! Bashicu Matrix System，第四官方版本（BM4）。
//!
//! 第 1 版是高度为一的规范原始序列子域；第 2 版接受
//! 至多 `MAX_HEIGHT` 行的多行标准形，并按官方 Koteitan
//! 方程执行展开（最低非零行、逐行祖先父列、升迁偏移
//! 与升迁矩阵）。更高的数组会被明确拒绝，而不是被近似。
//! 两版都只做矩阵表示、全零末行移除、字典序与展开；
//! 良序与序数结论不在此处声明。

use std::cmp::Ordering;

/// 本记法规则集的版本。
pub const VERSION: &str = "1";

/// 多行标准形允许的最大行数。
pub const MAX_HEIGHT: usize = 16;

use serde::Serialize;

use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// 矩阵项：等高列。
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Matrix {
    /// 按顺序排列的列。每列高度相同。
    pub columns: Vec<Vec<u32>>,
}

impl Matrix {
    /// 零矩阵。
    pub fn zero() -> Self {
        Self::default()
    }

    /// 是否为零矩阵。
    pub fn is_zero(&self) -> bool {
        self.columns.is_empty()
    }

    /// 矩阵的高度。
    pub fn height(&self) -> usize {
        self.columns.first().map_or(0, Vec::len)
    }

    /// 移除全零的末行。
    pub fn normalize(&mut self) {
        loop {
            let Some(height) = self.columns.first().map(Vec::len)
            else {
                return;
            };
            if height == 0 {
                return;
            }
            if self.columns.iter().all(|column| column[height - 1] == 0) {
                for column in &mut self.columns {
                    column.pop();
                }
            }
            else {
                return;
            }
        }
    }

    /// 该项是否为高度为一的标准形式。
    ///
    /// 所声明的子域是 Primitive Sequence 标准形式：一个
    /// 高度为一的矩阵以第 0 列开始，其后每个条目
    /// 至多比前一个条目大一。高度为零的矩阵是由
    /// 展开产生的有限序数项，且总是标准的。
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

    /// 该矩阵是否为多行 BM4 标准形。
    ///
    /// 条件：首列全零；第 0 行相邻上跳至多一；每列中
    /// 较高行的条目不超过其正上方条目。这是官方展开
    /// 保持闭合的声明片段，不宣称序数解释。
    pub fn is_standard_multi(&self) -> bool {
        if self.columns.is_empty() {
            return true;
        }
        let height = self.height();
        if height >= 2 && self.columns[0].iter().any(|&value| value != 0) {
            return false;
        }
        for pair in self.columns.windows(2) {
            if pair[1][0] > pair[0][0].saturating_add(1) {
                return false;
            }
        }
        for column in &self.columns {
            for row in 1..height {
                if column[row] > column[row - 1] {
                    return false;
                }
            }
        }
        true
    }

    /// 高度为一展开规则下每一列的父引用。
    ///
    /// 列 `i` 的父列是其之前最靠右、且唯一条目
    /// 更小的列。零列的条目为零，因此它可以作为
    /// 正列的父列。第一列以及没有更小前缀的列
    /// 没有父列。返回的向量按列索引。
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

    /// 按字典序比较矩阵，列也按字典序比较。
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.columns.iter().zip(other.columns.iter()) {
            match left.cmp(right) {
                Ordering::Equal => continue,
                ordering => return ordering,
            }
        }
        self.columns.len().cmp(&other.columns.len())
    }

    /// 规范的括号文本。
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

/// 矩阵为何落在所声明的 BM4 片段之外。
#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum BmsDomainReason {
    /// 矩阵不是从第 0 列开始，或跃升超过一。
    NonStandard,
    /// 矩阵是标准的，但不是规范的原始序列形式。
    NonCanonical {
        /// 同一第 0 行序列的规范形式。
        canonical: String,
    },
}

/// 解析 BM4 矩阵时的失败。
///
/// 每个变体都拥有自己稳定的线路码与结构化参数；在这条路径上
/// 不再需要过渡性的 `GogError` 包装。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "bms")]
pub enum BmsParseError {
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
    /// 某个数值条目不符合矩阵表示。
    ValueOutOfRange {
        /// 被拒绝的条目。
        entry: String,
    },
    /// 矩阵的各列高度不同。
    HeightMismatch {
        /// 按输入顺序排列的列高度。
        heights: Vec<usize>,
    },
    /// 某列声明的高度超出已实现的高度为一片段。
    #[diagnostic(code = "unsupported-height")]
    UnsupportedHeight {
        /// 声明的列高度。
        actual: usize,
        /// 已实现的列高度。
        supported: Vec<usize>,
    },
    /// 矩阵超出所声明的标准或规范片段。
    OutOfDomain {
        /// 机器可读的原因。
        reason: BmsDomainReason,
    },
}

impl BmsParseError {
    /// 由过渡性 [`GogError`] 边界携带的旧版代码。
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::InvalidTerm { .. } => ErrorCode::BmsInvalidTerm,
            Self::ValueOutOfRange { .. } => ErrorCode::BmsValueOutOfRange,
            Self::HeightMismatch { .. } => ErrorCode::BmsHeightMismatch,
            Self::UnsupportedHeight { .. } | Self::OutOfDomain { .. } => ErrorCode::BmsOutOfDomain,
        }
    }
}

impl From<BmsParseError> for GogError {
    fn from(error: BmsParseError) -> Self {
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

/// 解析 BM4 高度为一的矩阵。
///
/// 声明的高度在规范化之前检查，以便各绑定
/// 能报告带有实际高度与受支持高度的 `bms/unsupported-height`。
pub fn parse(text: &str) -> std::result::Result<Matrix, BmsParseError> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(BmsParseError::Empty);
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
            return Err(BmsParseError::InvalidTerm { position: pos + 1, expected: "`(`".to_string() });
        }
        pos += 1;
        let mut values: Vec<u32> = Vec::new();
        loop {
            while pos < chars.len() && chars[pos].is_whitespace() {
                pos += 1;
            }
            if pos >= chars.len() {
                return Err(BmsParseError::InvalidTerm { position: chars.len(), expected: "`)`".to_string() });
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
                return Err(BmsParseError::InvalidTerm { position: pos + 1, expected: "a column entry".to_string() });
            }
            let raw: String = chars[start..pos].iter().collect();
            let value = raw.parse::<u32>().map_err(|_| BmsParseError::ValueOutOfRange { entry: raw.clone() })?;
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
            return Err(BmsParseError::InvalidTerm { position: pos + 1, expected: "`,` or `)`".to_string() });
        }
        columns.push(values);
    }

    if columns.is_empty() {
        return Err(BmsParseError::InvalidTerm { position: 0, expected: "at least one column or the literal `0`".to_string() });
    }
    let heights: Vec<usize> = columns.iter().map(Vec::len).collect();
    let height = heights[0];
    if heights.iter().any(|actual| *actual != height) {
        return Err(BmsParseError::HeightMismatch { heights });
    }
    if height > MAX_HEIGHT {
        return Err(BmsParseError::UnsupportedHeight { actual: height, supported: (1..=MAX_HEIGHT).collect() });
    }
    let mut matrix = Matrix { columns };
    matrix.normalize();
    if matrix.height() <= 1 {
        if !matrix.is_standard() {
            return Err(BmsParseError::OutOfDomain { reason: BmsDomainReason::NonStandard });
        }
        let values: Vec<i64> = matrix.columns.iter().map(|column| i64::from(column.first().copied().unwrap_or(0))).collect();
        if !values.is_empty() {
            let standard = standardize_values(&values);
            if standard != values {
                return Err(BmsParseError::OutOfDomain {
                    reason: BmsDomainReason::NonCanonical { canonical: display_values(&standard) },
                });
            }
        }
        return Ok(matrix);
    }
    if !matrix.is_standard_multi() {
        return Err(BmsParseError::OutOfDomain { reason: BmsDomainReason::NonStandard });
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

/// 一次高度为一展开的结构化记录。
#[derive(Debug, Clone, Serialize)]
pub struct ExpansionRecord {
    /// 最后一列的父列。
    pub parent: usize,
    /// 父列之前、保持不变的列。
    pub good: Vec<String>,
    /// 被规则复制的列。
    pub bad: Vec<String>,
    /// 追加的坏部副本数量，写成十进制字符串，
    /// 使完整的 `u64` 能穿过每一处 JSON 边界。
    pub copies: String,
    /// 按顺序追加的列。
    pub added: Vec<String>,
    /// 规范结果。
    pub result: String,
    /// 多行展开的活动行；一行展开不携带该字段。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub active_row: Option<String>,
    /// 多行展开的升迁偏移，按行写成十进制字符串。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub delta: Option<Vec<String>>,
    /// 多行展开时坏部每一列每一行是否被升迁；一行展开不携带。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ascended: Option<Vec<Vec<bool>>>,
}

/// 整个矩阵从第 0 行到最高行的逐行父表：`[row][column]`。
///
/// 第 0 行取左侧最近的严格更小值（官方 BM4 的 last column before it）；
/// 更高行只沿上一行的祖先链寻找最近的严格更小值。
pub fn parent_rows(matrix: &Matrix) -> Vec<Vec<Option<usize>>> {
    parent_table(matrix, matrix.height().saturating_sub(1))
}

/// 当矩阵是极限项时，找到最后一列的 0 父列。
pub fn find_parent(matrix: &Matrix) -> Option<usize> {
    let last_index = matrix.columns.len().checked_sub(1)?;
    let last = &matrix.columns[last_index];
    if last.is_empty() {
        return None;
    }
    (0..last_index).rev().find(|&candidate| column_value(&matrix.columns[candidate]) < last[0])
}

/// 在观察索引 `index` 处展开 BM4 高度为一的矩阵。
///
/// 关联信息由展开本身产生，因此父列、好部、
/// 坏部与追加的列都不会与已提交的结果脱节。
pub fn expand_recorded(
    matrix: &Matrix,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<(FsOutcome, Option<ExpansionRecord>)> {
    budget.spend(1)?;
    let Some(last_index) = matrix.columns.len().checked_sub(1)
    else {
        return Ok((
            FsOutcome::NotApplicable(Reason::new(
                "rule/not-applicable",
                "the zero matrix has no fundamental sequence at observation index",
            )),
            None,
        ));
    };
    let last = &matrix.columns[last_index];
    if last.is_empty() {
        return Ok((
            FsOutcome::NotApplicable(Reason::new(
                "rule/not-applicable",
                "a finite ordinal matrix has no fundamental sequence at observation index",
            )),
            None,
        ));
    }
    let Some(parent) = find_parent(matrix)
    else {
        return Ok((
            FsOutcome::NotApplicable(Reason::new(
                "rule/not-applicable",
                "the last column has no 0-parent, so this matrix is a successor or a non-limit term",
            )),
            None,
        ));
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
    trace.push(ReasoningStep::new(
        "bms/fundamental-sequence@1",
        StepKind::Expand,
        serde_json::json!({
            "parent": parent,
            "bad": bad.len(),
            "copies": copies.to_string(),
            "from": matrix.display(),
            "index": index.to_string(),
            "to": result.display(),
        }),
    ));
    let good_text = matrix.columns[..parent].iter().map(|column| column_text(column)).collect::<Vec<_>>();
    let bad_text = bad.iter().map(|column| column_text(column)).collect::<Vec<_>>();
    let mut added = Vec::new();
    for _ in 0..copies {
        added.extend(bad_text.iter().cloned());
    }
    let record = ExpansionRecord {
        parent,
        good: good_text,
        bad: bad_text,
        copies: copies.to_string(),
        added,
        result: result.display(),
        active_row: None,
        delta: None,
        ascended: None,
    };
    Ok((FsOutcome::Expanded(result), Some(record)))
}

/// 沿第 `row` 行父链从 `start` 出发的祖先序列（含自身，位置严格递减）。
fn ancestors(parents: &[Vec<Option<usize>>], row: usize, start: usize) -> Vec<usize> {
    let mut chain = vec![start];
    let mut cursor = start;
    while let Some(parent) = parents.get(row).and_then(|row| row.get(cursor).copied().flatten()) {
        if parent >= cursor || chain.contains(&parent) {
            break;
        }
        chain.push(parent);
        cursor = parent;
    }
    chain
}

/// 第 `top` 行以下的逐行父列表。第 0 行取左侧最近的严格更小值；
/// 更高行只沿上一行的祖先链寻找最右的严格更小值。
fn parent_table(matrix: &Matrix, top: usize) -> Vec<Vec<Option<usize>>> {
    let height = matrix.height();
    let width = matrix.columns.len();
    let mut parents = vec![vec![None; width]; height];
    for row in 0..height.min(top + 1) {
        for col in 0..width {
            let value = matrix.columns[col][row];
            let candidates: Vec<usize> = if row == 0 { (0..col).rev().collect() } else { ancestors(&parents, row - 1, col) };
            parents[row][col] = candidates.into_iter().filter(|&p| p < col).find(|&p| matrix.columns[p][row] < value);
        }
    }
    parents
}

/// 在观察指标 `index` 处展开 BM4 多行标准形。
///
/// 算法是官方 BM4 的 Koteitan 方程：活动行取末列最低的
/// 非零行；块根是该行的父列；升迁偏移只作用于把块根
/// 列为祖先的副本条目。
pub fn expand_multi_recorded(
    matrix: &Matrix,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<(FsOutcome, Option<ExpansionRecord>)> {
    budget.spend(1)?;
    let Some(last) = matrix.columns.len().checked_sub(1)
    else {
        return Ok((
            FsOutcome::NotApplicable(Reason::new(
                "rule/not-applicable",
                "the zero matrix has no fundamental sequence at observation index",
            )),
            None,
        ));
    };
    let tip = &matrix.columns[last];
    let drop_last = |matrix: &Matrix| -> Matrix {
        let mut columns = matrix.columns.clone();
        columns.pop();
        let mut result = Matrix { columns };
        result.normalize();
        result
    };
    let Some(active_row) = tip.iter().rposition(|&value| value > 0)
    else {
        let result = drop_last(matrix);
        trace.push(ReasoningStep::new(
            "bms/fundamental-sequence@2",
            StepKind::Expand,
            serde_json::json!({
                "rule": "drop-zero-column",
                "from": matrix.display(),
                "index": index.to_string(),
                "to": result.display(),
            }),
        ));
        return Ok((FsOutcome::Expanded(result), None));
    };
    let parents = parent_table(matrix, active_row);
    let Some(root) = parents[active_row][last]
    else {
        let result = drop_last(matrix);
        trace.push(ReasoningStep::new(
            "bms/fundamental-sequence@2",
            StepKind::Expand,
            serde_json::json!({
                "rule": "drop-successor-column",
                "from": matrix.display(),
                "index": index.to_string(),
                "to": result.display(),
            }),
        ));
        return Ok((FsOutcome::Expanded(result), None));
    };

    let height = matrix.height();
    let root_column = &matrix.columns[root];
    let mut delta = vec![0u32; height];
    for row in 0..active_row {
        delta[row] = tip[row]
            .checked_sub(root_column[row])
            .ok_or_else(|| GogError::new(ErrorCode::BmsOutOfDomain, "the ascension offset underflows on this matrix"))?;
    }

    let bad = &matrix.columns[root..last];
    let copies = index.checked_add(1).ok_or_else(|| {
        GogError::new(ErrorCode::BudgetExhausted, "observation index is too large for the expansion copy count")
    })?;
    let cost = copies
        .checked_mul(bad.len() as u64)
        .ok_or_else(|| GogError::new(ErrorCode::BudgetExhausted, "expansion size exceeds u64 units"))?;
    budget.spend(cost)?;

    let ascends: Vec<Vec<bool>> = (0..bad.len())
        .map(|offset| {
            let column = root + offset;
            (0..height).map(|row| row <= active_row && ancestors(&parents, row, column).contains(&root)).collect()
        })
        .collect();

    let mut columns: Vec<Vec<u32>> = matrix.columns[..root].to_vec();
    let mut added = Vec::new();
    for copy in 0..copies {
        for (offset, column) in bad.iter().enumerate() {
            let mut next = column.clone();
            for row in 0..height {
                if delta[row] == 0 || !ascends[offset][row] {
                    continue;
                }
                let bump = delta[row]
                    .checked_mul(
                        u32::try_from(copy).map_err(|_| GogError::new(ErrorCode::BmsTooLarge, "the copy count exceeds u32"))?,
                    )
                    .ok_or_else(|| {
                        GogError::new(ErrorCode::BmsTooLarge, "a matrix entry exceeds the u32 range during ascension")
                    })?;
                next[row] = next[row].checked_add(bump).ok_or_else(|| {
                    GogError::new(ErrorCode::BmsTooLarge, "a matrix entry exceeds the u32 range during ascension")
                })?;
            }
            added.push(column_text(&next));
            columns.push(next);
        }
    }
    let mut result = Matrix { columns };
    result.normalize();
    trace.push(ReasoningStep::new(
        "bms/fundamental-sequence@2",
        StepKind::Expand,
        serde_json::json!({
            "root": root,
            "active_row": active_row.to_string(),
            "delta": delta.iter().map(u32::to_string).collect::<Vec<_>>(),
            "from": matrix.display(),
            "index": index.to_string(),
            "to": result.display(),
        }),
    ));
    let good_text = matrix.columns[..root].iter().map(|column| column_text(column)).collect::<Vec<_>>();
    let bad_text = bad.iter().map(|column| column_text(column)).collect::<Vec<_>>();
    let record = ExpansionRecord {
        parent: root,
        good: good_text,
        bad: bad_text,
        copies: copies.to_string(),
        added,
        result: result.display(),
        active_row: Some(active_row.to_string()),
        delta: Some(delta.iter().map(u32::to_string).collect()),
        ascended: Some(ascends.clone()),
    };
    Ok((FsOutcome::Expanded(result), Some(record)))
}

/// 在观察索引 `index` 处展开 BM4 高度为一的矩阵。
pub fn expand(matrix: &Matrix, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    expand_recorded(matrix, index, budget, trace).map(|(outcome, _)| outcome)
}

/// 一次 BM4 展开的结果。
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// 展开产生了一个更小的矩阵。
    Expanded(Matrix),
    /// 该规则不适用于此矩阵。
    NotApplicable(Reason),
}

/// Fish 的原始序列分析器所用标准形式规范化的一趟过程。
///
/// 来源：<https://github.com/kyodaisuu/primseq>，函数 `stand`。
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
            }
            else {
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

/// 将高度为一的值列表规范化为规范的 Primitive Sequence 形式。
///
/// 该算法是 Fish 的 `standard` 转换：多余的零与
/// 被吸收的和会被重写，直到长度稳定。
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
            BmsParseError::OutOfDomain { reason } => assert!(matches!(reason, BmsDomainReason::NonStandard)),
            other => panic!("expected a non-standard failure, got `{other}`"),
        }
        assert_eq!(GogError::from(parse("(0,1)(1,1)").unwrap_err()).code, ErrorCode::BmsOutOfDomain);
        match parse(&format!("(0{})", ",0".repeat(MAX_HEIGHT))) {
            Err(BmsParseError::UnsupportedHeight { actual, supported }) => {
                assert_eq!(actual, MAX_HEIGHT + 1);
                assert_eq!(supported.len(), MAX_HEIGHT);
            }
            other => panic!("expected an unsupported-height failure, got `{other:?}`"),
        }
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
    fn every_parse_failure_owns_its_code_and_params() {
        match parse("(0)(1,1)").unwrap_err() {
            BmsParseError::HeightMismatch { heights } => assert_eq!(heights, vec![1, 2]),
            other => panic!("expected a height-mismatch failure, got `{other}`"),
        }

        let empty = DiagnosticReport::from(&parse("").unwrap_err());
        assert_eq!(empty.code, "input/empty");

        let invalid = DiagnosticReport::from(&parse("x").unwrap_err());
        assert_eq!(invalid.code, "bms/invalid-term");
        assert_eq!(invalid.params["position"], 1);
        assert_eq!(invalid.params["expected"], "`(`");

        let non_standard = DiagnosticReport::from(&parse("(0)(1)(3)").unwrap_err());
        assert_eq!(non_standard.code, "bms/out-of-domain");
        assert_eq!(non_standard.params["reason"], "non-standard");

        let non_canonical = DiagnosticReport::from(&parse("(0)(0)(1)").unwrap_err());
        assert_eq!(non_canonical.code, "bms/out-of-domain");
        assert_eq!(non_canonical.params["reason"]["non-canonical"]["canonical"], "(0)(1)");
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
        let FsOutcome::Expanded(result) = expand(&matrix, 0, &mut budget, &mut trace).unwrap()
        else {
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
        let FsOutcome::Expanded(first) = expand(&parse("(0)(1)").unwrap(), 0, &mut budget, &mut trace).unwrap()
        else {
            panic!("expected an expansion");
        };
        assert_eq!(first.display(), "()");

        let FsOutcome::Expanded(second) = expand(&parse("(0)(1)").unwrap(), 1, &mut budget, &mut trace).unwrap()
        else {
            panic!("expected an expansion");
        };
        assert_eq!(second.display(), "()()");

        let FsOutcome::Expanded(third) = expand(&parse("(0)(1)(2)").unwrap(), 2, &mut budget, &mut trace).unwrap()
        else {
            panic!("expected an expansion");
        };
        assert_eq!(third.display(), "(0)(1)(1)(1)");
    }

    #[test]
    fn expansion_records_the_copied_columns() {
        let matrix = parse("(0)(1)(2)").unwrap();
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let (outcome, record) = expand_recorded(&matrix, 1, &mut budget, &mut trace).unwrap();
        let FsOutcome::Expanded(_) = outcome
        else {
            panic!("expected an expansion");
        };
        let record = record.unwrap();
        assert_eq!(record.parent, 1);
        assert_eq!(record.good, vec!["(0)"]);
        assert_eq!(record.bad, vec!["(1)"]);
        assert_eq!(record.copies, "2");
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
                let FsOutcome::Expanded(result) = outcome
                else {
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

    fn expand_multi_value(text: &str, index: u64) -> String {
        let mut budget = Budget::new(1_000_000);
        let mut trace = Vec::new();
        match expand_multi_recorded(&parse(text).unwrap(), index, &mut budget, &mut trace).unwrap() {
            (FsOutcome::Expanded(result), _) => result.display(),
            (FsOutcome::NotApplicable(reason), _) => panic!("expected an expansion, got `{}`", reason.code),
        }
    }

    #[test]
    fn the_official_three_row_example_matches_the_public_calculator() {
        // Googology Wiki 的 BM4 计算例，结果与 Fish 的 Bashicu matrix
        // calculator 一致（独立 oracle，非本实现生成）。
        // 原文用 f(n)=n²，指标 2 产生 5 份副本；本产品的观测指标
        // 约定是 `index + 1` 份，所以指标 4 复现同一矩阵。
        let expected = "(0,0,0)(1,1,1)(2,2,2)(3,3,3)(4,1,1)(5,2,2)(6,3,3)(7,1,1)(8,2,2)(9,3,3)(10,1,1)(11,2,2)(12,3,3)(13,1,1)(14,2,2)(15,3,3)";
        assert_eq!(expand_multi_value("(0,0,0)(1,1,1)(2,2,2)(3,3,3)(4,2,0)", 4), expected);
    }

    #[test]
    fn the_official_example_records_the_active_row_and_offsets() {
        let mut budget = Budget::new(1_000_000);
        let mut trace = Vec::new();
        let (_, record) =
            expand_multi_recorded(&parse("(0,0,0)(1,1,1)(2,2,2)(3,3,3)(4,2,0)").unwrap(), 4, &mut budget, &mut trace).unwrap();
        let record = record.expect("a limit expansion carries a record");
        assert_eq!(record.active_row.as_deref(), Some("1"));
        assert_eq!(record.parent, 1);
        assert_eq!(record.delta.as_deref().unwrap(), ["3", "0", "0"]);
        assert_eq!(record.copies, "5");
        assert_eq!(record.bad.len(), 3);
        assert_eq!(record.added.len(), 15);
    }

    #[test]
    fn two_row_seeds_copy_the_pss_shape() {
        // 二行种子 (0,0)(1,1)(2,2) 的展开与 pair sequence 的已知
        // 规则一致：首行升迁，次行保持。
        assert_eq!(expand_multi_value("(0,0)(1,1)(2,2)", 2), "(0,0)(1,1)(2,1)(3,1)");
        assert_eq!(expand_multi_value("(0,0)(1,1)(2,2)", 0), "(0,0)(1,1)");
    }

    #[test]
    fn three_row_seeds_ascend_only_below_the_active_row() {
        // (0,0,0)(1,1,1)(2,2,2) 的活动行是第 2 行，偏移 (1,1,0)：
        // 指标 1 下第二份副本把块根列为祖先的两行各升一。
        assert_eq!(expand_multi_value("(0,0,0)(1,1,1)(2,2,2)", 1), "(0,0,0)(1,1,1)(2,2,1)");
    }

    #[test]
    fn zero_and_successor_last_columns_just_drop() {
        assert_eq!(expand_multi_value("(0,0)(1,1)(0,0)", 3), "(0,0)(1,1)");
        assert_eq!(expand_multi_value("(0,0)(1,1)(2,0)", 0), "(0,0)(1,1)");
    }

    #[test]
    fn multi_row_expansions_stay_standard_and_smaller() {
        let cases = [
            "(0,0)(1,1)(2,2)",
            "(0,0)(1,1)(2,1)",
            "(0,0)(1,1)(2,2)(3,2)",
            "(0,0)(1,1)(1,0)(2,1)",
            "(0,0,0)(1,1,1)(2,2,2)",
            "(0,0,0)(1,1,1)(2,2,2)(3,3,3)(4,2,0)",
        ];
        for text in cases {
            let matrix = parse(text).unwrap();
            for index in 0..3 {
                let mut budget = Budget::new(1_000_000);
                let mut trace = Vec::new();
                let (outcome, _) = expand_multi_recorded(&matrix, index, &mut budget, &mut trace).unwrap();
                let FsOutcome::Expanded(result) = outcome
                else {
                    panic!("`{text}` at {index} must expand");
                };
                assert!(result.is_standard_multi(), "`{text}`[{index}] left the standard fragment");
                assert_eq!(matrix.compare(&result), Ordering::Greater, "`{text}`[{index}] must shrink");
            }
        }
    }
}
