//! Bashicu Matrix System，第四官方版本（BM4），高度为一的子域。
//!
//! 矩阵表示、全零末行移除、字典序
//! 与展开遵循 BM4 形式化的定义 1.1。更高的数组
//! 会被明确拒绝，而不是被近似。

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
    if height > 1 {
        return Err(BmsParseError::UnsupportedHeight { actual: height, supported: vec![1] });
    }
    let mut matrix = Matrix { columns };
    matrix.normalize();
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
    let record =
        ExpansionRecord { parent, good: good_text, bad: bad_text, copies: copies.to_string(), added, result: result.display() };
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
}
