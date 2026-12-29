//! 深渊图的规则层结构：从上向下的逐层差、阶数与父地址。
//!
//! 0-Y 正向直接使用已声明的 0-Y 规则重建纸带；BMS 反向保留矩阵原序，
//! 只有在父项满足“阶数 k 的父项阶数为 k−1，且是原规则在候选顺序中选中的
//! 第一个严格较小值”时才从下往上还原数值，并再做一次正向核对。任何一格
//! 不符都保留 BMS 本体系的单图，不提供对读。

use serde::{Deserialize, Serialize};

use googology_types::{
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    system::SystemId,
};

use crate::{bms, y};

/// 深渊图结构版本。
pub const VERSION: &str = "1";

/// 一个数值格的来源类别。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AbyssValueKind {
    /// 显式数值：原词条目，或由上一层父项直接求差得到的数值。
    Explicit,
    /// 0-Y 在完整矩形中读出的隐含单位值 1。
    Unit,
    /// 数值视图末尾只作辅助的全 1 行；不属于 BMS 矩阵。
    Auxiliary,
}

/// 一个数值格及其来源类别。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbyssValue {
    /// 十进制精确文本。
    pub value: String,
    /// 该格是显式值、隐含单位值还是辅助行。
    pub kind: AbyssValueKind,
}

/// 一张深渊图的规则层结构。
///
/// 数值视图有 `depths + 1` 行（最后一行为全 1 辅助行，除全 1 原词外）；
/// 阶数矩阵只有 `depths` 行。两个视图共用同一组行列地址与父地址。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Abyss {
    /// 输入所属体系：`0-y` 或 `bms`。
    pub system: String,
    /// 输入文本。
    pub term: String,
    /// 规范文本。
    pub normalized: String,
    /// 列数。
    pub columns: usize,
    /// 含父关系的层数（矩阵有效行数）。
    pub depths: usize,
    /// 数值视图的单元格，`values[深度][列]`；没有经核验的数值读数时为 `None`。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub values: Option<Vec<Vec<AbyssValue>>>,
    /// 阶数矩阵，`levels[深度][列]`，共 `depths` 行。
    pub levels: Vec<Vec<u64>>,
    /// 每一层的父列地址，`parents[深度][列]`。
    pub parents: Vec<Vec<Option<usize>>>,
    /// 规范 BMS 文本；全 1 原词或零矩阵没有矩阵读数。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub matrix: Option<String>,
    /// 数值与矩阵两个视图是否可以互相切换。
    pub pairable: bool,
    /// 不能对读时的原因；能对读时为空。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pair_block: Option<String>,
}

/// 一处与深渊图规则不符的格或字段。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AbyssMismatch {
    /// 深度行号；行列数不符时为空。
    pub depth: Option<usize>,
    /// 列下标；行列数不符时为空。
    pub column: Option<usize>,
    /// 不符的字段：`parent`、`value`、`kind`、`level`、`relation`、`difference` 等。
    pub field: String,
    /// 按规则应有的值。
    pub expected: String,
    /// 结构中实际填写的值。
    pub found: String,
}

impl AbyssMismatch {
    fn field(field: &str, expected: impl Into<String>, found: impl Into<String>) -> Self {
        Self { depth: None, column: None, field: field.to_string(), expected: expected.into(), found: found.into() }
    }

    fn cell(depth: usize, column: usize, field: &str, expected: impl Into<String>, found: impl Into<String>) -> Self {
        Self {
            depth: Some(depth),
            column: Some(column),
            field: field.to_string(),
            expected: expected.into(),
            found: found.into(),
        }
    }
}

/// 不能对读的结构原因。
#[derive(Debug, Clone, PartialEq, Eq)]
struct PairBlock(String);

impl std::fmt::Display for PairBlock {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

fn option_text(value: Option<usize>) -> String {
    value.map_or_else(|| "none".to_string(), |index| index.to_string())
}

impl Abyss {
    /// 父关系总数（腿数）。
    pub fn leg_count(&self) -> usize {
        self.parents.iter().map(|row| row.iter().filter(|parent| parent.is_some()).count()).sum()
    }

    /// 有效矩阵格数。
    pub fn matrix_cell_count(&self) -> usize {
        self.columns * self.depths
    }

    /// 数值视图中的数字个数（含辅助行）；没有数值读数时为零。
    pub fn number_count(&self) -> usize {
        self.values.as_ref().map_or(0, |rows| rows.iter().map(Vec::len).sum())
    }
}

/// 从合规的 0-Y 词构造深渊结构。
pub fn from_zero_y(text: &str, budget: &mut Budget) -> Result<Abyss> {
    let word = y::parse(text).map_err(GogError::from)?;
    let normalized = word.display();
    let columns = word.entries.len();
    if columns == 0 {
        return Ok(Abyss {
            system: SystemId::ZeroY.as_str().to_string(),
            term: text.trim().to_string(),
            normalized,
            columns: 0,
            depths: 0,
            values: Some(Vec::new()),
            levels: Vec::new(),
            parents: Vec::new(),
            matrix: None,
            pairable: false,
            pair_block: Some("the zero word has no cells".to_string()),
        });
    }
    let structure = y::structure(&word, budget)?;
    let depths = structure.heights.iter().copied().max().unwrap_or(0);

    let parents: Vec<Vec<Option<usize>>> = (0..depths)
        .map(|depth| {
            (0..columns).map(|column| structure.parents.get(column).and_then(|chain| chain.get(depth)).copied()).collect()
        })
        .collect();

    if depths == 0 {
        let row =
            word.entries.iter().map(|entry| AbyssValue { value: entry.to_string(), kind: AbyssValueKind::Explicit }).collect();
        return Ok(Abyss {
            system: SystemId::ZeroY.as_str().to_string(),
            term: text.trim().to_string(),
            normalized,
            columns,
            depths: 0,
            values: Some(vec![row]),
            levels: Vec::new(),
            parents,
            matrix: None,
            pairable: false,
            pair_block: Some("an all-ones word has no lower difference row, so no matrix row is invented".to_string()),
        });
    }

    if structure.grid.len() < depths {
        return Err(GogError::new(ErrorCode::Internal, "the 0-Y tape reconstruction returned too few value rows"));
    }
    let mut values: Vec<Vec<AbyssValue>> = Vec::with_capacity(depths + 1);
    for (depth, parent_line) in parents.iter().take(depths).enumerate() {
        let mut row = Vec::with_capacity(columns);
        for (column, parent_row) in parent_line.iter().enumerate() {
            let value = structure.grid.get(depth).and_then(|line| line.get(column)).copied().unwrap_or(1);
            let kind = if depth == 0 || parents[depth - 1][column].is_some() {
                AbyssValueKind::Explicit
            }
            else {
                AbyssValueKind::Unit
            };
            if value == 1 && parent_row.is_some() {
                return Err(GogError::new(ErrorCode::Internal, "a unit 0-Y cell cannot carry a parent"));
            }
            row.push(AbyssValue { value: value.to_string(), kind });
        }
        values.push(row);
    }
    values.push((0..columns).map(|_| AbyssValue { value: "1".to_string(), kind: AbyssValueKind::Auxiliary }).collect());

    let mut levels: Vec<Vec<u64>> = Vec::with_capacity(depths);
    for parent_line in parents.iter().take(depths) {
        let mut row = vec![0u64; columns];
        for (column, parent) in parent_line.iter().enumerate() {
            if let Some(parent) = *parent {
                if parent >= column {
                    return Err(GogError::new(
                        ErrorCode::Internal,
                        format!("0-Y parent {parent} is not left of child column {column}"),
                    ));
                }
                row[column] = row[parent] + 1;
            }
        }
        levels.push(row);
    }

    let matrix_text = render_matrix(&levels, columns);
    match pair_from_matrix(&matrix_text) {
        Ok(paired) if paired.levels == levels && paired.parents == parents && paired.values == values => Ok(Abyss {
            system: SystemId::ZeroY.as_str().to_string(),
            term: text.trim().to_string(),
            normalized,
            columns,
            depths,
            values: Some(values),
            levels,
            parents,
            matrix: Some(paired.matrix),
            pairable: true,
            pair_block: None,
        }),
        Ok(_) => Ok(Abyss {
            system: SystemId::ZeroY.as_str().to_string(),
            term: text.trim().to_string(),
            normalized,
            columns,
            depths,
            values: Some(values),
            levels,
            parents,
            matrix: None,
            pairable: false,
            pair_block: Some("the derived matrix does not read back to the same 0-Y structure".to_string()),
        }),
        Err(block) => Ok(Abyss {
            system: SystemId::ZeroY.as_str().to_string(),
            term: text.trim().to_string(),
            normalized,
            columns,
            depths,
            values: Some(values),
            levels,
            parents,
            matrix: None,
            pairable: false,
            pair_block: Some(block.to_string()),
        }),
    }
}

/// 从标准 BMS 矩阵构造深渊结构；只有通过反向核对时才带数值读数。
pub fn from_bms(text: &str) -> Result<Abyss> {
    let matrix = bms::parse(text).map_err(GogError::from)?;
    let normalized = matrix.display();
    let columns = matrix.columns.len();
    let depths = matrix.height();
    if columns == 0 {
        return Ok(Abyss {
            system: SystemId::Bms.as_str().to_string(),
            term: text.trim().to_string(),
            normalized,
            columns: 0,
            depths: 0,
            values: None,
            levels: Vec::new(),
            parents: Vec::new(),
            matrix: Some(matrix.display()),
            pairable: false,
            pair_block: Some("the zero matrix has no cells".to_string()),
        });
    }
    let levels: Vec<Vec<u64>> =
        (0..depths).map(|row| (0..columns).map(|column| u64::from(matrix.columns[column][row])).collect()).collect();
    let parents = bms::parent_rows(&matrix);
    if parents.len() != depths || parents.iter().any(|row| row.len() != columns) {
        return Err(GogError::new(ErrorCode::Internal, "the BMS parent table does not match the matrix shape"));
    }

    match pair_from_matrix(&matrix.display()) {
        Ok(paired) if paired.levels == levels && paired.parents == parents => Ok(Abyss {
            system: SystemId::Bms.as_str().to_string(),
            term: text.trim().to_string(),
            normalized,
            columns,
            depths,
            values: Some(paired.values),
            levels,
            parents,
            matrix: Some(paired.matrix),
            pairable: true,
            pair_block: None,
        }),
        Ok(_) => Ok(Abyss {
            system: SystemId::Bms.as_str().to_string(),
            term: text.trim().to_string(),
            normalized,
            columns,
            depths,
            values: None,
            levels,
            parents,
            matrix: Some(matrix.display()),
            pairable: false,
            pair_block: Some("the reconstructed 0-Y word does not read back to the same matrix".to_string()),
        }),
        Err(block) => Ok(Abyss {
            system: SystemId::Bms.as_str().to_string(),
            term: text.trim().to_string(),
            normalized,
            columns,
            depths,
            values: None,
            levels,
            parents,
            matrix: Some(matrix.display()),
            pairable: false,
            pair_block: Some(block.to_string()),
        }),
    }
}

/// 从另一体系构造同一张深渊结构：`0-y` 文本或 `bms` 文本。
pub fn from_system(system: SystemId, text: &str, budget: &mut Budget) -> Result<Abyss> {
    match system {
        SystemId::ZeroY => from_zero_y(text, budget),
        SystemId::Bms => from_bms(text),
        other => Err(GogError::new(
            ErrorCode::DiagramUnsupported,
            format!("the abyss structure has no rule for `{}` in this batch", other.as_str()),
        )),
    }
}

struct Paired {
    levels: Vec<Vec<u64>>,
    parents: Vec<Vec<Option<usize>>>,
    values: Vec<Vec<AbyssValue>>,
    matrix: String,
}

/// BMS 反向：检查 k−1 父项条件，从下往上还原数值，再做正向核对。
fn pair_from_matrix(text: &str) -> std::result::Result<Paired, PairBlock> {
    let matrix =
        bms::parse(text).map_err(|error| PairBlock(format!("the derived matrix is not a standard BMS form: {error}")))?;
    let normalized = matrix.display();
    let columns = matrix.columns.len();
    let depths = matrix.height();
    if columns == 0 || depths == 0 {
        return Err(PairBlock("the matrix has no effective row".to_string()));
    }
    let levels: Vec<Vec<u64>> =
        (0..depths).map(|row| (0..columns).map(|column| u64::from(matrix.columns[column][row])).collect()).collect();
    let parents = bms::parent_rows(&matrix);

    for row in 0..depths {
        for column in 0..columns {
            let level = levels[row][column];
            let parent = parents[row][column];
            if level == 0 {
                if parent.is_some() {
                    return Err(PairBlock(format!("row {row} column {column} has level 0 but a parent")));
                }
                continue;
            }
            match parent {
                Some(index) if index < column && levels[row][index] + 1 == level => {}
                Some(index) => {
                    return Err(PairBlock(format!(
                        "the k-1 parent condition fails at row {row} column {column}: parent {index} has level {} for level {level}",
                        levels[row][index]
                    )));
                }
                None => {
                    return Err(PairBlock(format!("row {row} column {column} has level {level} but no parent")));
                }
            }
        }
    }

    let mut grid: Vec<Vec<u64>> = vec![vec![1u64; columns]; depths + 1];
    for row in (0..depths).rev() {
        for column in 0..columns {
            if levels[row][column] == 0 {
                grid[row][column] = 1;
            }
            else {
                let parent = parents[row][column].expect("the k-1 check accepted a present parent");
                grid[row][column] = grid[row + 1][column]
                    .checked_add(grid[row][parent])
                    .ok_or_else(|| PairBlock(format!("the 0-Y value overflows at row {row} column {column}")))?;
            }
        }
    }

    let word = y::ZeroY { entries: grid[0].clone() };
    if word.entries.first() != Some(&1) {
        return Err(PairBlock("the reconstructed 0-Y word does not start with 1".to_string()));
    }
    let mut budget = Budget::new(1_000_000);
    let structure = y::structure(&word, &mut budget)
        .map_err(|error| PairBlock(format!("the reconstructed 0-Y word is not readable: {error}")))?;
    let forward_depths = structure.heights.iter().copied().max().unwrap_or(0);
    if forward_depths != depths || structure.grid.len() < depths {
        return Err(PairBlock(format!("the reconstructed word has {forward_depths} depth rows, expected {depths}")));
    }
    let mut forward_parents: Vec<Vec<Option<usize>>> = vec![vec![None; columns]; depths];
    let mut forward_levels: Vec<Vec<u64>> = vec![vec![0; columns]; depths];
    for depth in 0..depths {
        for column in 0..columns {
            forward_parents[depth][column] = structure.parents.get(column).and_then(|chain| chain.get(depth)).copied();
            if let Some(parent) = forward_parents[depth][column] {
                forward_levels[depth][column] = forward_levels[depth][parent] + 1;
            }
        }
        if structure.grid.get(depth).map(Vec::as_slice) != Some(&grid[depth][..]) {
            return Err(PairBlock(format!("the reconstructed 0-Y value row {depth} does not read back")));
        }
    }
    if forward_parents != parents {
        return Err(PairBlock("the reconstructed 0-Y parent rows do not match the matrix parent rows".to_string()));
    }
    if forward_levels != levels {
        return Err(PairBlock("the reconstructed 0-Y levels do not match the matrix".to_string()));
    }
    if grid[depths].iter().any(|value| *value != 1) {
        return Err(PairBlock("the auxiliary 0-Y row is not all ones".to_string()));
    }

    let mut values: Vec<Vec<AbyssValue>> = Vec::with_capacity(depths + 1);
    for depth in 0..depths {
        let mut row = Vec::with_capacity(columns);
        for column in 0..columns {
            let kind =
                if depth == 0 || levels[depth - 1][column] > 0 { AbyssValueKind::Explicit } else { AbyssValueKind::Unit };
            row.push(AbyssValue { value: grid[depth][column].to_string(), kind });
        }
        values.push(row);
    }
    values.push((0..columns).map(|_| AbyssValue { value: "1".to_string(), kind: AbyssValueKind::Auxiliary }).collect());

    Ok(Paired { levels, parents, values, matrix: normalized })
}

fn render_matrix(levels: &[Vec<u64>], columns: usize) -> String {
    let mut text = String::new();
    for column in 0..columns {
        text.push('(');
        for (row, line) in levels.iter().enumerate() {
            if row > 0 {
                text.push(',');
            }
            text.push_str(&line[column].to_string());
        }
        text.push(')');
    }
    text
}

fn parse_decimal(text: &str) -> Option<u128> {
    text.parse::<u128>().ok()
}

/// 按所声明体系的规则核对一份深渊结构。
///
/// 先逐格检查腿的算术关系（父列严格在左、阶数加一、差等于两数之差），
/// 再从输入重新推导并逐项比较；第一处不符会定位到深度、列与字段。
pub fn verify_abyss(abyss: &Abyss) -> std::result::Result<(), AbyssMismatch> {
    let expected = match abyss.system.as_str() {
        "0-y" => from_zero_y(&abyss.term, &mut Budget::new(1_000_000)),
        "bms" => from_bms(&abyss.term),
        other => {
            return Err(AbyssMismatch::field("system", "0-y or bms", other.to_string()));
        }
    }
    .map_err(|error| AbyssMismatch::field("term", "a readable term", error.to_string()))?;

    if abyss.columns != expected.columns {
        return Err(AbyssMismatch::field("columns", expected.columns.to_string(), abyss.columns.to_string()));
    }
    if abyss.depths != expected.depths {
        return Err(AbyssMismatch::field("depths", expected.depths.to_string(), abyss.depths.to_string()));
    }
    if abyss.pairable != expected.pairable {
        return Err(AbyssMismatch::field("pairable", expected.pairable.to_string(), abyss.pairable.to_string()));
    }
    if abyss.matrix != expected.matrix {
        return Err(AbyssMismatch::field(
            "matrix",
            expected.matrix.unwrap_or_else(|| "none".to_string()),
            abyss.matrix.clone().unwrap_or_else(|| "none".to_string()),
        ));
    }
    if abyss.levels.len() != expected.levels.len() {
        return Err(AbyssMismatch::field("level-rows", expected.levels.len().to_string(), abyss.levels.len().to_string()));
    }
    if abyss.parents.len() != expected.parents.len() {
        return Err(AbyssMismatch::field("parent-rows", expected.parents.len().to_string(), abyss.parents.len().to_string()));
    }
    for (depth, (want_row, have_row)) in expected.levels.iter().zip(&abyss.levels).enumerate() {
        if want_row.len() != have_row.len() {
            return Err(AbyssMismatch {
                depth: Some(depth),
                column: None,
                field: "level-columns".to_string(),
                expected: want_row.len().to_string(),
                found: have_row.len().to_string(),
            });
        }
        for (column, (want, have)) in want_row.iter().zip(have_row).enumerate() {
            let want = want.to_string();
            let have = have.to_string();
            if have != want {
                return Err(AbyssMismatch::cell(depth, column, "level", want, have));
            }
        }
    }
    for (depth, (want_row, have_row)) in expected.parents.iter().zip(&abyss.parents).enumerate() {
        if want_row.len() != have_row.len() {
            return Err(AbyssMismatch {
                depth: Some(depth),
                column: None,
                field: "parent-columns".to_string(),
                expected: want_row.len().to_string(),
                found: have_row.len().to_string(),
            });
        }
        for (column, (want, have)) in want_row.iter().zip(have_row).enumerate() {
            if have != want {
                return Err(AbyssMismatch::cell(depth, column, "parent", option_text(*want), option_text(*have)));
            }
        }
    }
    match (&abyss.values, &expected.values) {
        (Some(have_rows), Some(want_rows)) => {
            if have_rows.len() != want_rows.len() {
                return Err(AbyssMismatch::field("value-rows", want_rows.len().to_string(), have_rows.len().to_string()));
            }
            for depth in 0..want_rows.len() {
                if have_rows[depth].len() != want_rows[depth].len() {
                    return Err(AbyssMismatch::field(
                        "value-columns",
                        want_rows[depth].len().to_string(),
                        have_rows[depth].len().to_string(),
                    ));
                }
                for column in 0..want_rows[depth].len() {
                    let want = &want_rows[depth][column];
                    let have = &have_rows[depth][column];
                    if have.value != want.value {
                        return Err(AbyssMismatch::cell(depth, column, "value", want.value.clone(), have.value.clone()));
                    }
                    if have.kind != want.kind {
                        return Err(AbyssMismatch::cell(
                            depth,
                            column,
                            "kind",
                            format!("{:?}", want.kind),
                            format!("{:?}", have.kind),
                        ));
                    }
                }
            }
        }
        (have, want) if have.is_some() != want.is_some() => {
            return Err(AbyssMismatch::field(
                "values",
                if want.is_some() { "present" } else { "absent" },
                if have.is_some() { "present" } else { "absent" },
            ));
        }
        _ => {}
    }

    if let Some(readings) = &abyss.values {
        for depth in 0..abyss.depths {
            for column in 0..abyss.columns {
                let parent = abyss.parents.get(depth).and_then(|row| row.get(column)).copied().flatten();
                let Some(parent) = parent
                else {
                    continue;
                };
                if parent >= column {
                    return Err(AbyssMismatch::cell(depth, column, "parent", format!("<{column}"), parent.to_string()));
                }
                let child = readings.get(depth).and_then(|row| row.get(column));
                let parent_value = readings.get(depth).and_then(|row| row.get(parent));
                let difference = readings.get(depth + 1).and_then(|row| row.get(column));
                if let (Some(child), Some(parent_value), Some(difference)) = (child, parent_value, difference) {
                    let expected = parse_decimal(&child.value)
                        .zip(parse_decimal(&parent_value.value))
                        .and_then(|(child, parent)| child.checked_sub(parent));
                    let found = parse_decimal(&difference.value);
                    if expected != found {
                        return Err(AbyssMismatch::cell(
                            depth,
                            column,
                            "difference",
                            expected.map_or_else(|| "in range".to_string(), |value| value.to_string()),
                            found.map_or_else(|| "unreadable".to_string(), |value| value.to_string()),
                        ));
                    }
                }
                let child_level = abyss.levels[depth][column];
                let parent_level = abyss.levels[depth][parent];
                if child_level != parent_level + 1 {
                    return Err(AbyssMismatch::cell(
                        depth,
                        column,
                        "level",
                        (parent_level + 1).to_string(),
                        child_level.to_string(),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// 将一处不符转成携带稳定代码与定位参数的错误。
pub fn mismatch_error(mismatch: &AbyssMismatch) -> GogError {
    let depth = mismatch.depth.map_or_else(|| "-".to_string(), |index| index.to_string());
    let column = mismatch.column.map_or_else(|| "-".to_string(), |index| index.to_string());
    let report = DiagnosticReport {
        code: "abyss/mismatch",
        params: serde_json::json!({
            "field": mismatch.field,
            "depth": depth,
            "column": column,
            "expected": mismatch.expected,
            "found": mismatch.found,
        }),
    };
    let message = format!(
        "abyss {} mismatch at depth {} column {}: expected {}, found {}",
        mismatch.field, depth, column, mismatch.expected, mismatch.found
    );
    GogError::new(ErrorCode::DiagramInvalidOption, message).with_diagnostic(report)
}
