//! 1-Y 数列系统（官方 1-Y 数值词）。
//!
//! 输入是以 1 开头的正整数词，单独的 `0` 是空词。山脉、坏根、对角线与
//! 逐次复制按官方参考程序（naruyoko whYmountain，配套 koteitan/googology-lean
//! `OneY/Numeric.expand`）实现。结果只声明为本系统的记法展开，不附带序数解释。

use std::cmp::Ordering;

use serde::Serialize;

use googology_types::{
    budget::Budget,
    error::{ErrorCode, GogError, Result as GogResult},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// 本记法规则集的版本。
pub const VERSION: &str = "1";

/// 输入词允许的最大项数。
pub const MAX_ENTRIES: usize = 4096;

/// 展开结果允许的最大项数。
pub const MAX_EXPANDED_ENTRIES: usize = 100_000;

/// 1-Y 解析或展开失败。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum OneYError {
    /// 输入为空。
    Empty,
    /// 语法不合法。
    InvalidTerm {
        /// 出错字符位置（从 1 开始）。
        position: usize,
        /// 期望读到的内容。
        expected: String,
    },
    /// 数值超出 u64。
    ValueOutOfRange {
        /// 原始项文本。
        entry: String,
    },
    /// 首位不是 1 或出现零项。
    OutOfDomain {
        /// 项下标（从 0 开始）。
        column: usize,
        /// 该位置的数值。
        value: u64,
    },
    /// 输入过长。
    TooLarge {
        /// 允许的上限。
        limit: usize,
    },
    /// 展开时整数溢出或山脉不完整。
    ExpansionFailed {
        /// 失败细节。
        reason: String,
    },
}

impl From<OneYError> for GogError {
    fn from(error: OneYError) -> Self {
        let code = match &error {
            OneYError::Empty => ErrorCode::InputEmpty,
            OneYError::InvalidTerm { .. } => ErrorCode::OneYInvalidTerm,
            OneYError::ValueOutOfRange { .. } => ErrorCode::OneYValueOutOfRange,
            OneYError::OutOfDomain { .. } => ErrorCode::OneYOutOfDomain,
            OneYError::TooLarge { .. } => ErrorCode::OneYTooLarge,
            OneYError::ExpansionFailed { .. } => ErrorCode::OneYExpansionFailed,
        };
        GogError::new(code, format!("{error:?}"))
    }
}

/// 1-Y 山脉一层的只读单元。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OneYCellView {
    /// 单元值。
    pub value: u64,
    /// 单元在本层中的横向位置（接缝坐标 = position + 层高）。
    pub position: isize,
    /// 同一层中的父单元下标；无父时为 `null`。
    pub parent: Option<usize>,
    /// 差值单元的上下两层来源地址；底层普通单元为空。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub difference: Option<OneYDifference>,
}

/// 1-Y 山脉中的一个单元稳定地址。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OneYOrigin {
    /// 自底向上的层号。
    pub layer: usize,
    /// 该层单元下标。
    pub cell: usize,
    /// 单元接缝坐标。
    pub position: isize,
    /// 单元值。
    pub value: u64,
}

/// 1-Y 差值单元的两个真实来源单元。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OneYDifference {
    /// 被减数（较大的一端）。
    pub minuend: OneYOrigin,
    /// 减数（较小的一端）。
    pub subtrahend: OneYOrigin,
}

/// 1-Y 山脉视图：自底向上的各层单元。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OneYMountainView {
    /// 规范词。
    pub normalized: String,
    /// 自底向上的层。
    pub layers: Vec<Vec<OneYCellView>>,
}

/// 构建 1-Y 山脉的只读视图；只消费已解析的数值词，不执行展开。
pub fn mountain_view(text: &str) -> std::result::Result<OneYMountainView, OneYError> {
    let term = parse(text)?;
    let mountain = plain_mountain(&term.entries);
    let layers = mountain
        .iter()
        .map(|layer| {
            layer
                .iter()
                .map(|cell| {
                    let resolve = |slot: (usize, usize)| -> OneYOrigin {
                        let source = &mountain[slot.0][slot.1];
                        OneYOrigin { layer: slot.0, cell: slot.1, position: source.position, value: source.value }
                    };
                    OneYCellView {
                        value: cell.value,
                        position: cell.position,
                        parent: (cell.parent >= 0).then_some(cell.parent as usize),
                        difference: cell.origin.map(|(child_layer, child_index, parent_index)| OneYDifference {
                            minuend: resolve((child_layer, child_index)),
                            subtrahend: resolve((child_layer, parent_index)),
                        }),
                    }
                })
                .collect()
        })
        .collect();
    Ok(OneYMountainView { normalized: term.display(), layers })
}

/// 1-Y 展开的受限结果。
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// 已展开。
    Expanded(OneY),
    /// 该词没有基本列（空词）。
    NotApplicable(Reason),
}

/// 一次 1-Y 展开的结构化块记录。
///
/// 记录直接取自展开时的坏根接缝与保留前缀：原词被分成 `good + bad + removed`，
/// 结果保留 `good + bad` 后按指标追加 `copies` 组副本，每组宽 `bad.len()`。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ExpansionRecord {
    /// 坏根接缝对应的底层列下标；只删尾时为空。
    pub root: Option<usize>,
    /// 决定复制的唯一一行（恒为 0）。
    pub active_row: usize,
    /// 被复制的坏部宽度。
    pub width: usize,
    /// 保留前缀（坏根之前）。
    pub good: Vec<String>,
    /// 被复制的坏部 `[root, last)`。
    pub bad: Vec<String>,
    /// 追加副本总数（等于观察指标）。
    pub copies: u64,
    /// 被删去的末项。
    pub removed: Option<String>,
    /// 按顺序追加的新列。
    pub added: Vec<String>,
    /// 规范结果。
    pub result: String,
}

/// 在预算与推导轨迹下执行一次 1-Y 基本列展开。
pub fn expand_recorded(
    term: &OneY,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> GogResult<(FsOutcome, Option<ExpansionRecord>)> {
    budget.spend(1)?;
    if term.entries.is_empty() {
        return Ok((
            FsOutcome::NotApplicable(Reason::new(
                "rule/not-applicable",
                "the empty 1-Y word denotes zero, so it has no fundamental sequence",
            )),
            None,
        ));
    }
    if index > MAX_EXPANDED_ENTRIES as u64 {
        return Err(GogError::new(ErrorCode::OneYTooLarge, "observation index exceeds the 1-Y working limit"));
    }
    let (step, record) = expand_with_record(term, index)?;
    let result = step.result;
    let cost = result.entries.len() as u64;
    budget.spend(cost.max(1))?;
    trace.push(ReasoningStep::new(
        "1-y/fundamental-sequence@1",
        StepKind::Expand,
        serde_json::json!({
            "root": step.root_seam,
            "successor": step.successor,
            "from": term.display(),
            "index": index.to_string(),
            "to": result.display(),
        }),
    ));
    Ok((FsOutcome::Expanded(result), record))
}

/// 已解析的 1-Y 数值词。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct OneY {
    /// 顺序项。
    pub entries: Vec<u64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Cell {
    value: u64,
    position: isize,
    parent: isize,
    forced: bool,
    /// For a difference cell, `(source_layer, child_index, parent_index)` in the layer below.
    origin: Option<(usize, usize, usize)>,
}

impl Cell {
    fn plain(value: u64, position: isize) -> Self {
        Self { value, position, parent: -1, forced: false, origin: None }
    }
}

type Mountain = Vec<Vec<Cell>>;

impl OneY {
    /// 空词。
    pub fn zero() -> Self {
        Self { entries: Vec::new() }
    }

    /// 规范文本。
    pub fn display(&self) -> String {
        if self.entries.is_empty() {
            return "0".to_string();
        }
        self.entries.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
    }

    /// 记法序：逐项字典序，再按长度。
    pub fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.entries.iter().zip(other.entries.iter()) {
            match left.cmp(right) {
                Ordering::Equal => continue,
                ordering => return ordering,
            }
        }
        self.entries.len().cmp(&other.entries.len())
    }
}

/// 解析公开的 1-Y 数值词。
pub fn parse(text: &str) -> std::result::Result<OneY, OneYError> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(OneYError::Empty);
    }
    if trimmed == "0" {
        return Ok(OneY::zero());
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
            return Err(OneYError::InvalidTerm { position: position + 1, expected: "a positive integer entry".to_string() });
        }
        if position < chars.len() && !(chars[position].is_whitespace() || chars[position] == ',') {
            return Err(OneYError::InvalidTerm {
                position: position + 1,
                expected: "`,` or white space after an entry".to_string(),
            });
        }
        let raw: String = chars[start..position].iter().collect();
        let value = raw.parse::<u64>().map_err(|_| OneYError::ValueOutOfRange { entry: raw.clone() })?;
        if entries.len() >= MAX_ENTRIES {
            return Err(OneYError::TooLarge { limit: MAX_ENTRIES });
        }
        entries.push(value);
    }
    if entries.is_empty() {
        return Err(OneYError::InvalidTerm { position: 0, expected: "at least one entry or the literal `0`".to_string() });
    }
    for (column, &entry) in entries.iter().enumerate() {
        if entry == 0 {
            return Err(OneYError::OutOfDomain { column, value: 0 });
        }
    }
    if entries[0] != 1 {
        return Err(OneYError::OutOfDomain { column: 0, value: entries[0] });
    }
    Ok(OneY { entries })
}

fn calc_mountain(entries: &[(u64, isize, bool)]) -> Mountain {
    let mut mountain: Mountain = vec![
        entries
            .iter()
            .enumerate()
            .map(|(i, &(value, parent, forced))| Cell { value, position: i as isize, parent, forced, origin: None })
            .collect(),
    ];
    loop {
        let rows = mountain.len();
        let current = rows - 1;
        let mut parents: Vec<isize> = mountain[current].iter().map(|cell| cell.parent).collect();
        let mut has_next = false;
        for i in 0..mountain[current].len() {
            if mountain[current][i].forced {
                has_next |= mountain[current][i].parent != -1;
                continue;
            }
            if rows == 1 {
                let mut candidate: isize = mountain[current][i].position;
                let found = loop {
                    candidate -= 1;
                    if candidate < 0 {
                        break None;
                    }
                    let Some(cell) = mountain[current].iter().find(|cell| cell.position == candidate)
                    else {
                        break None;
                    };
                    if cell.value < mountain[current][i].value {
                        break Some(cell.position as usize);
                    }
                };
                if let Some(index) = found {
                    parents[i] = index as isize;
                    has_next = true;
                }
                continue;
            }
            let upper = &mountain[rows - 2];
            let target = mountain[current][i].position + 1;
            let mut p = upper
                .iter()
                .position(|cell| cell.position >= target)
                .map(|index| index as isize)
                .unwrap_or(upper.len() as isize);
            loop {
                if p < 0 || p as usize >= upper.len() {
                    break;
                }
                let pi = p as usize;
                if upper[pi].parent < 0 {
                    break;
                }
                let up = upper[pi].parent as usize;
                if up >= upper.len() {
                    break;
                }
                let target = upper[up].position - 1;
                let Some(j) = mountain[current].iter().position(|cell| cell.position == target)
                else {
                    break;
                };
                if j + 1 < mountain[current].len() && mountain[current][j].position + 1 != mountain[current][j + 1].position {
                    break;
                }
                if mountain[current][j].value < mountain[current][i].value {
                    parents[i] = j as isize;
                    has_next = true;
                    break;
                }
                p = upper[pi].parent;
            }
        }
        for (cell, parent) in mountain[current].iter_mut().zip(parents.iter()) {
            cell.parent = *parent;
        }
        let mut next = Vec::new();
        for (child_index, cell) in mountain[current].iter().enumerate() {
            if cell.parent != -1 {
                let parent_index = cell.parent as usize;
                let parent = mountain[current][parent_index];
                let mut next_cell = Cell::plain(cell.value - parent.value, cell.position - 1);
                next_cell.origin = Some((current, child_index, parent_index));
                next.push(next_cell);
            }
        }
        if !has_next {
            break;
        }
        mountain.push(next);
    }
    mountain
}

fn plain_mountain(entries: &[u64]) -> Mountain {
    let parsed: Vec<(u64, isize, bool)> = entries.iter().map(|&v| (v, -1, false)).collect();
    calc_mountain(&parsed)
}

fn parse_encoded(text: &str) -> Mountain {
    let parsed: Vec<(u64, isize, bool)> = text
        .split(',')
        .filter(|part| !part.is_empty())
        .enumerate()
        .map(|(i, part)| {
            if let Some(at) = part.find('v') {
                let value = part[..at].parse::<u64>().unwrap_or(0);
                let raw = part[at + 1..].parse::<isize>().unwrap_or(-1);
                let parent = raw.clamp(-1, i as isize - 1);
                (value, parent, true)
            }
            else {
                (part.parse::<u64>().unwrap_or(0), -1, false)
            }
        })
        .collect();
    calc_mountain(&parsed)
}

fn calc_diagonal(mountain: &Mountain) -> String {
    let Some(bottom) = mountain.first()
    else {
        return String::new();
    };
    let mut diagonal: Vec<u64> = Vec::new();
    let mut tree: Vec<isize> = Vec::new();
    for i in 0..bottom.len() {
        'column: for j in (0..mountain.len()).rev() {
            let row = &mountain[j];
            let Some(start) = row.iter().position(|cell| cell.position + j as isize >= i as isize)
            else {
                continue;
            };
            if row[start].position + j as isize != i as isize {
                continue;
            }
            let mut height = j;
            let mut last = start as isize;
            loop {
                if height == 0 {
                    last = mountain[0].get(last.max(0) as usize).map(|cell| cell.parent).unwrap_or(-1);
                }
                else {
                    let current_position = mountain[height][last as usize].position;
                    let Some(l) = mountain[height - 1].iter().position(|cell| cell.position == current_position + 1)
                    else {
                        diagonal.push(mountain[j][start].value);
                        tree.push(-1 + height as isize);
                        break 'column;
                    };
                    let parent = mountain[height - 1][l].parent;
                    if parent < 0 {
                        height -= 1;
                        last = parent;
                    }
                    else {
                        let parent_position = mountain[height - 1][parent as usize].position;
                        let target = parent_position - 1;
                        match mountain[height].iter().position(|cell| cell.position >= target) {
                            Some(m) if mountain[height][m].position == target => last = m as isize,
                            _ => {
                                height -= 1;
                                last = parent;
                            }
                        }
                    }
                }
                let cell = (last >= 0).then(|| mountain[height].get(last as usize).copied()).flatten();
                if cell.map(|cell| cell.parent == -1).unwrap_or(true) {
                    diagonal.push(mountain[j][start].value);
                    let position = cell.map(|cell| cell.position).unwrap_or(-1);
                    tree.push(position + height as isize);
                    break;
                }
            }
            break;
        }
    }
    let mut previous_smaller: Vec<isize> = Vec::new();
    for i in 0..diagonal.len() {
        let mut p: isize = -1;
        for j in (0..i).rev() {
            if diagonal[j] < diagonal[i] {
                p = j as isize;
                break;
            }
        }
        previous_smaller.push(p);
    }
    let mut out: Vec<String> = Vec::new();
    for i in 0..diagonal.len() {
        let mut p: isize = i as isize;
        let mut guard = 0usize;
        loop {
            if p < 0 || p as usize >= tree.len() {
                break;
            }
            p = tree[p as usize];
            guard += 1;
            if guard > diagonal.len() + 4 {
                break;
            }
            if p < 0 {
                break;
            }
            if p as usize >= diagonal.len() {
                // The reference would read an undefined diagonal entry; treat it as
                // not smaller and stop to avoid an unbounded loop.
                break;
            }
            if diagonal[p as usize] < diagonal[i] {
                break;
            }
        }
        if p == previous_smaller[i] {
            out.push(diagonal[i].to_string());
        }
        else {
            out.push(format!("{}v{}", diagonal[i], p));
        }
    }
    out.join(",")
}

fn get_bad_root(mountain: &Mountain) -> Result<isize, OneYError> {
    let diagonal = parse_encoded(&calc_diagonal(mountain));
    let last = diagonal
        .first()
        .and_then(|row| row.last())
        .ok_or_else(|| OneYError::ExpansionFailed { reason: "empty diagonal".to_string() })?;
    if last.value != 1 {
        return get_bad_root(&diagonal);
    }
    let target = mountain[0].len() as isize - 1;
    for i in (0..mountain.len()).rev() {
        let Some(cell) = mountain[i].last()
        else {
            continue;
        };
        if cell.position + i as isize == target {
            if i == 0 {
                break;
            }
            let parent = mountain[i - 1][mountain[i - 1].len() - 1].parent;
            if parent < 0 || parent as usize >= mountain[i - 1].len() {
                break;
            }
            return Ok(mountain[i - 1][parent as usize].position + i as isize - 1);
        }
    }
    Err(OneYError::ExpansionFailed { reason: "bad root not found".to_string() })
}

fn cell_at_seam(row: &[Cell], height: usize, seam: isize) -> Option<Cell> {
    row.iter().copied().find(|c| c.position + height as isize == seam)
}

fn expand_mountain(mountain: &Mountain, index: u64, _stringify: bool) -> Result<Mountain, OneYError> {
    let mut result = mountain.clone();
    let bottom_last =
        mountain[0].last().ok_or_else(|| OneYError::ExpansionFailed { reason: "empty bottom row".to_string() })?;
    if bottom_last.parent == -1 {
        result[0].pop();
        return Ok(result);
    }
    let mut cut_height = mountain.len() - 1;
    let base_last = mountain[0].len() as isize - 1;
    while mountain[cut_height].last().map(|c| c.position + cut_height as isize) != Some(base_last) {
        if cut_height == 0 {
            return Err(OneYError::ExpansionFailed { reason: "cut height not found".to_string() });
        }
        cut_height -= 1;
    }
    let actual_cut_height = cut_height;
    let bad_root_seam = get_bad_root(mountain)?;
    let diagonal_text = calc_diagonal(mountain);
    let diagonal = parse_encoded(&diagonal_text);
    let yamakazi = diagonal[0].last().map(|c| c.value) == Some(1);
    let new_diagonal: Mountain;
    let bad_root_height: usize;
    if yamakazi {
        let mut nd = diagonal.clone();
        nd[0].pop();
        let base_len = mountain[0].len();
        for _ in 0..index {
            for j in bad_root_seam as usize..base_len.saturating_sub(1) {
                let source = nd[0]
                    .get(j)
                    .copied()
                    .ok_or_else(|| OneYError::ExpansionFailed { reason: "diagonal copy out of range".to_string() })?;
                nd[0].push(source);
            }
        }
        cut_height = cut_height.saturating_sub(1);
        bad_root_height = cut_height;
        new_diagonal = nd;
    }
    else {
        new_diagonal = expand_mountain(&diagonal, index, false)?;
        let mut h = mountain.len() - 1;
        loop {
            if cell_at_seam(&mountain[h], h, bad_root_seam).is_some() {
                break;
            }
            if h == 0 {
                return Err(OneYError::ExpansionFailed { reason: "bad root height not found".to_string() });
            }
            h -= 1;
        }
        bad_root_height = h;
    }
    for row in result.iter_mut().take(actual_cut_height + 1) {
        row.pop();
    }
    if result.last().map(|row| row.is_empty()) == Some(true) {
        result.pop();
    }
    let after_cut_height = result.len();
    let after_cut_length = result[0].len();
    let width_shift = after_cut_length as isize - bad_root_seam;
    let new_diagonal_value = |j: isize, iteration: isize| -> Result<u64, OneYError> {
        let idx = j + width_shift * iteration;
        if idx < 0 {
            return Err(OneYError::ExpansionFailed { reason: "new diagonal out of range".to_string() });
        }
        new_diagonal[0]
            .get(idx as usize)
            .map(|cell| cell.value)
            .ok_or_else(|| OneYError::ExpansionFailed { reason: "new diagonal out of range".to_string() })
    };
    for i in 1..=index as isize {
        for j in bad_root_seam..after_cut_length as isize {
            let is_ascending = {
                let row = &mountain[bad_root_height];
                let bh = bad_root_height as isize;
                match row.iter().position(|cell| cell.position + bh >= j) {
                    Some(start) if row[start].position + bh == j => {
                        let mut p = start as isize;
                        loop {
                            if p < 0 || p as usize >= row.len() {
                                break false;
                            }
                            let cell = row[p as usize];
                            if cell.position + bh < bad_root_seam {
                                break false;
                            }
                            if cell.position + bh == bad_root_seam {
                                break true;
                            }
                            p = cell.parent;
                        }
                    }
                    _ => false,
                }
            };
            let mut seam_height_for_j = after_cut_height - 1;
            loop {
                if cell_at_seam(&mountain[seam_height_for_j], seam_height_for_j, j).is_some() {
                    break;
                }
                if seam_height_for_j == 0 {
                    return Err(OneYError::ExpansionFailed { reason: "seam height not found".to_string() });
                }
                seam_height_for_j -= 1;
            }
            seam_height_for_j += 1;
            let is_replacing_cut = j == bad_root_seam;
            let height_delta = cut_height as isize - bad_root_height as isize;
            let limit: isize =
                if is_ascending { seam_height_for_j as isize + height_delta * i } else { seam_height_for_j as isize };
            for k in 0..limit {
                let ku = k as usize;
                if result.len() <= ku {
                    result.resize_with(ku + 1, Vec::new);
                }
                let sy: isize = if is_ascending {
                    if k < bad_root_height as isize {
                        k
                    }
                    else if k <= bad_root_height as isize + height_delta * (i - if is_replacing_cut { 1 } else { 0 }) {
                        bad_root_height as isize
                    }
                    else if is_replacing_cut && k <= bad_root_height as isize + height_delta * i {
                        k - height_delta * (i - 1)
                    }
                    else {
                        k - height_delta * i
                    }
                }
                else {
                    k
                };
                if sy < 0 || sy as usize >= mountain.len() {
                    return Err(OneYError::ExpansionFailed { reason: "source row out of range".to_string() });
                }
                let syu = sy as usize;
                let sx = if is_replacing_cut && (k < bad_root_height as isize || !is_ascending || !yamakazi) {
                    mountain[syu].len().saturating_sub(1)
                }
                else {
                    let Some(sx) = mountain[syu].iter().position(|cell| cell.position + sy >= j)
                    else {
                        return Err(OneYError::ExpansionFailed { reason: "source cell not found".to_string() });
                    };
                    if mountain[syu][sx].position + sy != j {
                        return Err(OneYError::ExpansionFailed { reason: "source cell not found".to_string() });
                    }
                    sx
                };
                if mountain[syu].is_empty() || sx >= mountain[syu].len() {
                    return Err(OneYError::ExpansionFailed { reason: "source cell out of range".to_string() });
                }
                let source = mountain[syu][sx];
                let parent_shifts = i - if is_replacing_cut { 1 } else { 0 };
                let parent_position: isize = if source.parent >= 0 && (source.parent as usize) < mountain[syu].len() {
                    let pc = mountain[syu][source.parent as usize];
                    let inside = (pc.position + sy >= bad_root_seam) as isize;
                    pc.position + parent_shifts * width_shift * inside - (k - sy)
                }
                else {
                    -1
                };
                let parent_index = {
                    let row = &result[ku];
                    let mut idx = 0usize;
                    while idx < row.len() && row[idx].position < parent_position {
                        idx += 1;
                    }
                    if idx < row.len() && row[idx].position == parent_position { idx as isize } else { -1 }
                };
                let value = if parent_index == -1 { new_diagonal_value(j, i)? } else { u64::MAX };
                result[ku].push(Cell {
                    value,
                    position: j + width_shift * i - k,
                    parent: parent_index,
                    forced: source.forced,
                    origin: None,
                });
            }
        }
    }

    // Bottom-up completion from the top row downwards. `u64::MAX` marks cells whose value is
    // derived from the parent and the cell above, matching the reference's NaN marker.
    let sentinel = u64::MAX;
    for i in (0..result.len()).rev() {
        if result[i].is_empty() {
            continue;
        }
        for j in 0..result[i].len() {
            if result[i][j].value != sentinel {
                continue;
            }
            if i + 1 >= result.len() {
                return Err(OneYError::ExpansionFailed { reason: "mountain not complete".to_string() });
            }
            let target = result[i][j].position - 1;
            let above_index = result[i + 1]
                .iter()
                .position(|cell| cell.position >= target)
                .ok_or_else(|| OneYError::ExpansionFailed { reason: "mountain not complete".to_string() })?;
            if result[i + 1][above_index].position != target {
                return Err(OneYError::ExpansionFailed { reason: "mountain not complete".to_string() });
            }
            let parent = result[i][j].parent;
            if parent < 0 || parent as usize >= result[i].len() {
                return Err(OneYError::ExpansionFailed { reason: "missing parent cell".to_string() });
            }
            let left = result[i][parent as usize]
                .value
                .checked_add(result[i + 1][above_index].value)
                .ok_or_else(|| OneYError::ExpansionFailed { reason: "numeric overflow".to_string() })?;
            result[i][j].value = left;
        }
    }
    while result.last().map(|row| row.is_empty()) == Some(true) {
        result.pop();
    }
    Ok(result)
}

/// 一次 1-Y 基本列展开。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OneYExpansion {
    /// 是否为仅删尾的后继步。
    pub successor: bool,
    /// 坏根接缝（仅有父项时给出）。
    pub root_seam: Option<isize>,
    /// 展开后的数值词。
    pub result: OneY,
}

/// 在指标 `index` 处展开 1-Y 数值词。
pub fn expand(term: &OneY, index: u64) -> Result<OneYExpansion, OneYError> {
    expand_with_record(term, index).map(|(step, _)| step)
}

/// 展开并返回与算法同源的块记录。
pub fn expand_with_record(term: &OneY, index: u64) -> Result<(OneYExpansion, Option<ExpansionRecord>), OneYError> {
    if term.entries.is_empty() {
        return Err(OneYError::ExpansionFailed { reason: "empty word has no fundamental sequence".to_string() });
    }
    if *term.entries.last().expect("nonempty") == 1 {
        let mut entries = term.entries.clone();
        let removed = entries.pop().map(|value| value.to_string());
        let good: Vec<String> = entries.iter().map(u64::to_string).collect();
        let result = OneY { entries };
        let record = ExpansionRecord {
            root: None,
            active_row: 0,
            width: 0,
            good,
            bad: Vec::new(),
            copies: 0,
            removed,
            added: Vec::new(),
            result: result.display(),
        };
        return Ok((OneYExpansion { successor: true, root_seam: None, result }, Some(record)));
    }
    let mountain = plain_mountain(&term.entries);
    let root_seam = get_bad_root(&mountain)?;
    let expanded = expand_mountain(&mountain, index, true)?;
    let entries: Vec<u64> = expanded.first().map(|row| row.iter().map(|cell| cell.value).collect()).unwrap_or_default();
    if entries.len() > MAX_EXPANDED_ENTRIES {
        return Err(OneYError::TooLarge { limit: MAX_EXPANDED_ENTRIES });
    }
    if entries.is_empty() {
        return Err(OneYError::ExpansionFailed { reason: "empty expansion".to_string() });
    }
    let root =
        usize::try_from(root_seam).map_err(|_| OneYError::ExpansionFailed { reason: "negative bad root seam".to_string() })?;
    let kept = term.entries.len() - 1;
    if root > kept || entries.len() < kept || entries[..kept] != term.entries[..kept] {
        return Err(OneYError::ExpansionFailed { reason: "expansion no longer extends the kept prefix".to_string() });
    }
    let outcome = OneYExpansion { successor: false, root_seam: Some(root_seam), result: OneY { entries: entries.clone() } };
    let record = ExpansionRecord {
        root: Some(root),
        active_row: 0,
        width: kept - root,
        good: term.entries[..root].iter().map(u64::to_string).collect(),
        bad: term.entries[root..kept].iter().map(u64::to_string).collect(),
        copies: index,
        removed: term.entries.last().map(u64::to_string),
        added: entries[kept..].iter().map(u64::to_string).collect(),
        result: OneY { entries }.display(),
    };
    Ok((outcome, Some(record)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(text: &str, index: u64) -> String {
        expand(&parse(text).unwrap(), index).unwrap().result.display()
    }

    #[test]
    fn matches_official_reference_samples() {
        assert_eq!(at("1,3", 0), "1");
        assert_eq!(at("1,3", 1), "1,2");
        assert_eq!(at("1,3", 2), "1,2,4");
        assert_eq!(at("1,2,3", 2), "1,2,2,2");
        assert_eq!(at("1,3,5", 1), "1,3,4,7");
        assert_eq!(at("1,3,5", 2), "1,3,4,7,11,18");
        assert_eq!(at("1,4", 2), "1,3,9");
        assert_eq!(at("1,4,16", 1), "1,4,15");
        assert_eq!(at("1,4,16", 2), "1,4,15,54");
        assert_eq!(at("1,2,4,8,10", 0), "1,2,4,8");
        assert_eq!(at("1,2,4,8,10", 1), "1,2,4,8,9,11,15");
        assert_eq!(at("1,2,4,8,10", 2), "1,2,4,8,9,11,15,16,18,22");
    }

    #[test]
    fn successor_drops_last_entry() {
        let step = expand(&parse("1,2,1").unwrap(), 3).unwrap();
        assert!(step.successor);
        assert_eq!(step.result.display(), "1,2");
    }

    #[test]
    fn mountain_view_keeps_gaps_as_original_positions() {
        let view = mountain_view("1,2,1,3").unwrap();
        assert_eq!(view.layers.len(), 2);
        let layer0: Vec<(u64, isize, Option<usize>)> = view.layers[0].iter().map(|c| (c.value, c.position, c.parent)).collect();
        assert_eq!(layer0, vec![(1, 0, None), (2, 1, Some(0)), (1, 2, None), (3, 3, Some(2))]);
        let layer1: Vec<(u64, isize, Option<usize>)> = view.layers[1].iter().map(|c| (c.value, c.position, c.parent)).collect();
        // The middle seam is missing: the second leaf keeps its original position 2,
        // it must not be compressed to 1.
        assert_eq!(layer1, vec![(1, 0, None), (2, 2, None)]);
        assert!(view.layers[0].iter().all(|cell| cell.difference.is_none()));
        let origin0 = view.layers[1][0].difference.as_ref().unwrap();
        assert_eq!((origin0.minuend.layer, origin0.minuend.cell, origin0.minuend.value), (0, 1, 2));
        assert_eq!((origin0.subtrahend.layer, origin0.subtrahend.cell, origin0.subtrahend.value), (0, 0, 1));
        let origin1 = view.layers[1][1].difference.as_ref().unwrap();
        assert_eq!((origin1.minuend.cell, origin1.minuend.value, origin1.minuend.position), (3, 3, 3));
        assert_eq!((origin1.subtrahend.cell, origin1.subtrahend.value, origin1.subtrahend.position), (2, 1, 2));
    }

    #[test]
    fn records_the_kept_prefix_removed_tail_and_added_copies() {
        let term = parse("1,3,5").unwrap();
        let mut budget = Budget::new(128);
        let mut trace = Vec::new();
        let (outcome, record) = expand_recorded(&term, 1, &mut budget, &mut trace).unwrap();
        let FsOutcome::Expanded(result) = outcome
        else {
            panic!("expected expanded 1-Y result");
        };
        assert_eq!(result.display(), "1,3,4,7");
        let record = record.expect("expanded record");
        assert_eq!(record.root, Some(0));
        assert_eq!(record.width, 2);
        assert_eq!(record.good, Vec::<String>::new());
        assert_eq!(record.bad, vec!["1".to_string(), "3".to_string()]);
        assert_eq!(record.copies, 1);
        assert_eq!(record.removed.as_deref(), Some("5"));
        assert_eq!(record.added, vec!["4".to_string(), "7".to_string()]);
        assert_eq!(record.result, "1,3,4,7");
    }

    #[test]
    fn successor_record_has_no_root_and_no_copies() {
        let term = parse("1,2,1").unwrap();
        let mut budget = Budget::new(128);
        let mut trace = Vec::new();
        let (outcome, record) = expand_recorded(&term, 0, &mut budget, &mut trace).unwrap();
        let FsOutcome::Expanded(result) = outcome
        else {
            panic!("expected expanded 1-Y successor");
        };
        assert_eq!(result.display(), "1,2");
        let record = record.expect("successor record");
        assert_eq!(record.root, None);
        assert_eq!(record.width, 0);
        assert_eq!(record.good, vec!["1".to_string(), "2".to_string()]);
        assert_eq!(record.bad, Vec::<String>::new());
        assert_eq!(record.copies, 0);
        assert_eq!(record.removed.as_deref(), Some("1"));
        assert!(record.added.is_empty());
        assert_eq!(record.result, "1,2");
    }
}
