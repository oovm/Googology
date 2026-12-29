//! ω-Y（w-y）官方数值词的有限执行。
//!
//! 本模块按 Naruyoko `StudyAndExpandSequence` v1.1 的 `expand(s,n,false,true)`
//! （默认 `legBasedAscension=false`，等价于 koteitan/googology-lean 固定提交中的
//! `OmegaY.Official`）逐步移植。内部使用带身份的树节点数组来复现参考程序中的
//! 共享引用、父边改写与自底向上补值；对外只提供有限自然数指标的基本列展开与
//! 有限的块/山脉视图，不附带序数解释、桥或良基性声明。

use std::{cmp::Ordering, collections::HashMap};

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

/// ω-Y 解析或展开失败。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum OmegaYError {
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
    /// 展开时整数溢出、结构越界或山脉不完整。
    ExpansionFailed {
        /// 失败细节。
        reason: String,
    },
}

impl From<OmegaYError> for GogError {
    fn from(error: OmegaYError) -> Self {
        let code = match &error {
            OmegaYError::Empty => ErrorCode::InputEmpty,
            OmegaYError::InvalidTerm { .. } => ErrorCode::OmegaYInvalidTerm,
            OmegaYError::ValueOutOfRange { .. } => ErrorCode::OmegaYValueOutOfRange,
            OmegaYError::OutOfDomain { .. } => ErrorCode::OmegaYOutOfDomain,
            OmegaYError::TooLarge { .. } => ErrorCode::OmegaYTooLarge,
            OmegaYError::ExpansionFailed { .. } => ErrorCode::OmegaYExpansionFailed,
        };
        GogError::new(code, format!("{error:?}"))
    }
}

/// 山脉中一个叶节点的稳定地址：切片序号与切片内叶下标。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OmegaYOrigin {
    /// 切片序号（按 DFS 顺序）。
    pub slice: usize,
    /// 该切片叶数组内的下标。
    pub leaf: usize,
    /// 叶节点横向位置。
    pub position: isize,
    /// 叶节点值。
    pub value: u64,
    /// 叶节点局部坐标。
    pub coord: Vec<isize>,
}

/// 一个差值叶的两个真实来源端点。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OmegaYDifference {
    /// 被减数（较大的一端）。
    pub minuend: OmegaYOrigin,
    /// 减数（较小的一端）。
    pub subtrahend: OmegaYOrigin,
}

/// ω-Y 规范山脉中一个一维切片的只读叶节点。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OmegaYSliceLeaf {
    /// 叶节点值。
    pub value: u64,
    /// 叶节点横向位置。
    pub position: isize,
    /// 同一一维切片内的父下标。
    pub parent: Option<usize>,
    /// 叶节点局部坐标。
    pub coord: Vec<isize>,
    /// 差值叶的左右来源端点；普通叶为空。
    pub difference: Option<OmegaYDifference>,
}

/// ω-Y 规范山脉中一个 dim=1 的切片。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OmegaYSlice {
    /// 该切片所在分支的坐标。
    pub coord: Vec<isize>,
    /// 切片中的叶节点，按参考程序的 `arr` 顺序。
    pub leaves: Vec<OmegaYSliceLeaf>,
}

/// ω-Y 规范山脉的切片视图（按参考程序 DFS 顺序列出全部 dim=1 切片）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OmegaYMountainView {
    /// 规范词。
    pub normalized: String,
    /// 最外层维度。
    pub dimension: usize,
    /// 末列最高叶的左腿端点，供分组着色使用；不执行展开。
    pub bad_root: Option<OmegaYOrigin>,
    /// 全部一维切片。
    pub slices: Vec<OmegaYSlice>,
}

/// 构建 ω-Y 规范山脉的只读切片视图；不执行展开。
pub fn mountain_view(text: &str) -> Result<OmegaYMountainView> {
    mountain_view_with_limit(text, MAX_MOUNTAIN_NODES)
}

/// 以指定节点上限构建山脉视图；超上限即在继续分配前返回
/// [`OmegaYError::TooLarge`]，不会先构造再截断。
pub fn mountain_view_with_limit(text: &str, max_nodes: usize) -> Result<OmegaYMountainView> {
    let term = parse(text)?;
    let mut arena = Arena::with_limit(max_nodes);
    let elems: Vec<Elem> = term
        .entries
        .iter()
        .enumerate()
        .map(|(i, &value)| Elem { value, position: i as isize, parent_index: -1, forced_parent: false })
        .collect();
    let mountain = arena.parse_mountain(&elems)?;
    let dimension = arena.dim(mountain);
    let mut slices = Vec::new();
    let mut addresses: HashMap<usize, (usize, usize)> = HashMap::new();
    let mut raw_origins: Vec<Vec<Option<(usize, usize)>>> = Vec::new();
    collect_slices(&arena, mountain, &mut slices, &mut addresses, &mut raw_origins)?;
    let resolve = |name: &str, node: usize| -> Result<OmegaYOrigin> {
        let Some(&slot) = addresses.get(&node)
        else {
            return failed(&format!("difference {name} source node {node} is not in any slice"));
        };
        let source = &slices[slot.0].leaves[slot.1];
        Ok(OmegaYOrigin {
            slice: slot.0,
            leaf: slot.1,
            position: source.position,
            value: source.value,
            coord: source.coord.clone(),
        })
    };
    let bad_root = arena.get_bad_root(mountain)?.map(|id| resolve("bad root", id)).transpose()?;
    let mut resolved: Vec<Vec<Option<OmegaYDifference>>> =
        raw_origins.iter().map(|row| row.iter().map(|_| None).collect()).collect();
    for (slice_index, origins) in raw_origins.iter().enumerate() {
        for (leaf_index, origin) in origins.iter().enumerate() {
            if let Some((subtrahend, minuend)) = *origin {
                resolved[slice_index][leaf_index] = Some(OmegaYDifference {
                    minuend: resolve("minuend", minuend)?,
                    subtrahend: resolve("subtrahend", subtrahend)?,
                });
            }
        }
    }
    for (slice, differences) in slices.iter_mut().zip(resolved) {
        for (leaf, difference) in slice.leaves.iter_mut().zip(differences) {
            leaf.difference = difference;
        }
    }
    Ok(OmegaYMountainView { normalized: term.display(), dimension, bad_root, slices })
}

fn collect_slices(
    arena: &Arena,
    node: usize,
    out: &mut Vec<OmegaYSlice>,
    addresses: &mut HashMap<usize, (usize, usize)>,
    raw_origins: &mut Vec<Vec<Option<(usize, usize)>>>,
) -> Result<()> {
    match &arena.nodes[node].kind {
        NodeKind::Leaf(_) => failed("leaf encountered before a dim-1 slice"),
        NodeKind::Branch(branch) => {
            if branch.dim == 1 {
                let slice_index = out.len();
                let mut leaves = Vec::with_capacity(branch.children.len());
                let mut origins = Vec::with_capacity(branch.children.len());
                for (leaf_index, &child) in branch.children.iter().enumerate() {
                    let leaf = arena.leaf(child)?;
                    leaves.push(OmegaYSliceLeaf {
                        value: leaf
                            .value
                            .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "unresolved value".to_string() })?,
                        position: leaf.position,
                        parent: (leaf.parent_index >= 0).then_some(leaf.parent_index as usize),
                        coord: leaf.coord.clone(),
                        difference: None,
                    });
                    origins.push(leaf.difference_from);
                    addresses.insert(child, (slice_index, leaf_index));
                }
                out.push(OmegaYSlice { coord: branch.coord.clone(), leaves });
                raw_origins.push(origins);
            }
            else {
                for &child in &branch.children {
                    collect_slices(arena, child, out, addresses, raw_origins)?;
                }
            }
            Ok(())
        }
    }
}

/// ω-Y 展开的受限结果。
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// 已展开。
    Expanded(OmegaY),
    /// 该词没有基本列（空词）。
    NotApplicable(Reason),
}

/// 一次 ω-Y 展开的结构化块记录。
///
/// 原词分成 `good + bad + removed`，结果保留 `good + bad` 后按指标追加
/// `copies` 组，每组宽 `bad.len()`。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ExpansionRecord {
    /// 坏根所在的底层列下标；无坏根只删尾时为空。
    pub root: Option<usize>,
    /// 决定复制的唯一一行（恒为 0）。
    pub active_row: usize,
    /// 被复制的坏部宽度。
    pub width: usize,
    /// 保留前缀（坏根之前）。
    pub good: Vec<String>,
    /// 被复制的坏部 `[root, cut)`。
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

/// 在预算与推导轨迹下按默认设置（`legBasedAscension=false`）执行一次 ω-Y 展开。
pub fn expand_recorded(
    term: &OmegaY,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> GogResult<(FsOutcome, Option<ExpansionRecord>)> {
    expand_recorded_with(term, index, budget, trace, false)
}

/// 在预算与推导轨迹下执行一次 ω-Y 展开，可显式选择官方升支变体。
pub fn expand_recorded_with(
    term: &OmegaY,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
    leg_based_ascension: bool,
) -> GogResult<(FsOutcome, Option<ExpansionRecord>)> {
    budget.spend(1)?;
    if term.entries.is_empty() {
        return Ok((
            FsOutcome::NotApplicable(Reason::new(
                "rule/not-applicable",
                "the empty w-y word denotes zero, so it has no fundamental sequence",
            )),
            None,
        ));
    }
    if index > MAX_EXPANDED_ENTRIES as u64 {
        return Err(GogError::new(ErrorCode::OmegaYTooLarge, "observation index exceeds the w-y working limit"));
    }
    let (step, record) = expand_with_record(term, index, leg_based_ascension)?;
    let result = step.result;
    budget.spend((result.entries.len() as u64).max(1))?;
    trace.push(ReasoningStep::new(
        if leg_based_ascension { "w-y/fundamental-sequence@2" } else { "w-y/fundamental-sequence@1" },
        StepKind::Expand,
        serde_json::json!({
            "successor": step.successor,
            "leg_based_ascension": leg_based_ascension,
            "from": term.display(),
            "index": index.to_string(),
            "to": result.display(),
        }),
    ));
    Ok((FsOutcome::Expanded(result), record))
}

/// 已解析的 ω-Y 数值词。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct OmegaY {
    /// 顺序项。
    pub entries: Vec<u64>,
}

impl OmegaY {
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

type Result<T> = std::result::Result<T, OmegaYError>;
type Coord = Vec<isize>;

fn failed<T>(reason: &str) -> Result<T> {
    Err(OmegaYError::ExpansionFailed { reason: reason.to_string() })
}

/// 解析公开的 ω-Y 数值词。
pub fn parse(text: &str) -> Result<OmegaY> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(OmegaYError::Empty);
    }
    if trimmed == "0" {
        return Ok(OmegaY::zero());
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
            return Err(OmegaYError::InvalidTerm { position: position + 1, expected: "a positive integer entry".to_string() });
        }
        if position < chars.len() && !(chars[position].is_whitespace() || chars[position] == ',') {
            return Err(OmegaYError::InvalidTerm {
                position: position + 1,
                expected: "`,` or white space after an entry".to_string(),
            });
        }
        let raw: String = chars[start..position].iter().collect();
        let value = raw.parse::<u64>().map_err(|_| OmegaYError::ValueOutOfRange { entry: raw.clone() })?;
        if entries.len() >= MAX_ENTRIES {
            return Err(OmegaYError::TooLarge { limit: MAX_ENTRIES });
        }
        entries.push(value);
    }
    if entries.is_empty() {
        return Err(OmegaYError::InvalidTerm { position: 0, expected: "at least one entry or the literal `0`".to_string() });
    }
    for (column, &entry) in entries.iter().enumerate() {
        if entry == 0 {
            return Err(OmegaYError::OutOfDomain { column, value: 0 });
        }
    }
    if entries[0] != 1 {
        return Err(OmegaYError::OutOfDomain { column: 0, value: entries[0] });
    }
    Ok(OmegaY { entries })
}

#[derive(Debug, Clone)]
struct Elem {
    value: u64,
    position: isize,
    parent_index: isize,
    forced_parent: bool,
}

#[derive(Debug, Clone)]
struct BranchNode {
    dim: usize,
    coord: Coord,
    children: Vec<usize>,
}

#[derive(Debug, Clone)]
struct LeafNode {
    value: Option<u64>,
    position: isize,
    coord: Coord,
    parent_index: isize,
    forced_parent: bool,
    left_leg: Option<Coord>,
    right_leg: Option<Coord>,
    /// For a difference leaf, the arena ids `(subtrahend, minuend)` whose values were subtracted.
    difference_from: Option<(usize, usize)>,
}

#[derive(Debug, Clone)]
enum NodeKind {
    Leaf(LeafNode),
    Branch(BranchNode),
}

#[derive(Debug, Clone)]
struct Node {
    kind: NodeKind,
}

impl Node {
    fn dim(&self) -> usize {
        match &self.kind {
            NodeKind::Leaf(_) => 0,
            NodeKind::Branch(branch) => branch.dim,
        }
    }

    fn coord(&self) -> &Coord {
        match &self.kind {
            NodeKind::Leaf(leaf) => &leaf.coord,
            NodeKind::Branch(branch) => &branch.coord,
        }
    }

    fn coord_mut(&mut self) -> &mut Coord {
        match &mut self.kind {
            NodeKind::Leaf(leaf) => &mut leaf.coord,
            NodeKind::Branch(branch) => &mut branch.coord,
        }
    }
}

/// 山脉构造允许的最大节点数；超出即在继续分配前拒绝。
pub const MAX_MOUNTAIN_NODES: usize = 4_096;

fn add_vector(a: &[isize], b: &[isize]) -> Coord {
    let length = a.len().max(b.len());
    (0..length).map(|i| a.get(i).copied().unwrap_or(0) + b.get(i).copied().unwrap_or(0)).collect()
}

fn st_basis(d: usize) -> Coord {
    let mut r = vec![0isize; d];
    r.push(1);
    r
}

fn basis(d: usize, k: isize) -> Coord {
    let mut r = vec![0isize; d];
    r.push(k);
    r
}

fn increment_coord(s: &[isize], d: usize) -> Coord {
    let mut r = s.to_vec();
    r.resize(r.len().max(d), 0);
    for item in r.iter_mut().take(d) {
        *item = 0;
    }
    add_vector(&r, &st_basis(d))
}

fn add_coord(s: &[isize], d: usize, k: isize) -> Coord {
    let mut r = s.to_vec();
    r.resize(r.len().max(d), 0);
    for item in r.iter_mut().take(d) {
        *item = 0;
    }
    add_vector(&r, &basis(d, k))
}

fn sum_coord(s: &[isize]) -> isize {
    s.iter().copied().sum()
}

fn equal_vector(a: Option<&[isize]>, b: Option<&[isize]>, d: usize) -> bool {
    let empty: &[isize] = &[];
    let a = a.unwrap_or(empty);
    let b = b.unwrap_or(empty);
    let length = a.len().max(b.len());
    for i in d..length {
        if a.get(i).copied().unwrap_or(0) != b.get(i).copied().unwrap_or(0) {
            return false;
        }
    }
    true
}

#[derive(Debug, Clone)]
struct Arena {
    nodes: Vec<Node>,
    max_nodes: usize,
}

impl Default for Arena {
    fn default() -> Self {
        Self { nodes: Vec::new(), max_nodes: MAX_MOUNTAIN_NODES }
    }
}

impl Arena {
    fn with_limit(max_nodes: usize) -> Self {
        Self { nodes: Vec::new(), max_nodes }
    }

    fn capacity_check(&self) -> Result<()> {
        if self.nodes.len() >= self.max_nodes {
            return Err(OmegaYError::TooLarge { limit: self.max_nodes });
        }
        Ok(())
    }

    fn push_leaf(&mut self, leaf: LeafNode) -> Result<usize> {
        self.capacity_check()?;
        self.nodes.push(Node { kind: NodeKind::Leaf(leaf) });
        Ok(self.nodes.len() - 1)
    }

    fn push_branch(&mut self, dim: usize, coord: Coord, children: Vec<usize>) -> Result<usize> {
        self.capacity_check()?;
        self.nodes.push(Node { kind: NodeKind::Branch(BranchNode { dim, coord, children }) });
        Ok(self.nodes.len() - 1)
    }

    fn dim(&self, id: usize) -> usize {
        self.nodes[id].dim()
    }

    fn coord(&self, id: usize) -> &Coord {
        self.nodes[id].coord()
    }

    fn children(&self, id: usize) -> &[usize] {
        match &self.nodes[id].kind {
            NodeKind::Branch(branch) => &branch.children,
            NodeKind::Leaf(_) => &[],
        }
    }

    fn children_mut(&mut self, id: usize) -> Option<&mut Vec<usize>> {
        match &mut self.nodes[id].kind {
            NodeKind::Branch(branch) => Some(&mut branch.children),
            NodeKind::Leaf(_) => None,
        }
    }

    fn leaf(&self, id: usize) -> Result<&LeafNode> {
        match &self.nodes[id].kind {
            NodeKind::Leaf(leaf) => Ok(leaf),
            NodeKind::Branch(_) => failed("expected a leaf node"),
        }
    }

    fn leaf_mut(&mut self, id: usize) -> Option<&mut LeafNode> {
        match &mut self.nodes[id].kind {
            NodeKind::Leaf(leaf) => Some(leaf),
            NodeKind::Branch(_) => None,
        }
    }

    fn value(&self, id: usize) -> Result<u64> {
        self.leaf(id)?.value.ok_or(OmegaYError::ExpansionFailed { reason: "unresolved value".to_string() })
    }

    fn clone_tree(&mut self, id: usize) -> Result<usize> {
        match &self.nodes[id].kind {
            NodeKind::Leaf(leaf) => {
                let leaf = leaf.clone();
                self.push_leaf(leaf)
            }
            NodeKind::Branch(branch) => {
                let dim = branch.dim;
                let coord = branch.coord.clone();
                let children = branch.children.clone();
                let mapped: Vec<usize> =
                    children.into_iter().map(|child| self.clone_tree(child)).collect::<std::result::Result<_, _>>()?;
                self.push_branch(dim, coord, mapped)
            }
        }
    }

    fn parse_mountain(&mut self, elems: &[Elem]) -> Result<usize> {
        let coord_offset: Coord = Vec::new();
        self.calc_mountain_from_elems(elems, &coord_offset, usize::MAX)
    }

    fn calc_mountain_from_elems(&mut self, elems: &[Elem], coord_offset: &[isize], max_dim: usize) -> Result<usize> {
        if elems.len() <= 1 {
            let Some(first) = elems.first()
            else {
                return failed("empty sequence element list");
            };
            let leaf = self.push_leaf(LeafNode {
                value: Some(first.value),
                position: first.position,
                coord: coord_offset.to_vec(),
                parent_index: first.parent_index,
                forced_parent: first.forced_parent,
                left_leg: None,
                right_leg: None,
                difference_from: None,
            })?;
            return self.push_branch(1, coord_offset.to_vec(), vec![leaf]);
        }
        let mut leaves = Vec::with_capacity(elems.len());
        for (i, elem) in elems.iter().enumerate() {
            let mut parent_index = elem.parent_index;
            if !elem.forced_parent {
                parent_index = -1;
                for j in (0..=i).rev() {
                    if elems[j].value < elem.value {
                        parent_index = j as isize;
                        break;
                    }
                }
            }
            let leaf = self.push_leaf(LeafNode {
                value: Some(elem.value),
                position: elem.position,
                coord: add_coord(coord_offset, 0, i as isize),
                parent_index,
                forced_parent: elem.forced_parent,
                left_leg: None,
                right_leg: None,
                difference_from: None,
            })?;
            leaves.push(leaf);
        }
        let mut m = self.push_branch(1, coord_offset.to_vec(), leaves)?;
        let mut dimensions = 1usize;
        while dimensions <= max_dim {
            let uppers = self.calc_difference(m)?;
            if self.children(uppers).is_empty() {
                break;
            }
            let mut upperm = self.calc_mountain_from_branch(uppers, dimensions)?;
            while self.dim(upperm) <= dimensions {
                let upper_dim = self.dim(upperm);
                let upper_coord = self.coord(upperm).to_vec();
                upperm = self.push_branch(upper_dim + 1, upper_coord, vec![upperm])?;
            }
            self.nodes[upperm].coord_mut().clear();
            self.nodes[upperm].coord_mut().extend_from_slice(coord_offset);
            if let Some(children) = self.children_mut(upperm) {
                children.insert(0, m);
            }
            m = upperm;
            dimensions += 1;
        }
        Ok(m)
    }

    fn calc_mountain_from_branch(&mut self, s: usize, max_dim: usize) -> Result<usize> {
        if self.children(s).len() <= 1 {
            let children = self.children(s).to_vec();
            return if let Some(first) = children.first() { Ok(*first) } else { failed("empty upper mountain") };
        }
        let coord_offset = self.coord(s).to_vec();
        let mut m = s;
        let mut dimensions = 1usize;
        while dimensions <= max_dim {
            let uppers = self.calc_difference(m)?;
            if self.children(uppers).is_empty() {
                break;
            }
            let mut upperm = self.calc_mountain_from_branch(uppers, dimensions)?;
            while self.dim(upperm) <= dimensions {
                let upper_dim = self.dim(upperm);
                let upper_coord = self.coord(upperm).to_vec();
                upperm = self.push_branch(upper_dim + 1, upper_coord, vec![upperm])?;
            }
            self.nodes[upperm].coord_mut().clear();
            self.nodes[upperm].coord_mut().extend_from_slice(&coord_offset);
            if let Some(children) = self.children_mut(upperm) {
                children.insert(0, m);
            }
            m = upperm;
            dimensions += 1;
        }
        Ok(m)
    }

    fn calc_difference(&mut self, m: usize) -> Result<usize> {
        let coord_offset = increment_coord(self.coord(m), self.dim(m));
        let mut right_legs: Vec<usize> = Vec::new();
        let mut right_leg_tree: Vec<isize> = Vec::new();
        let mut right_leg_positions: Vec<isize> = Vec::new();
        if self.dim(m) == 1 {
            for &child in self.children(m) {
                right_legs.push(child);
                right_leg_tree.push(self.leaf(child)?.parent_index);
                right_leg_positions.push(sum_coord(self.coord(child)));
            }
        }
        else {
            let last_position = self.get_last_position(m)?;
            for i in 0..=last_position {
                if self.find_highest_with_position(m, i)?.is_some() {
                    right_leg_positions.push(i);
                }
            }
            for &position in &right_leg_positions {
                let Some(node) = self.find_highest_with_position(m, position)?
                else {
                    return failed("missing node at right leg position");
                };
                right_legs.push(node);
                let mut pn = Some(node);
                while let Some(current) = pn {
                    let mut ppn = self.parent(m, current)?;
                    if ppn.is_none() {
                        ppn = self.left_leg(m, current)?;
                    }
                    let Some(ppn_id) = ppn
                    else {
                        right_leg_tree.push(-1);
                        break;
                    };
                    pn = Some(ppn_id);
                    let parent_index = self.leaf(ppn_id)?.parent_index;
                    let position_sum = sum_coord(self.coord(ppn_id));
                    if parent_index == -1 {
                        if let Some(index) = right_leg_positions.iter().position(|p| *p == position_sum) {
                            right_leg_tree.push(index as isize);
                            break;
                        }
                    }
                }
            }
            if right_leg_tree.len() < right_legs.len() {
                return failed("right leg tree incomplete");
            }
        }
        let mut right_leg_in_r: Vec<isize> = Vec::new();
        let mut r_in_right_leg: Vec<usize> = Vec::new();
        let mut right_leg_parents: Vec<isize> = Vec::new();
        let mut r_leaves: Vec<usize> = Vec::new();
        for i in 0..right_legs.len() {
            let mut pi = i as isize;
            loop {
                if pi <= -1 {
                    break;
                }
                let piu = pi as usize;
                let value_ok = self.value(right_legs[piu])? < self.value(right_legs[i])?;
                let coord_ok = self.coord(right_legs[piu]).get(self.dim(m).saturating_sub(1)).copied().unwrap_or(0)
                    < self.coord(right_legs[i]).get(self.dim(m).saturating_sub(1)).copied().unwrap_or(0);
                if value_ok && coord_ok {
                    break;
                }
                pi = right_leg_tree[piu];
            }
            right_leg_parents.push(pi);
            if pi != -1 {
                let piu = pi as usize;
                right_leg_in_r.push(r_leaves.len() as isize);
                r_in_right_leg.push(i);
                let value = self
                    .value(right_legs[i])?
                    .checked_sub(self.value(right_legs[piu])?)
                    .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "numeric underflow".to_string() })?;
                let coord = add_coord(&coord_offset, 0, right_leg_positions[i] - sum_coord(&coord_offset));
                let leaf = self.push_leaf(LeafNode {
                    value: Some(value),
                    position: right_leg_positions[i],
                    coord,
                    parent_index: -1,
                    forced_parent: true,
                    left_leg: Some(self.coord(right_legs[piu]).to_vec()),
                    right_leg: Some(self.coord(right_legs[i]).to_vec()),
                    difference_from: Some((right_legs[piu], right_legs[i])),
                })?;
                r_leaves.push(leaf);
            }
            else {
                right_leg_in_r.push(-1);
            }
        }
        for i in 0..r_leaves.len() {
            let mut pi = r_in_right_leg[i];
            loop {
                let ppi = right_leg_parents[pi];
                if ppi == -1 || right_leg_in_r[ppi as usize] == -1 {
                    break;
                }
                pi = ppi as usize;
                let parent_leaf_pos = right_leg_in_r[pi] as usize;
                if self.value(r_leaves[parent_leaf_pos])? < self.value(r_leaves[i])? {
                    if let Some(leaf) = self.leaf_mut(r_leaves[i]) {
                        leaf.parent_index = parent_leaf_pos as isize;
                    }
                    break;
                }
            }
        }
        self.push_branch(1, coord_offset, r_leaves)
    }

    fn get_last_position(&self, m: usize) -> Result<isize> {
        let mut m = m;
        while self.dim(m) > 1 {
            let Some(&first) = self.children(m).first()
            else {
                return failed("empty branch in getLastPosition");
            };
            m = first;
        }
        let Some(&last) = self.children(m).last()
        else {
            return failed("empty bottom row");
        };
        Ok(self.leaf(last)?.position)
    }

    fn find_highest_with_position(&self, m: usize, position: isize) -> Result<Option<usize>> {
        match &self.nodes[m].kind {
            NodeKind::Leaf(leaf) => Ok((leaf.position == position).then_some(m)),
            NodeKind::Branch(branch) => {
                if branch.children.is_empty() {
                    return Ok(None);
                }
                if branch.dim == 1 {
                    let mut min = 0usize;
                    let mut max = branch.children.len() - 1;
                    let first_pos = self.leaf(branch.children[min])?.position;
                    let last_pos = self.leaf(branch.children[max])?.position;
                    if first_pos > position || last_pos < position {
                        return Ok(None);
                    }
                    if first_pos == position {
                        return Ok(Some(branch.children[min]));
                    }
                    if last_pos == position {
                        return Ok(Some(branch.children[max]));
                    }
                    while min != max {
                        let mid = (min + max) / 2;
                        let mid_pos = self.leaf(branch.children[mid])?.position;
                        if mid_pos == position {
                            return Ok(Some(branch.children[mid]));
                        }
                        else if min == mid {
                            return Ok(None);
                        }
                        else if mid_pos < position {
                            min = mid;
                        }
                        else {
                            max = mid;
                        }
                    }
                    Ok(None)
                }
                else {
                    for &child in branch.children.iter().rev() {
                        let mut lowest_row = child;
                        while self.dim(lowest_row) > 1 {
                            match self.children(lowest_row).first().copied() {
                                Some(first) => lowest_row = first,
                                None => break,
                            }
                        }
                        if self.dim(lowest_row) > 0 && self.find_highest_with_position(lowest_row, position)?.is_some() {
                            if branch.dim == 2 {
                                return self.find_highest_with_position(lowest_row, position);
                            }
                            return self.find_highest_with_position(child, position);
                        }
                    }
                    Ok(None)
                }
            }
        }
    }

    fn index_from_coord(&self, m: usize, coord: &[isize], d: usize) -> Option<Vec<usize>> {
        let mut r = Vec::new();
        let mut m = m;
        loop {
            if self.dim(m) <= d {
                if equal_vector(Some(self.coord(m)), Some(coord), d) {
                    return Some(r);
                }
                return None;
            }
            if self.dim(m) == 1 {
                let want = coord.first().copied().unwrap_or(0);
                let mut found = None;
                for (i, &child) in self.children(m).iter().enumerate() {
                    if self.coord(child).first().copied().unwrap_or(0) == want {
                        found = Some((i, child));
                        break;
                    }
                }
                let (i, child) = found?;
                r.push(i);
                m = child;
            }
            else {
                let dim = self.dim(m);
                let raw = coord.get(dim - 1).copied().unwrap_or(0);
                if raw < 0 {
                    return None;
                }
                let i = raw as usize;
                let &child = self.children(m).get(i)?;
                r.push(i);
                m = child;
            }
        }
    }

    fn find_by_index(&self, m: usize, index: &[usize]) -> Option<usize> {
        let mut m = m;
        for &i in index {
            let children = self.children(m);
            let child = children.get(i)?;
            m = *child;
        }
        Some(m)
    }

    fn find_by_coord(&self, m: usize, coord: &[isize], d: usize) -> Option<usize> {
        let index = self.index_from_coord(m, coord, d)?;
        self.find_by_index(m, &index)
    }

    fn parent(&self, m: usize, node: usize) -> Result<Option<usize>> {
        let leaf = self.leaf(node)?;
        if leaf.parent_index == -1 {
            return Ok(None);
        }
        let Some(mut index) = self.index_from_coord(m, &leaf.coord, 0)
        else {
            return Ok(None);
        };
        let Some(last) = index.last_mut()
        else {
            return Ok(None);
        };
        if leaf.parent_index < 0 {
            return Ok(None);
        }
        *last = leaf.parent_index as usize;
        Ok(self.find_by_index(m, &index))
    }

    fn left_leg(&self, m: usize, node: usize) -> Result<Option<usize>> {
        let leaf = self.leaf(node)?;
        let Some(coord) = &leaf.left_leg
        else {
            return Ok(None);
        };
        Ok(self.find_by_coord(m, coord, 0))
    }

    fn right_leg(&self, m: usize, node: usize) -> Result<Option<usize>> {
        let leaf = self.leaf(node)?;
        let Some(coord) = &leaf.right_leg
        else {
            return Ok(None);
        };
        Ok(self.find_by_coord(m, coord, 0))
    }

    fn find_highest_below(&self, m: usize, sub: usize, position: isize) -> Result<Option<usize>> {
        let Some(index) = self.index_from_coord(m, self.coord(sub), self.dim(sub))
        else {
            return Ok(None);
        };
        let mut signed: Vec<isize> = index.into_iter().map(|i| i as isize).collect();
        loop {
            if signed.is_empty() {
                break;
            }
            *signed.last_mut().expect("nonempty") -= 1;
            while !signed.is_empty() && *signed.last().expect("nonempty") < 0 {
                signed.pop();
                if let Some(last) = signed.last_mut() {
                    *last -= 1;
                }
            }
            if signed.is_empty() {
                break;
            }
            let Ok(usize_index) = signed.iter().map(|i| usize::try_from(*i)).collect::<std::result::Result<Vec<usize>, _>>()
            else {
                continue;
            };
            if let Some(sub_id) = self.find_by_index(m, &usize_index) {
                if let Some(found) = self.find_highest_with_position(sub_id, position)? {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }

    fn ensure_children_len(&mut self, dest_sub: usize, target_len: usize) -> Result<()> {
        while self.children(dest_sub).len() < target_len {
            let index = self.children(dest_sub).len();
            if self.dim(dest_sub) <= 1 {
                return failed("cannot grow a dim <= 1 destination");
            }
            let coord = add_coord(self.coord(dest_sub), self.dim(dest_sub) - 1, index as isize);
            let child = self.push_branch(self.dim(dest_sub) - 1, coord, Vec::new())?;
            if let Some(children) = self.children_mut(dest_sub) {
                children.push(child);
            }
        }
        Ok(())
    }

    fn set_leaf_value(&mut self, id: usize, value: Option<u64>) -> Result<()> {
        let Some(leaf) = self.leaf_mut(id)
        else {
            return failed("expected leaf when assigning value");
        };
        leaf.value = value;
        Ok(())
    }

    fn set_leaf_parent(&mut self, id: usize, parent_index: isize) -> Result<()> {
        let Some(leaf) = self.leaf_mut(id)
        else {
            return failed("expected leaf when assigning parent");
        };
        leaf.parent_index = parent_index;
        Ok(())
    }

    fn expand(&mut self, s: usize, n: u64, leg_based_ascension: bool) -> Result<usize> {
        let mountain = s;
        let result = self.clone_tree(mountain)?;
        let bad_root = self.get_bad_root(mountain)?;
        let cut_position = self.get_last_position(mountain)?;
        let top_cut = self
            .find_highest_with_position(mountain, cut_position)?
            .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "top cut not found".to_string() })?;
        let mut cut_lookup = Some(top_cut);
        while let Some(cut_node) = cut_lookup {
            let coord = self.coord(cut_node).to_vec();
            let parent_row = self
                .find_by_coord(result, &coord, 1)
                .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "cut parent row not found".to_string() })?;
            if let Some(children) = self.children_mut(parent_row) {
                children.pop();
            }
            cut_lookup = self.right_leg(result, cut_node)?;
        }
        // The reference calls filterEmpty, whose slice call does not actually mutate. Keep
        // the same effective behavior.
        let mut below_copy_stack_base: Vec<(usize, usize, Option<usize>, isize, bool)> = Vec::new();
        let mut above_copy_stack_base: Vec<(usize, usize)> = Vec::new();
        let mut bad_root_position: isize = 0;
        if let Some(bad) = bad_root {
            bad_root_position = self.leaf(bad)?.position;
            let top_cut_index = self
                .index_from_coord(mountain, self.coord(top_cut), 0)
                .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "top cut index missing".to_string() })?;
            let mut crawl_index = top_cut_index.clone();
            if !crawl_index.is_empty() {
                crawl_index.pop();
            }
            let mut signed: Vec<isize> = crawl_index.iter().map(|i| *i as isize).collect();
            loop {
                if signed.is_empty() {
                    break;
                }
                let last = signed.last_mut().expect("nonempty");
                *last -= 1;
                while !signed.is_empty() && *signed.last().expect("nonempty") < 0 {
                    signed.pop();
                    if let Some(last) = signed.last_mut() {
                        *last -= 1;
                    }
                }
                if signed.is_empty() {
                    break;
                }
                let Ok(index): std::result::Result<Vec<usize>, _> = signed.iter().map(|i| usize::try_from(*i)).collect()
                else {
                    continue;
                };
                let Some(source_sub) = self.find_by_index(mountain, &index)
                else {
                    continue;
                };
                let Some(dest_sub) = self.find_by_index(result, &index)
                else {
                    continue;
                };
                below_copy_stack_base.push((source_sub, dest_sub, None, 0, false));
            }
            let mut above_crawl: Vec<usize> = crawl_index;
            let source_at_path = self
                .find_by_index(mountain, &above_crawl)
                .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "above copy base path missing".to_string() })?;
            if self.index_from_coord(result, self.coord(source_at_path), 1).is_some() {
                while let Some(source_sub) = self.find_by_index(mountain, &above_crawl) {
                    let Some(dest_sub) = self.find_by_index(result, &above_crawl)
                    else {
                        break;
                    };
                    above_copy_stack_base.insert(0, (source_sub, dest_sub));
                    let Some(last) = above_crawl.last_mut()
                    else {
                        break;
                    };
                    *last += 1;
                    loop {
                        if above_crawl.is_empty() {
                            break;
                        }
                        let prefix = &above_crawl[..above_crawl.len() - 1];
                        let parent = match self.find_by_index(mountain, prefix) {
                            Some(parent) => parent,
                            None => break,
                        };
                        let length = self.children(parent).len();
                        if *above_crawl.last().expect("nonempty") >= length {
                            above_crawl.pop();
                            if let Some(last) = above_crawl.last_mut() {
                                *last += 1;
                            }
                        }
                        else {
                            break;
                        }
                    }
                    if above_crawl.is_empty() {
                        break;
                    }
                }
            }
        }

        let mut i: u64 = 0;
        while bad_root.is_some() && i <= n {
            let ii = i as isize;
            let bad_position = bad_root_position;
            let delta = cut_position - bad_position;
            let x_start = if i == 0 { cut_position } else { bad_position + 1 };
            let x_end = cut_position + if i < n { 1 } else { 0 };
            let mut x = x_start;
            while x < x_end {
                let mut node_below: Option<usize> = None;
                let mut below_copy_stack = below_copy_stack_base.clone();
                while let Some(pop_item) = below_copy_stack.pop() {
                    let (source_sub, dest_sub, clean_copy_source, clean_copy_offset, ignore_below) = pop_item;
                    let source_dim = self.dim(source_sub);
                    let sub_cut = self.find_highest_with_position(source_sub, cut_position)?;
                    let sub_bad_root = self.find_highest_with_position(source_sub, bad_position)?;
                    let sub_bad_root_row =
                        if let Some(sbr) = sub_bad_root { self.find_by_coord(source_sub, self.coord(sbr), 1) } else { None };
                    let Some(top_node) = self.find_highest_with_position(source_sub, x)?
                    else {
                        continue;
                    };
                    let is_ascending = if let Some(row) = sub_bad_root_row {
                        if leg_based_ascension {
                            let mut node_in_sub_bad_root_row = self.find_highest_with_position(row, x)?;
                            while let Some(candidate) = node_in_sub_bad_root_row {
                                let leaf = self.leaf(candidate)?;
                                if leaf.position <= bad_position {
                                    break;
                                }
                                let left_leg_position = match &leaf.left_leg {
                                    Some(coord) => sum_coord(coord),
                                    None => leaf.position - 1,
                                };
                                node_in_sub_bad_root_row = self.find_highest_with_position(row, left_leg_position)?;
                            }
                            node_in_sub_bad_root_row
                                .map(|id| self.leaf(id).map(|leaf| leaf.position == bad_position))
                                .transpose()?
                                .unwrap_or(false)
                        }
                        else {
                            let second = self.coord(row).get(1).copied().unwrap_or(0);
                            let reference_row = if second != 0 {
                                let adjusted = add_coord(self.coord(row), 1, -1);
                                self.find_by_coord(source_sub, &adjusted, 1).unwrap_or(row)
                            }
                            else {
                                row
                            };
                            let mut node_in_reference = self.find_highest_with_position(reference_row, x)?;
                            while let Some(candidate) = node_in_reference {
                                if self.leaf(candidate)?.position <= bad_position {
                                    break;
                                }
                                node_in_reference = self.parent(reference_row, candidate)?;
                            }
                            node_in_reference
                                .map(|id| self.leaf(id).map(|leaf| leaf.position == bad_position))
                                .transpose()?
                                .unwrap_or(false)
                        }
                    }
                    else {
                        false
                    };
                    if source_dim == 1 {
                        let position = x + delta * ii;
                        let (source_node, source_left_leg_position) = if let Some(cs) = clean_copy_source {
                            let source_node = self.find_highest_with_position(cs, x)?.ok_or_else(|| {
                                OmegaYError::ExpansionFailed { reason: "clean source node missing".to_string() }
                            })?;
                            let source_left = match &self.leaf(source_node)?.left_leg {
                                Some(coord) => sum_coord(coord),
                                None => x - 1,
                            };
                            (source_node, source_left)
                        }
                        else {
                            let source_node = self
                                .find_highest_with_position(source_sub, x)?
                                .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "source node missing".to_string() })?;
                            let source_left = match &self.leaf(source_node)?.left_leg {
                                Some(coord) => sum_coord(coord),
                                None => -1,
                            };
                            (source_node, source_left)
                        };
                        let left_leg_position = if source_left_leg_position >= bad_position {
                            source_left_leg_position + delta * ii
                        }
                        else {
                            source_left_leg_position
                        };
                        let node_left_down = self.find_highest_below(result, dest_sub, left_leg_position)?;
                        let left_leg_coord = node_left_down.map(|id| self.coord(id).to_vec());
                        let right_leg_coord = node_below.map(|id| self.coord(id).to_vec());
                        if let Some(nb) = node_below {
                            if equal_vector(left_leg_coord.as_deref(), right_leg_coord.as_deref(), 1) {
                                let Some(left_coord) = left_leg_coord.as_deref()
                                else {
                                    return failed("missing left leg coord");
                                };
                                let left_index = self.index_from_coord(result, left_coord, 0).ok_or_else(|| {
                                    OmegaYError::ExpansionFailed { reason: "left leg index missing".to_string() }
                                })?;
                                let parent_index = left_index.last().copied().ok_or_else(|| OmegaYError::ExpansionFailed {
                                    reason: "left leg index empty".to_string(),
                                })?;
                                self.set_leaf_parent(nb, parent_index as isize)?;
                            }
                            else {
                                self.set_leaf_parent(nb, -1)?;
                            }
                        }
                        let coord = add_coord(self.coord(dest_sub), 0, position - sum_coord(self.coord(dest_sub)));
                        let new_leaf = self.push_leaf(LeafNode {
                            value: None,
                            position,
                            coord,
                            parent_index: -1,
                            forced_parent: self.leaf(source_node)?.forced_parent,
                            left_leg: left_leg_coord,
                            right_leg: right_leg_coord,
                            difference_from: None,
                        })?;
                        if let Some(children) = self.children_mut(dest_sub) {
                            children.push(new_leaf);
                        }
                        node_below = Some(new_leaf);
                    }
                    else {
                        let sub_cut_height = sub_cut.and_then(|id| self.coord(id).get(source_dim - 1).copied()).unwrap_or(0);
                        let sub_bad_root_height =
                            sub_bad_root.and_then(|id| self.coord(id).get(source_dim - 1).copied()).unwrap_or(0);
                        let top_node_height = self.coord(top_node).get(source_dim - 1).copied().unwrap_or(0);
                        if is_ascending {
                            if let Some(cs) = clean_copy_source {
                                let mut generations = 0isize;
                                let node_in_clean = self
                                    .find_highest_with_position(cs, x)?
                                    .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "clean node missing".to_string() })?;
                                if self.leaf(node_in_clean)?.left_leg.is_some() {
                                    let mut low = node_in_clean;
                                    let mut guard = 0usize;
                                    while self.leaf(low)?.position > bad_position {
                                        let target = sum_coord(self.leaf(low)?.left_leg.as_deref().ok_or_else(|| {
                                            OmegaYError::ExpansionFailed { reason: "left leg missing".to_string() }
                                        })?);
                                        low = self.find_highest_with_position(cs, target)?.ok_or_else(|| {
                                            OmegaYError::ExpansionFailed { reason: "clean ancestor missing".to_string() }
                                        })?;
                                        generations += 1;
                                        guard += 1;
                                        if guard > MAX_EXPANDED_ENTRIES {
                                            return failed("clean copy ancestor cycle");
                                        }
                                    }
                                }
                                else {
                                    generations = x - bad_position;
                                }
                                let last_replaced_cut = self.find_highest_with_position(dest_sub, bad_position + delta * ii)?;
                                let last_replaced_cut_height =
                                    last_replaced_cut.and_then(|id| self.coord(id).get(source_dim - 1).copied()).unwrap_or(0);
                                let target_height = if i == 0 {
                                    top_node_height
                                }
                                else {
                                    last_replaced_cut_height + generations - clean_copy_offset
                                };
                                if ignore_below {
                                    let needed = (target_height + 1).max(0) as usize;
                                    self.ensure_children_len(dest_sub, needed)?;
                                    for j in (0..=target_height).rev() {
                                        let dest_child = self.child_at(dest_sub, j)?;
                                        let source_child = self.child_at(source_sub, sub_bad_root_height)?;
                                        below_copy_stack.push((
                                            source_child,
                                            dest_child,
                                            Some(cs),
                                            (j - last_replaced_cut_height + clean_copy_offset).max(0),
                                            true,
                                        ));
                                    }
                                }
                                else {
                                    if last_replaced_cut.is_none() || clean_copy_offset != 0 {
                                        return failed("Something went wrong");
                                    }
                                    let needed = (target_height + 1).max(0) as usize;
                                    self.ensure_children_len(dest_sub, needed)?;
                                    for j in (0..=target_height).rev() {
                                        if j < sub_bad_root_height {
                                            let source_child = self.child_at(source_sub, j)?;
                                            let dest_child = self.child_at(dest_sub, j)?;
                                            below_copy_stack.push((source_child, dest_child, None, 0, false));
                                        }
                                        else {
                                            let source_child = self.child_at(source_sub, sub_bad_root_height)?;
                                            let dest_child = self.child_at(dest_sub, j)?;
                                            below_copy_stack.push((
                                                source_child,
                                                dest_child,
                                                Some(cs),
                                                (j - last_replaced_cut_height + clean_copy_offset).max(0),
                                                j > sub_bad_root_height,
                                            ));
                                        }
                                    }
                                }
                            }
                            else {
                                if clean_copy_offset != 0 {
                                    return failed("Something went wrong");
                                }
                                if ignore_below {
                                    let last_replaced_cut =
                                        self.find_highest_with_position(dest_sub, bad_position + delta * ii)?;
                                    let last_replaced_cut_height = last_replaced_cut
                                        .and_then(|id| self.coord(id).get(source_dim - 1).copied())
                                        .unwrap_or(0);
                                    let target_height =
                                        if i == 0 { top_node_height } else { last_replaced_cut_height + top_node_height };
                                    let needed = (target_height - sub_bad_root_height + 1).max(0) as usize;
                                    self.ensure_children_len(dest_sub, needed)?;
                                    for j in (sub_bad_root_height..=target_height).rev() {
                                        let dest_index = j - sub_bad_root_height;
                                        let dest_child = self.child_at(dest_sub, dest_index)?;
                                        if j < last_replaced_cut_height
                                            + sub_bad_root_height
                                            + if source_dim == 2 { 1 } else { 0 }
                                        {
                                            let source_child = self.child_at(source_sub, sub_bad_root_height)?;
                                            let Some(row) = sub_bad_root_row
                                            else {
                                                return failed("missing sub bad root row");
                                            };
                                            below_copy_stack.push((source_child, dest_child, Some(row), 0, true));
                                        }
                                        else {
                                            let source_child = self.child_at(source_sub, j - last_replaced_cut_height)?;
                                            below_copy_stack.push((
                                                source_child,
                                                dest_child,
                                                None,
                                                0,
                                                j == last_replaced_cut_height + sub_bad_root_height,
                                            ));
                                        }
                                    }
                                }
                                else {
                                    let top_limit = top_node_height + (sub_cut_height - sub_bad_root_height) * ii;
                                    self.ensure_children_len(dest_sub, (top_limit + 1).max(0) as usize)?;
                                    for j in (0..=top_limit).rev() {
                                        let dest_child = self.child_at(dest_sub, j)?;
                                        if j < sub_bad_root_height {
                                            let source_child = self.child_at(source_sub, j)?;
                                            below_copy_stack.push((source_child, dest_child, None, 0, false));
                                        }
                                        else if j < sub_bad_root_height
                                            + (sub_cut_height - sub_bad_root_height) * ii
                                            + if source_dim == 2 { 1 } else { 0 }
                                        {
                                            let source_child = self.child_at(source_sub, sub_bad_root_height)?;
                                            let Some(row) = sub_bad_root_row
                                            else {
                                                return failed("missing sub bad root row");
                                            };
                                            below_copy_stack.push((
                                                source_child,
                                                dest_child,
                                                Some(row),
                                                0,
                                                j > sub_bad_root_height,
                                            ));
                                        }
                                        else {
                                            let source_child =
                                                self.child_at(source_sub, j - (sub_cut_height - sub_bad_root_height) * ii)?;
                                            below_copy_stack.push((
                                                source_child,
                                                dest_child,
                                                None,
                                                0,
                                                i != 0
                                                    && j == sub_bad_root_height + (sub_cut_height - sub_bad_root_height) * ii,
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                        else {
                            if clean_copy_source.is_some() || clean_copy_offset != 0 || ignore_below {
                                return failed("Something went wrong");
                            }
                            let needed = (top_node_height + 1).max(0) as usize;
                            self.ensure_children_len(dest_sub, needed)?;
                            for j in (0..=top_node_height).rev() {
                                let source_child = self.child_at(source_sub, j)?;
                                let dest_child = self.child_at(dest_sub, j)?;
                                below_copy_stack.push((source_child, dest_child, None, 0, false));
                            }
                        }
                    }
                }

                let above_copy_source_x = if x == cut_position { bad_position } else { x };
                let mut above_copy_stack = above_copy_stack_base.clone();
                while let Some((source_sub, dest_sub)) = above_copy_stack.pop() {
                    let Some(top_node) = self.find_highest_with_position(source_sub, above_copy_source_x)?
                    else {
                        continue;
                    };
                    let source_dim = self.dim(source_sub);
                    if source_dim == 1 {
                        let position = x + delta * ii;
                        let node_in_source = top_node;
                        let source_left = match &self.leaf(node_in_source)?.left_leg {
                            Some(coord) => sum_coord(coord),
                            None => -1,
                        };
                        let left_leg_position =
                            if source_left >= bad_position { source_left + delta * ii } else { source_left };
                        let node_left_down = self.find_highest_below(result, dest_sub, left_leg_position)?;
                        let left_leg_coord = node_left_down.map(|id| self.coord(id).to_vec());
                        let right_leg_coord = node_below.map(|id| self.coord(id).to_vec());
                        if let Some(nb) = node_below {
                            if equal_vector(left_leg_coord.as_deref(), right_leg_coord.as_deref(), 1) {
                                let Some(left_coord) = left_leg_coord.as_deref()
                                else {
                                    return failed("missing left leg coord");
                                };
                                let left_index = self.index_from_coord(result, left_coord, 0).ok_or_else(|| {
                                    OmegaYError::ExpansionFailed { reason: "left leg index missing".to_string() }
                                })?;
                                let parent_index = left_index.last().copied().ok_or_else(|| OmegaYError::ExpansionFailed {
                                    reason: "left leg index empty".to_string(),
                                })?;
                                self.set_leaf_parent(nb, parent_index as isize)?;
                            }
                            else {
                                self.set_leaf_parent(nb, -1)?;
                            }
                        }
                        let coord = add_coord(self.coord(dest_sub), 0, position - sum_coord(self.coord(dest_sub)));
                        let new_leaf = self.push_leaf(LeafNode {
                            value: None,
                            position,
                            coord,
                            parent_index: -1,
                            forced_parent: self.leaf(node_in_source)?.forced_parent,
                            left_leg: left_leg_coord,
                            right_leg: right_leg_coord,
                            difference_from: None,
                        })?;
                        if let Some(children) = self.children_mut(dest_sub) {
                            children.push(new_leaf);
                        }
                        node_below = Some(new_leaf);
                    }
                    else {
                        let top_node_height = self.coord(top_node).get(source_dim - 1).copied().unwrap_or(0);
                        for j in (0..=top_node_height).rev() {
                            let source_child = self.child_at(source_sub, j)?;
                            let dest_child = self.child_at(dest_sub, j)?;
                            above_copy_stack.push((source_child, dest_child));
                        }
                    }
                }
                x += 1;
            }
            i += 1;
        }

        // Build number from left to right, top to bottom.
        let mut last_bottom = result;
        while self.dim(last_bottom) > 0 {
            if self.dim(last_bottom) == 1 {
                let children = self.children(last_bottom);
                match children.last().copied() {
                    Some(last) => last_bottom = last,
                    None => {
                        last_bottom = usize::MAX;
                        break;
                    }
                }
            }
            else {
                match self.children(last_bottom).first().copied() {
                    Some(first) => last_bottom = first,
                    None => {
                        last_bottom = usize::MAX;
                        break;
                    }
                }
            }
        }
        let result_length = if last_bottom == usize::MAX { 0 } else { self.leaf(last_bottom)?.position };
        let mut x = 0isize;
        while x <= result_length {
            let mut node = self.find_highest_with_position(result, x)?;
            let mut above_node: Option<usize> = None;
            while let Some(current) = node {
                if self.leaf(current)?.value.is_none() {
                    let value = if let Some(above) = above_node {
                        let pseudo = self
                            .left_leg(result, above)?
                            .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "Mountain not complete".to_string() })?;
                        let parent_value = self.value(pseudo)?;
                        let above_value = self.value(above)?;
                        parent_value
                            .checked_add(above_value)
                            .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "numeric overflow".to_string() })?
                    }
                    else {
                        1
                    };
                    self.set_leaf_value(current, Some(value))?;
                }
                above_node = Some(current);
                node = self.right_leg(result, current)?;
            }
            x += 1;
        }
        Ok(result)
    }

    fn child_at(&self, id: usize, index: isize) -> Result<usize> {
        if index < 0 {
            return failed("negative child index");
        }
        self.children(id)
            .get(index as usize)
            .copied()
            .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "child index out of range".to_string() })
    }

    fn get_bad_root(&self, mountain: usize) -> Result<Option<usize>> {
        let last_position = self.get_last_position(mountain)?;
        let top = self
            .find_highest_with_position(mountain, last_position)?
            .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "last node missing".to_string() })?;
        self.left_leg(mountain, top)
    }
}

/// 一次 ω-Y 基本列展开。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OmegaYExpansion {
    /// 是否为仅删尾的后继步。
    pub successor: bool,
    /// 展开后的数值词。
    pub result: OmegaY,
}

/// 在指标 `index` 处按官方默认设置展开 ω-Y 数值词（`legBasedAscension=false`）。
pub fn expand(term: &OmegaY, index: u64) -> Result<OmegaYExpansion> {
    expand_with_record(term, index, false).map(|(step, _)| step)
}

/// 展开 ω-Y 数值词并返回与算法同源的块记录；可显式选择官方升支变体。
pub fn expand_with_record(
    term: &OmegaY,
    index: u64,
    leg_based_ascension: bool,
) -> Result<(OmegaYExpansion, Option<ExpansionRecord>)> {
    if term.entries.is_empty() {
        return Err(OmegaYError::ExpansionFailed { reason: "empty word has no fundamental sequence".to_string() });
    }
    if *term.entries.last().expect("nonempty") == 1 {
        let mut entries = term.entries.clone();
        let removed = entries.pop().map(|value| value.to_string());
        let good: Vec<String> = entries.iter().map(u64::to_string).collect();
        let result = OmegaY { entries };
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
        return Ok((OmegaYExpansion { successor: true, result }, Some(record)));
    }
    let mut arena = Arena::default();
    let elems: Vec<Elem> = term
        .entries
        .iter()
        .enumerate()
        .map(|(i, &value)| Elem { value, position: i as isize, parent_index: -1, forced_parent: false })
        .collect();
    let mountain = arena.parse_mountain(&elems)?;
    let bad_root = arena.get_bad_root(mountain)?.map(|id| arena.leaf(id).map(|leaf| leaf.position)).transpose()?;
    let root = match bad_root {
        Some(position) if position >= 0 => Some(position as usize),
        Some(_) => return Err(OmegaYError::ExpansionFailed { reason: "negative bad root position".to_string() }),
        None => None,
    };
    let expanded = arena.expand(mountain, index, leg_based_ascension)?;
    let entries = if arena.children(expanded).is_empty() {
        Vec::new()
    }
    else {
        let mut bottom = expanded;
        while arena.dim(bottom) > 1 {
            bottom = arena
                .children(bottom)
                .first()
                .copied()
                .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "empty bottom branch".to_string() })?;
        }
        let entries: Vec<u64> = arena.children(bottom).iter().map(|&child| arena.value(child)).collect::<Result<Vec<_>>>()?;
        entries
    };
    if entries.len() > MAX_EXPANDED_ENTRIES {
        return Err(OmegaYError::TooLarge { limit: MAX_EXPANDED_ENTRIES });
    }
    let kept = term.entries.len() - 1;
    if entries.len() < kept || entries[..kept] != term.entries[..kept] {
        return Err(OmegaYError::ExpansionFailed { reason: "expansion no longer extends the kept prefix".to_string() });
    }
    let record = match root {
        Some(root) if root <= kept => ExpansionRecord {
            root: Some(root),
            active_row: 0,
            width: kept - root,
            good: term.entries[..root].iter().map(u64::to_string).collect(),
            bad: term.entries[root..kept].iter().map(u64::to_string).collect(),
            copies: index,
            removed: term.entries.last().map(u64::to_string),
            added: entries[kept..].iter().map(u64::to_string).collect(),
            result: OmegaY { entries: entries.clone() }.display(),
        },
        Some(_) => {
            return Err(OmegaYError::ExpansionFailed { reason: "bad root is beyond the kept prefix".to_string() });
        }
        None => ExpansionRecord {
            root: None,
            active_row: 0,
            width: 0,
            good: term.entries[..kept].iter().map(u64::to_string).collect(),
            bad: Vec::new(),
            copies: 0,
            removed: term.entries.last().map(u64::to_string),
            added: entries[kept..].iter().map(u64::to_string).collect(),
            result: OmegaY { entries: entries.clone() }.display(),
        },
    };
    Ok((OmegaYExpansion { successor: false, result: OmegaY { entries } }, Some(record)))
}

// A compact diagnostic view used by tests and future diagram adapters. It intentionally
// exposes only coordinates and values of the bottom row, never internal mutable nodes.
/// 一次展开后底层叶节点的只读摘要。
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OmegaYRowSummary {
    /// 每个叶节点的坐标。
    pub coord: Vec<isize>,
    /// 叶节点 `position`。
    pub position: isize,
    /// 叶节点值。
    pub value: u64,
    /// 父节点在行内的下标（-1 为无）。
    pub parent_index: isize,
}

/// 便于诊断的有限展开结果：返回底层行摘要。只执行有限自然数指标。
pub fn expand_bottom_summary(text: &str, index: u64) -> Result<Vec<OmegaYRowSummary>> {
    let term = parse(text)?;
    let mut arena = Arena::default();
    let elems: Vec<Elem> = term
        .entries
        .iter()
        .enumerate()
        .map(|(i, &value)| Elem { value, position: i as isize, parent_index: -1, forced_parent: false })
        .collect();
    let mountain = arena.parse_mountain(&elems)?;
    let expanded = arena.expand(mountain, index, false)?;
    let mut bottom = expanded;
    while arena.dim(bottom) > 1 {
        bottom = arena
            .children(bottom)
            .first()
            .copied()
            .ok_or_else(|| OmegaYError::ExpansionFailed { reason: "empty bottom branch".to_string() })?;
    }
    let mut out = Vec::new();
    for &child in arena.children(bottom) {
        let leaf = arena.leaf(child)?;
        out.push(OmegaYRowSummary {
            coord: leaf.coord.clone(),
            position: leaf.position,
            value: leaf.value.unwrap_or(0),
            parent_index: leaf.parent_index,
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(text: &str, index: u64) -> String {
        expand(&parse(text).unwrap(), index).unwrap().result.display()
    }

    #[test]
    fn matches_official_reference_samples() {
        assert_eq!(at("1", 0), "0");
        assert_eq!(at("1,2", 0), "1");
        assert_eq!(at("1,2", 1), "1,1");
        assert_eq!(at("1,2", 2), "1,1,1");
        assert_eq!(at("1,3", 0), "1");
        assert_eq!(at("1,3", 1), "1,2");
        assert_eq!(at("1,3", 2), "1,2,4");
        assert_eq!(at("1,2,3", 0), "1,2");
        assert_eq!(at("1,2,3", 1), "1,2,2");
        assert_eq!(at("1,2,3", 2), "1,2,2,2");
        assert_eq!(at("1,4", 0), "1");
        assert_eq!(at("1,4", 1), "1,3");
        assert_eq!(at("1,4", 2), "1,3,10");
        assert_eq!(at("1,4,16", 0), "1,4");
        assert_eq!(at("1,4,16", 1), "1,4,15,57");
        assert_eq!(at("1,4,16", 2), "1,4,15,57,230,1011");
    }

    #[test]
    fn records_the_kept_prefix_removed_tail_and_added_copies() {
        let term = parse("1,4,16").unwrap();
        let mut budget = Budget::new(128);
        let mut trace = Vec::new();
        let (outcome, record) = expand_recorded(&term, 1, &mut budget, &mut trace).unwrap();
        let FsOutcome::Expanded(result) = outcome
        else {
            panic!("expected expanded w-y result");
        };
        assert_eq!(result.display(), "1,4,15,57");
        let record = record.expect("expanded record");
        assert_eq!(record.root, Some(0));
        assert_eq!(record.width, 2);
        assert_eq!(record.good, Vec::<String>::new());
        assert_eq!(record.bad, vec!["1".to_string(), "4".to_string()]);
        assert_eq!(record.copies, 1);
        assert_eq!(record.removed.as_deref(), Some("16"));
        assert_eq!(record.added, vec!["15".to_string(), "57".to_string()]);
        assert_eq!(record.result, "1,4,15,57");
    }

    #[test]
    fn successor_record_has_no_root_and_no_copies() {
        let term = parse("1,2,1").unwrap();
        let mut budget = Budget::new(128);
        let mut trace = Vec::new();
        let (outcome, record) = expand_recorded(&term, 0, &mut budget, &mut trace).unwrap();
        let FsOutcome::Expanded(result) = outcome
        else {
            panic!("expected expanded w-y successor");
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

    #[test]
    fn leg_based_ascension_variant_matches_official_reference_corpus() {
        let cases = [
            ("1,4,16", 1, "1,4,15,57"),
            ("1,4,16", 2, "1,4,15,57,230,1011"),
            ("1,2,4,5,4", 1, "1,2,4,5,3,5,6"),
            ("1,2,4,5,4,4", 1, "1,2,4,5,4,3,5,6,5"),
            ("1,1,2,4,5,4", 1, "1,1,2,4,5,3,5,6"),
            ("1,2,4,5,4,5,4", 1, "1,2,4,5,4,5,3,5,6,5,6"),
            ("1,4,16,18,17,16,18", 1, "1,4,16,18,17,16,17,21,37,55,72,88"),
        ];
        for (text, index, expected) in cases {
            let term = parse(text).unwrap();
            let mut budget = Budget::new(1024);
            let mut trace = Vec::new();
            let (outcome, record) = expand_recorded_with(&term, index, &mut budget, &mut trace, true).unwrap();
            let FsOutcome::Expanded(result) = outcome
            else {
                panic!("expected expanded variant for {text}[{index}]");
            };
            assert_eq!(result.display(), expected, "{text}[{index}] ascension=true");
            assert!(record.is_some(), "{text}[{index}] keeps a block record");
            assert_eq!(
                trace.last().map(|step| step.rule.as_str()),
                Some("w-y/fundamental-sequence@2"),
                "{text}[{index}] uses the explicit rule version"
            );
            let mut default_trace = Vec::new();
            let (default_outcome, _) = expand_recorded_with(&term, index, &mut budget, &mut default_trace, false).unwrap();
            let FsOutcome::Expanded(default_result) = default_outcome
            else {
                panic!("expected default expansion for {text}[{index}]");
            };
            assert_eq!(default_result.display(), expected, "{text}[{index}] ascension=false");
            assert_eq!(default_trace.last().map(|step| step.rule.as_str()), Some("w-y/fundamental-sequence@1"),);
        }
    }

    fn assert_slices(text: &str, expected: &[Vec<(u64, isize, Option<usize>)>]) {
        let view = mountain_view(text).unwrap();
        assert_eq!(view.slices.len(), expected.len(), "{text}: slice count");
        for (r, (slice, expected_leaves)) in view.slices.iter().zip(expected).enumerate() {
            assert_eq!(slice.leaves.len(), expected_leaves.len(), "{text} r{r} leaf count");
            for (leaf, &(value, position, parent)) in slice.leaves.iter().zip(expected_leaves.iter()) {
                assert_eq!(leaf.value, value, "{text} r{r} value");
                assert_eq!(leaf.position, position, "{text} r{r} position");
                assert_eq!(leaf.parent, parent, "{text} r{r} parent");
            }
        }
    }

    #[test]
    fn mountain_view_1_4_16_slices_match_reference() {
        assert_slices(
            "1,4,16",
            &[
                vec![(1, 0, None), (4, 1, Some(0)), (16, 2, Some(1))],
                vec![(3, 1, None), (12, 2, Some(0))],
                vec![(9, 2, None)],
                vec![(2, 1, None), (6, 2, Some(0))],
                vec![(4, 2, None)],
                vec![(2, 2, None)],
                vec![(1, 1, None), (1, 2, None)],
            ],
        );
    }

    #[test]
    fn mountain_view_regression_other_words() {
        assert_slices(
            "1,1,3,2,5",
            &[
                vec![(1, 0, None), (1, 1, None), (3, 2, Some(1)), (2, 3, Some(1)), (5, 4, Some(3))],
                vec![(2, 2, None), (1, 3, None), (3, 4, Some(1))],
                vec![(2, 4, None)],
                vec![(1, 2, None), (1, 4, None)],
            ],
        );
        assert_slices(
            "1,2,1,3",
            &[
                vec![(1, 0, None), (2, 1, Some(0)), (1, 2, None), (3, 3, Some(2))],
                vec![(1, 1, None), (2, 3, None)],
                vec![(1, 3, None)],
            ],
        );
        assert_slices(
            "1,2,4,8,16",
            &[
                vec![(1, 0, None), (2, 1, Some(0)), (4, 2, Some(1)), (8, 3, Some(2)), (16, 4, Some(3))],
                vec![(1, 1, None), (2, 2, Some(0)), (4, 3, Some(1)), (8, 4, Some(2))],
                vec![(1, 2, None), (2, 3, Some(0)), (4, 4, Some(1))],
                vec![(1, 3, None), (2, 4, Some(0))],
                vec![(1, 4, None)],
            ],
        );
    }

    #[test]
    fn seven_column_difference_origins_are_real_stable_addresses() {
        let view = mountain_view("1,6,30,155,575,1046,867").unwrap();
        assert_eq!(view.slices.len(), 19);
        let total_leaves: usize = view.slices.iter().map(|slice| slice.leaves.len()).sum();
        assert_eq!(total_leaves, 60);
        let mut differences = 0usize;
        let mut cross_endpoint = 0usize;
        let mut rows_with_cross = std::collections::BTreeMap::new();
        for (row, slice) in view.slices.iter().enumerate() {
            for leaf in &slice.leaves {
                let Some(difference) = leaf.difference.as_ref()
                else {
                    assert_eq!(row, 0, "only the original slice has ordinary leaves in this word");
                    continue;
                };
                let minuend = &difference.minuend;
                let subtrahend = &difference.subtrahend;
                assert_eq!(leaf.value, minuend.value - subtrahend.value, "r{row} value");
                assert_eq!(leaf.position, minuend.position, "r{row} keeps the minuend position");
                for origin in [minuend, subtrahend] {
                    let source = &view.slices[origin.slice].leaves[origin.leaf];
                    assert_eq!(origin.value, source.value, "r{row} origin value");
                    assert_eq!(origin.position, source.position, "r{row} origin position");
                    assert_eq!(origin.coord, source.coord, "r{row} origin coord");
                }
                if row <= 10 {
                    differences += 1;
                    if minuend.slice != subtrahend.slice {
                        cross_endpoint += 1;
                        *rows_with_cross.entry(row).or_insert(0usize) += 1;
                    }
                }
            }
        }
        assert_eq!(differences, 39, "r0-r10 differences");
        assert_eq!(cross_endpoint, 13, "r0-r10 cross-slice endpoint differences");
        assert_eq!(rows_with_cross.get(&5), Some(&6));
        assert_eq!(rows_with_cross.get(&8), Some(&5));
        assert_eq!(rows_with_cross.get(&10), Some(&2));
        let expected_r5 = [
            ("4", 1, 0, 5, 0, 0, 1, 0),
            ("14", 2, 0, 19, 1, 0, 5, 1),
            ("63", 3, 0, 82, 2, 0, 19, 2),
            ("30", 4, 0, 112, 3, 0, 82, 3),
            ("13", 3, 2, 32, 2, 0, 19, 2),
            ("47", 3, 3, 66, 2, 0, 19, 2),
        ];
        for (leaf, (value, min_slice, min_leaf, min_value, sub_slice, sub_leaf, sub_value, sub_pos)) in
            view.slices[5].leaves.iter().zip(expected_r5)
        {
            let difference = leaf.difference.as_ref().unwrap();
            assert_eq!(leaf.value.to_string(), value);
            assert_eq!(
                (difference.minuend.slice, difference.minuend.leaf, difference.minuend.value),
                (min_slice, min_leaf, min_value)
            );
            assert_eq!(
                (difference.subtrahend.slice, difference.subtrahend.leaf, difference.subtrahend.value),
                (sub_slice, sub_leaf, sub_value)
            );
            assert_eq!(difference.subtrahend.position, sub_pos);
        }
        assert_eq!(view.slices[10].leaves.iter().map(|leaf| leaf.value).collect::<Vec<_>>(), vec![17, 1]);
    }

    #[test]
    fn mountain_view_rejects_before_allocating_when_node_limit_exceeded() {
        let limited = mountain_view_with_limit("1,4,16", 4);
        let Err(OmegaYError::TooLarge { .. }) = limited
        else {
            panic!("expected a TooLarge rejection under the tiny node limit");
        };
        assert!(mountain_view("1,4,16").is_ok(), "the normal mountain must still build under the default limit");
        let Err(OmegaYError::TooLarge { .. }) = mountain_view("1,4294967297")
        else {
            panic!("the huge word must be rejected under the default node budget");
        };
    }
}
