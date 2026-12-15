//! Kirby–Paris 九头蛇记法。
//!
//! 来源定义是
//! <https://wiki.googology.top/index.php/Kirby-Paris_Hydra>。九头蛇是一棵
//! 用括号写出的有限有序有根树：文本 `()` 是
//! 裸根，而 `(F)` 是以 `F` 为孩子森林的根，其中森林是
//! 若干树的连接。
//!
//! 序数分配是来源的 `o`：孩子森林为
//! `F` 的节点表示 `Σ_{c ∈ F} ω^{o(c)}`。每棵九头蛇都表示一个低于
//! ε₀ 的序数。不同的树可以共享同一序数，因为 `ω^0 + ω^1 = ω^1`；本
//! 构建会通过 Cantor 范式对九头蛇规范化，从而
//! 显示出的树是逆映射所产生的唯一树。
//!
//! 比较与排序使用精确的 Cantor 范式值（两个
//! 桥在低于 ε₀ 的序数上都全定义）。基本列是
//! 该序数的基本列，转换回规范树；砍伐游戏不是
//! ω 索引的基本列，也不会作为基本列暴露。

/// 本记法规则集的版本。
pub const VERSION: &str = "1";

use std::cmp::Ordering;

use googology_ordinal::cnf::{self, Cnf};
use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, StepKind},
};

/// 实际生成的树的硬性表示上限。
pub const MAX_NODES: usize = 100_000;

/// 硬性嵌套上限，其选取使递归序数映射保持在
/// 常规栈之内。
pub const MAX_DEPTH: usize = 4096;

/// 单次砍伐步最多可附着的副本数量。
pub const MAX_COPIES: u64 = 100_000;

/// Kirby–Paris 九头蛇的一个节点。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Node {
    /// 按书写顺序排列的孩子森林。
    pub children: Vec<Node>,
}

/// 一棵 Kirby–Paris 九头蛇：根节点及其孩子森林。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hydra {
    /// 根节点。它的孩子是表层文本的顶层森林。
    pub root: Node,
}

/// 一次基本列观察的结果。
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// 该规则产生了一棵严格更小的九头蛇。
    Expanded(Hydra),
    /// 该规则不适用于此九头蛇。
    NotApplicable(Reason),
}

/// 一次砍伐步的结果。
#[derive(Debug, Clone)]
pub enum ChopOutcome {
    /// 该规则产生了下一个字面树。
    Chopped(Hydra),
    /// 该九头蛇已经是裸根。
    Finished,
}

/// 解析九头蛇表达式时的失败。
///
/// 每个变体都拥有自己稳定的线路码与结构化参数；过渡性的
/// [`GogError`] 包装只在边界处产生。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "hydra")]
pub enum HydraParseError {
    /// 输入为空。
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    /// 某个词元不符合文法。
    InvalidTerm {
        /// 从 1 开始的字符位置，或在输入结束时为输入长度。
        position: usize,
        /// 解析器在该位置所期望的内容。
        expected: String,
        /// 实际读到的字符（若读到一个）。
        found: Option<String>,
    },
    /// 该树超出某项表示上限。
    TooLarge {
        /// `nodes` 或 `nesting`。
        dimension: String,
        /// 接受的最大计数。
        limit: usize,
        /// 项中写出的计数。
        found: usize,
    },
}

impl HydraParseError {
    /// 由过渡性 [`GogError`] 边界携带的旧版代码。
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::Empty => ErrorCode::InputEmpty,
            Self::InvalidTerm { .. } => ErrorCode::HydraInvalidTerm,
            Self::TooLarge { .. } => ErrorCode::HydraTooLarge,
        }
    }
}

impl From<HydraParseError> for GogError {
    fn from(error: HydraParseError) -> Self {
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

impl Hydra {
    /// 裸根，其序数为零。
    pub fn zero() -> Self {
        Self { root: Node { children: Vec::new() } }
    }

    /// 此九头蛇的序数值。
    ///
    /// 结果受构造时施加的节点上限约束，因此
    /// 系数相加永不溢出。
    pub fn to_cnf(&self) -> Cnf {
        node_to_cnf(&self.root)
    }

    /// 低于 ε₀ 的序数所对应的规范九头蛇。
    pub fn from_cnf(value: &Cnf) -> Result<Self> {
        let (root, _) = node_from_cnf(value, 0)?;
        Ok(Self { root })
    }

    /// 按序数值比较两棵九头蛇。
    pub fn compare(&self, other: &Self) -> Ordering {
        self.to_cnf().compare(&other.to_cnf())
    }

    /// 规范的括号文本。
    pub fn display(&self) -> String {
        let mut text = String::new();
        display_node(&self.root, &mut text);
        text
    }

    /// 砍掉最右侧的头，并将父子树复制 `copies` 次。
    ///
    /// 该规则遵循 Kirby–Paris 战斗：最右侧的叶被移除；
    /// 当其父节点不是根时，移除后的父子树被
    /// 复制 `copies` 次并紧接父节点之后插入。字面树
    /// 被保留，因此下一次砍伐作用于相同形状。每一
    /// 步的序数值都严格下降。
    pub fn chop(&self, copies: u64) -> Result<ChopOutcome> {
        if self.root.children.is_empty() {
            return Ok(ChopOutcome::Finished);
        }
        if copies > MAX_COPIES {
            return Err(GogError::new(ErrorCode::HydraTooLarge, format!("a chop step may copy at most {MAX_COPIES} subtrees")));
        }
        let mut root = self.root.clone();
        let mut path = Vec::new();
        let mut cursor = &self.root;
        while let Some(last) = cursor.children.last() {
            path.push(cursor.children.len() - 1);
            cursor = last;
        }
        let parent_path = &path[..path.len() - 1];
        let leaf_index = path[path.len() - 1];
        let parent = navigate_mut(&mut root, parent_path);
        parent.children.remove(leaf_index);
        if parent_path.is_empty() {
            return Ok(ChopOutcome::Chopped(Hydra { root }));
        }
        let grand_path = &parent_path[..parent_path.len() - 1];
        let parent_index = parent_path[parent_path.len() - 1];
        let subtree = {
            let grand = navigate_mut(&mut root, grand_path);
            grand.children[parent_index].clone()
        };
        let added = (count_nodes(&subtree) as u128)
            .checked_mul(u128::from(copies))
            .ok_or_else(|| GogError::new(ErrorCode::HydraTooLarge, "the chop node count overflowed"))?;
        let total = count_nodes(&root) as u128 + added;
        if total > MAX_NODES as u128 {
            return Err(GogError::new(
                ErrorCode::HydraTooLarge,
                format!("the chop result would exceed the {MAX_NODES}-node representation limit"),
            ));
        }
        let grand = navigate_mut(&mut root, grand_path);
        for offset in 0..copies as usize {
            grand.children.insert(parent_index + 1 + offset, subtree.clone());
        }
        Ok(ChopOutcome::Chopped(Hydra { root }))
    }
}

fn navigate_mut<'a>(node: &'a mut Node, path: &[usize]) -> &'a mut Node {
    let mut current = node;
    for index in path {
        current = &mut current.children[*index];
    }
    current
}

fn count_nodes(node: &Node) -> usize {
    1 + node.children.iter().map(count_nodes).sum::<usize>()
}

fn node_to_cnf(node: &Node) -> Cnf {
    let mut terms: Vec<cnf::Term> = Vec::new();
    for child in &node.children {
        push_principal(&mut terms, node_to_cnf(child));
    }
    Cnf { terms }
}

/// 使用序数加法将一个主项 `ω^β` 加到一个下降的 Cantor 和中。
///
/// 森林按书写顺序求和，因此低于 `β` 的前缀
/// 分量会被吸收（`1 + ω = ω`）。维护的向量保持严格
/// 下降；相等的指数会合并为一个系数。
fn push_principal(terms: &mut Vec<cnf::Term>, beta: Cnf) {
    while let Some(last) = terms.last() {
        match last.exp.compare(&beta) {
            Ordering::Less => {
                terms.pop();
            }
            Ordering::Equal => {
                terms.last_mut().expect("the last term exists").coeff += 1;
                return;
            }
            Ordering::Greater => break,
        }
    }
    terms.push(cnf::Term { exp: Box::new(beta), coeff: 1 });
}

fn node_from_cnf(value: &Cnf, depth: usize) -> Result<(Node, usize)> {
    if depth > MAX_DEPTH {
        return Err(GogError::new(
            ErrorCode::HydraTooLarge,
            format!("the exponent nesting exceeds the {MAX_DEPTH}-level hydra representation limit"),
        ));
    }
    let mut children = Vec::new();
    let mut size = 1usize;
    for term in &value.terms {
        let (child, child_size) = node_from_cnf(&term.exp, depth + 1)?;
        let copies = usize::try_from(term.coeff).map_err(|_| {
            GogError::new(ErrorCode::HydraTooLarge, "the Cantor coefficient does not fit the platform index size")
        })?;
        let added = child_size
            .checked_mul(copies)
            .ok_or_else(|| GogError::new(ErrorCode::HydraTooLarge, "the hydra node count overflowed"))?;
        size = size
            .checked_add(added)
            .ok_or_else(|| GogError::new(ErrorCode::HydraTooLarge, "the hydra node count overflowed"))?;
        if size > MAX_NODES {
            return Err(GogError::new(
                ErrorCode::HydraTooLarge,
                format!("the hydra would exceed the {MAX_NODES}-node representation limit"),
            ));
        }
        for _ in 0..copies {
            children.push(child.clone());
        }
    }
    Ok((Node { children }, size))
}

fn display_node(node: &Node, out: &mut String) {
    out.push('(');
    for child in &node.children {
        display_node(child, out);
    }
    out.push(')');
}

/// 解析九头蛇并保留写出的树。
///
/// 这是砍伐推导所使用的表示，它必须在各步之间保持
/// 字面树。
pub fn parse_raw(text: &str) -> std::result::Result<Hydra, HydraParseError> {
    if text.trim().is_empty() {
        return Err(HydraParseError::Empty);
    }
    let chars: Vec<char> = text.chars().collect();
    let mut position = 0usize;
    skip_space(&chars, &mut position);
    if chars.get(position) != Some(&'(') {
        return Err(hydra_invalid(&chars, position, "`(`", None));
    }
    position += 1;
    let mut stack: Vec<Node> = vec![Node { children: Vec::new() }];
    let mut count = 1usize;
    let root = loop {
        skip_space(&chars, &mut position);
        match chars.get(position).copied() {
            Some('(') => {
                position += 1;
                count += 1;
                if count > MAX_NODES {
                    return Err(HydraParseError::TooLarge { dimension: "nodes".to_string(), limit: MAX_NODES, found: count });
                }
                if stack.len() >= MAX_DEPTH {
                    return Err(HydraParseError::TooLarge {
                        dimension: "nesting".to_string(),
                        limit: MAX_DEPTH,
                        found: stack.len() + 1,
                    });
                }
                stack.push(Node { children: Vec::new() });
            }
            Some(')') => {
                position += 1;
                let node = stack.pop().expect("the parser always keeps the root frame");
                match stack.last_mut() {
                    Some(parent) => parent.children.push(node),
                    None => break node,
                }
            }
            Some(other) => return Err(hydra_invalid(&chars, position, "`(` or `)`", Some(other))),
            None => return Err(hydra_invalid(&chars, chars.len(), "`)`", None)),
        }
    };
    skip_space(&chars, &mut position);
    if position < chars.len() {
        return Err(hydra_invalid(&chars, position, "end of input", chars.get(position).copied()));
    }
    Ok(Hydra { root })
}

fn hydra_invalid(chars: &[char], position: usize, expected: impl Into<String>, found: Option<char>) -> HydraParseError {
    HydraParseError::InvalidTerm {
        position: if position >= chars.len() { chars.len() } else { position + 1 },
        expected: expected.into(),
        found: found.map(String::from),
    }
}

/// 解析九头蛇并返回其规范树。
pub fn parse(text: &str) -> Result<Hydra> {
    let raw = parse_raw(text)?;
    Hydra::from_cnf(&raw.to_cnf())
}

fn skip_space(chars: &[char], position: &mut usize) {
    while chars.get(*position).is_some_and(|next| next.is_whitespace()) {
        *position += 1;
    }
}

/// 在观察索引 `index` 处展开序数值并转换回来。
pub fn expand(value: &Hydra, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<FsOutcome> {
    let ordinal = value.to_cnf();
    let mut inner = Vec::new();
    match cnf::expand(&ordinal, index, budget, &mut inner)? {
        cnf::FsOutcome::Expanded(next) => {
            let result = Hydra::from_cnf(&next)?;
            trace.push(ReasoningStep::new(
                "hydra/fundamental-sequence@1",
                StepKind::Expand,
                serde_json::json!({
                    "from": value.display(),
                    "index": index.to_string(),
                    "to": result.display(),
                }),
            ));
            Ok(FsOutcome::Expanded(result))
        }
        cnf::FsOutcome::NotApplicable(reason) => Ok(FsOutcome::NotApplicable(reason)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_and_displays_canonical_trees() {
        for (input, expected) in [
            ("()", "()"),
            ("(())", "(())"),
            ("(()())", "(()())"),
            ("((()))", "((()))"),
            ("((()()))", "((()()))"),
            ("((())(()))", "((())(()))"),
            (" ( () ( () ) ) ", "((()))"),
        ] {
            assert_eq!(parse(input).unwrap().display(), expected, "failed for {input}");
        }
    }

    #[test]
    fn canonicalizes_trees_with_the_same_ordinal() {
        // 1 + ω = ω，因此嵌套孩子之前的叶被吸收。
        assert_eq!(parse("(()(()))").unwrap().display(), "((()))");
        // 相反的顺序是后继 ω + 1，保持为不同项。
        assert_eq!(parse("((())())").unwrap().to_cnf().display(), "ω + 1");
    }

    #[test]
    fn rejects_malformed_text() {
        for text in ["", "(", ")", "())", "(()", "(()x)", "(("] {
            assert!(parse(text).is_err(), "{text} must be rejected");
        }
    }

    #[test]
    fn parse_failures_own_their_codes_and_parameters() {
        use googology_types::diagnostic::Diagnostic;

        let empty = parse_raw("  ").unwrap_err();
        assert_eq!(Diagnostic::code(&empty), "input/empty");

        let unterminated = parse_raw("((").unwrap_err();
        assert_eq!(Diagnostic::code(&unterminated), "hydra/invalid-term");
        assert_eq!(Diagnostic::params(&unterminated)["expected"], "`)`");
        assert_eq!(Diagnostic::params(&unterminated)["position"], 2);
        assert_eq!(Diagnostic::params(&unterminated)["found"], serde_json::Value::Null);

        let stray = parse_raw("(x)").unwrap_err();
        assert_eq!(Diagnostic::params(&stray)["expected"], "`(` or `)`");
        assert_eq!(Diagnostic::params(&stray)["position"], 2);
        assert_eq!(Diagnostic::params(&stray)["found"], "x");

        assert_eq!(GogError::from(empty).code, ErrorCode::InputEmpty);
        assert_eq!(GogError::from(unterminated).code, ErrorCode::HydraInvalidTerm);
    }

    #[test]
    fn assigns_the_expected_ordinals() {
        for (text, expected) in [
            ("()", "0"),
            ("(())", "1"),
            ("(()())", "2"),
            ("(()()())", "3"),
            ("((()))", "ω"),
            ("((())(()))", "ω·2"),
            ("((()()))", "ω^2"),
            ("(((())))", "ω^ω"),
            ("(((()))(()))", "ω^ω + ω"),
        ] {
            assert_eq!(parse(text).unwrap().to_cnf().display(), expected, "ordinal failed for {text}");
        }
    }

    #[test]
    fn round_trips_every_sampled_ordinal() {
        for text in ["0", "1", "2", "ω", "ω·2 + 1", "ω^2", "ω^ω", "ω^ω + ω^2·3 + 4", "ω^(ω^2 + 1)"] {
            let ordinal = cnf::parse(text).unwrap();
            let hydra = Hydra::from_cnf(&ordinal).unwrap();
            assert_eq!(hydra.to_cnf(), ordinal, "round trip failed for {text}");
            assert_eq!(parse(&hydra.display()).unwrap(), hydra, "text round trip failed for {text}");
        }
    }

    #[test]
    fn compares_by_ordinal_value() {
        let omega = parse("((()))").unwrap();
        let omega_squared = parse("((()()))").unwrap();
        assert_eq!(omega.compare(&omega_squared), Ordering::Less);
        assert_eq!(parse("(())").unwrap().compare(&parse("(()())").unwrap()), Ordering::Less);
        assert_eq!(parse("(()(()))").unwrap().compare(&omega), Ordering::Equal);
    }

    #[test]
    fn expands_like_the_ordinal_fundamental_sequence() {
        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&parse("((()))").unwrap(), 2, &mut budget, &mut trace).unwrap()
        else {
            panic!("ω must expand");
        };
        assert_eq!(result.display(), "(()()())");

        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&parse("((()()))").unwrap(), 2, &mut budget, &mut trace).unwrap()
        else {
            panic!("ω^2 must expand");
        };
        assert_eq!(result.display(), "((())(())(()))");

        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let outcome = expand(&parse("(())").unwrap(), 0, &mut budget, &mut trace).unwrap();
        assert!(matches!(outcome, FsOutcome::NotApplicable(_)));
        assert!(trace.is_empty());
    }

    #[test]
    fn raw_parsing_preserves_the_written_tree() {
        assert_eq!(parse_raw("(()(()))").unwrap().display(), "(()(()))");
        assert_eq!(parse("(()(()))").unwrap().display(), "((()))");
    }

    #[test]
    fn chops_the_rightmost_head_and_copies_the_parent_subtree() {
        let hydra = parse("((()))").unwrap();
        let ChopOutcome::Chopped(next) = hydra.chop(2).unwrap()
        else {
            panic!("a non-root hydra must chop");
        };
        assert_eq!(next.display(), "(()()())");
        assert_eq!(next.to_cnf().display(), "3");
        assert_eq!(next.compare(&hydra), Ordering::Less);

        let ChopOutcome::Chopped(next) = parse("(()())").unwrap().chop(5).unwrap()
        else {
            panic!("a non-root hydra must chop");
        };
        assert_eq!(next.display(), "(())");
        let ChopOutcome::Chopped(next) = next.chop(5).unwrap()
        else {
            panic!("a non-root hydra must chop");
        };
        assert_eq!(next.display(), "()");
        assert!(matches!(next.chop(1).unwrap(), ChopOutcome::Finished));
    }

    #[test]
    fn chop_ranks_strictly_decrease() {
        let mut current = parse("(((()))(()))").unwrap();
        let mut previous = current.to_cnf();
        for step in 1..=6 {
            let ChopOutcome::Chopped(next) = current.chop(step).unwrap()
            else {
                panic!("the battle ended before step {step}");
            };
            assert_eq!(next.to_cnf().compare(&previous), Ordering::Less, "rank did not decrease at step {step}");
            previous = next.to_cnf();
            current = next;
        }
    }
}
