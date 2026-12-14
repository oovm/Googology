//! Kirby–Paris hydra notation.
//!
//! The source definition is
//! <https://wiki.googology.top/index.php/Kirby-Paris_Hydra>. A hydra is a
//! finite ordered rooted tree written with parentheses: the text `()` is the
//! bare root, and `(F)` is a root whose child forest is `F`, where a forest is
//! a concatenation of trees.
//!
//! The ordinal assignment is the source's `o`: a node whose child forest is
//! `F` denotes `Σ_{c ∈ F} ω^{o(c)}`. Every hydra denotes an ordinal below
//! ε₀. Distinct trees can share an ordinal, because `ω^0 + ω^1 = ω^1`; this
//! build therefore canonicalizes a hydra through its Cantor normal form, so
//! the displayed tree is the unique tree produced by the inverse map.
//!
//! Comparison and ranking use the exact Cantor normal form value (both bridges
//! are total on the ordinals below ε₀). Fundamental sequences are those of the
//! ordinal, converted back to the canonical tree; the chop game is not an
//! ω-indexed fundamental sequence and is not exposed as one.

/// Version of this notation ruleset.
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

/// Hard representation limit for a materialized tree.
pub const MAX_NODES: usize = 100_000;

/// Hard nesting limit, chosen so that the recursive ordinal map stays inside a
/// normal stack.
pub const MAX_DEPTH: usize = 4096;

/// Largest number of copies one chop step may attach.
pub const MAX_COPIES: u64 = 100_000;

/// One node of a Kirby–Paris hydra.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Node {
    /// Child forest, in written order.
    pub children: Vec<Node>,
}

/// A Kirby–Paris hydra: the root node and its child forest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hydra {
    /// Root node. Its children are the top-level forest of the surface text.
    pub root: Node,
}

/// Result of one fundamental-sequence observation.
#[derive(Debug, Clone)]
pub enum FsOutcome {
    /// The rule produced a strictly smaller hydra.
    Expanded(Hydra),
    /// The rule does not apply at this hydra.
    NotApplicable(Reason),
}

/// Result of one chop step.
#[derive(Debug, Clone)]
pub enum ChopOutcome {
    /// The rule produced the next literal tree.
    Chopped(Hydra),
    /// The hydra is already the bare root.
    Finished,
}

/// Failure while parsing a hydra expression.
///
/// Every variant owns its stable wire code and structured parameters; the
/// transitional [`GogError`] wrapper is produced at the boundary only.
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "hydra")]
pub enum HydraParseError {
    /// The input is empty.
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    /// A token does not fit the grammar.
    InvalidTerm {
        /// One-based character position, or the input length at end of input.
        position: usize,
        /// What the parser expected at that position.
        expected: String,
        /// The character actually found, when one was read.
        found: Option<String>,
    },
    /// The tree exceeds a representation limit.
    TooLarge {
        /// `nodes` or `nesting`.
        dimension: String,
        /// Highest accepted count.
        limit: usize,
        /// Count written in the term.
        found: usize,
    },
}

impl HydraParseError {
    /// Legacy code carried by the transitional [`GogError`] boundary.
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
    /// The bare root, whose ordinal is zero.
    pub fn zero() -> Self {
        Self { root: Node { children: Vec::new() } }
    }

    /// The ordinal value of this hydra.
    ///
    /// The result is bounded by the node limit enforced at construction, so the
    /// coefficient additions never overflow.
    pub fn to_cnf(&self) -> Cnf {
        node_to_cnf(&self.root)
    }

    /// The canonical hydra for an ordinal below ε₀.
    pub fn from_cnf(value: &Cnf) -> Result<Self> {
        let (root, _) = node_from_cnf(value, 0)?;
        Ok(Self { root })
    }

    /// Compares two hydras by ordinal value.
    pub fn compare(&self, other: &Self) -> Ordering {
        self.to_cnf().compare(&other.to_cnf())
    }

    /// Canonical parenthesized text.
    pub fn display(&self) -> String {
        let mut text = String::new();
        display_node(&self.root, &mut text);
        text
    }

    /// Chops the rightmost head and copies the parent subtree `copies` times.
    ///
    /// The rule follows the Kirby–Paris battle: the rightmost leaf is removed;
    /// when its parent is not the root, the parent subtree after removal is
    /// copied `copies` times and inserted immediately after the parent. The
    /// literal tree is preserved, so the next chop acts on the same shape. The
    /// ordinal value strictly decreases at every step.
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

/// Adds one principal `ω^β` to a descending Cantor sum using ordinal addition.
///
/// The forest is summed in written order, so components of the prefix below
/// `β` are absorbed (`1 + ω = ω`). The maintained vector stays strictly
/// descending; equal exponents merge into one coefficient.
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

/// Parses a hydra and preserves the written tree.
///
/// This is the representation used by the chop derivation, which must keep the
/// literal tree across steps.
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

/// Parses a hydra and returns its canonical tree.
pub fn parse(text: &str) -> Result<Hydra> {
    let raw = parse_raw(text)?;
    Hydra::from_cnf(&raw.to_cnf())
}

fn skip_space(chars: &[char], position: &mut usize) {
    while chars.get(*position).is_some_and(|next| next.is_whitespace()) {
        *position += 1;
    }
}

/// Expands the ordinal value at observation index `index` and converts back.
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
        // 1 + ω = ω, so the leaf before the nested child is absorbed.
        assert_eq!(parse("(()(()))").unwrap().display(), "((()))");
        // The reversed order is the successor ω + 1 and stays distinct.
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
        let FsOutcome::Expanded(result) = expand(&parse("((()))").unwrap(), 2, &mut budget, &mut trace).unwrap() else {
            panic!("ω must expand");
        };
        assert_eq!(result.display(), "(()()())");

        let mut budget = Budget::new(100);
        let mut trace = Vec::new();
        let FsOutcome::Expanded(result) = expand(&parse("((()()))").unwrap(), 2, &mut budget, &mut trace).unwrap() else {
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
        let ChopOutcome::Chopped(next) = hydra.chop(2).unwrap() else {
            panic!("a non-root hydra must chop");
        };
        assert_eq!(next.display(), "(()()())");
        assert_eq!(next.to_cnf().display(), "3");
        assert_eq!(next.compare(&hydra), Ordering::Less);

        let ChopOutcome::Chopped(next) = parse("(()())").unwrap().chop(5).unwrap() else {
            panic!("a non-root hydra must chop");
        };
        assert_eq!(next.display(), "(())");
        let ChopOutcome::Chopped(next) = next.chop(5).unwrap() else {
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
            let ChopOutcome::Chopped(next) = current.chop(step).unwrap() else {
                panic!("the battle ended before step {step}");
            };
            assert_eq!(next.to_cnf().compare(&previous), Ordering::Less, "rank did not decrease at step {step}");
            previous = next.to_cnf();
            current = next;
        }
    }
}
