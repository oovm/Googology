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

use std::cmp::Ordering;

use crate::budget::Budget;
use crate::error::{ErrorCode, GogError, Result};
use crate::reasoning::{Reason, ReasoningStep};
use crate::systems::cnf::{self, Cnf};

/// Hard representation limit for a materialized tree.
pub const MAX_NODES: usize = 100_000;

/// Hard nesting limit, chosen so that the recursive ordinal map stays inside a
/// normal stack.
pub const MAX_DEPTH: usize = 4096;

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

/// Parses a hydra and returns its canonical tree.
pub fn parse(text: &str) -> Result<Hydra> {
    if text.trim().is_empty() {
        return Err(GogError::new(ErrorCode::InputEmpty, "a hydra expression is required"));
    }
    let chars: Vec<char> = text.chars().collect();
    let mut position = 0usize;
    skip_space(&chars, &mut position);
    if chars.get(position) != Some(&'(') {
        return Err(GogError::new(ErrorCode::HydraInvalidTerm, "a hydra must start with `(`"));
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
                    return Err(GogError::new(
                        ErrorCode::HydraTooLarge,
                        format!("the hydra exceeds the {MAX_NODES}-node representation limit"),
                    ));
                }
                if stack.len() >= MAX_DEPTH {
                    return Err(GogError::new(
                        ErrorCode::HydraTooLarge,
                        format!("the hydra exceeds the {MAX_DEPTH}-level nesting limit"),
                    ));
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
            Some(other) => {
                return Err(GogError::new(
                    ErrorCode::HydraInvalidTerm,
                    format!("unexpected character `{other}` at position {}", position + 1),
                ));
            }
            None => {
                return Err(GogError::new(ErrorCode::HydraInvalidTerm, "missing a closing `)`"));
            }
        }
    };
    skip_space(&chars, &mut position);
    if position < chars.len() {
        return Err(GogError::new(ErrorCode::HydraInvalidTerm, format!("unexpected input at character {}", position + 1)));
    }
    Hydra::from_cnf(&node_to_cnf(&root))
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
            trace.push(ReasoningStep {
                rule: "hydra/fundamental-sequence@1".to_string(),
                statement: format!("expanded the ordinal value at index {index}"),
                detail: Some(format!("{}[{}] = {}", value.display(), index, result.display())),
            });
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
}
