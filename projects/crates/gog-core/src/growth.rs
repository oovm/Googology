//! Fast-growing and Hardy hierarchies over Cantor normal form below epsilon-zero.
//!
//! The hierarchies are a derivation layer, not a notation: they consume the
//! standard CNF terms and the fundamental sequences that this build already
//! implements. Both use the same limit rule
//!
//! * `A_λ(n) = A_{λ[n]}(n)`
//!
//! where `λ[n]` is [`cnf::expand`] at observation index `n`. They differ on
//! zero and successor:
//!
//! * fast-growing: `F_0(n) = n + 1`, `F_{α+1}(n) = F_α^{n+1}(n)`;
//! * Hardy: `H_0(n) = n`, `H_{α+1}(n) = H_α(n + 1)`;
//! * slow-growing: `G_0(n) = 0`, `G_{α+1}(n) = G_α(n) + 1`.
//!
//! Values are `u64`; overflow, excessive recursion depth and budget exhaustion
//! are reported instead of being truncated.

use crate::budget::Budget;
use crate::error::{ErrorCode, GogError, Result};
use crate::reasoning::ReasoningStep;
use crate::systems::cnf::{self, Cnf, FsOutcome};

/// Maximum recursion depth of one evaluation.
///
/// The bound protects the native stack. Reaching it reports
/// `growth/too-deep`; it is not a claim about the hierarchy.
pub const MAX_DEPTH: u64 = 512;

/// Hierarchy evaluated by the growth layer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hierarchy {
    /// Fast-growing hierarchy `F_α`.
    Fast,
    /// Hardy hierarchy `H_α`.
    Hardy,
    /// Slow-growing hierarchy `G_α`.
    Slow,
}

impl Hierarchy {
    /// Stable identifier used in reports and requests.
    pub fn as_str(self) -> &'static str {
        match self {
            Hierarchy::Fast => "fgh",
            Hierarchy::Hardy => "hardy",
            Hierarchy::Slow => "sgh",
        }
    }

    /// Parses the stable identifier.
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "fgh" => Some(Hierarchy::Fast),
            "hardy" => Some(Hierarchy::Hardy),
            "sgh" => Some(Hierarchy::Slow),
            _ => None,
        }
    }

    /// Rule that defines this hierarchy.
    pub fn rule_id(self) -> &'static str {
        match self {
            Hierarchy::Fast => "fgh/definition@1",
            Hierarchy::Hardy => "hardy/definition@1",
            Hierarchy::Slow => "sgh/definition@1",
        }
    }

    /// Function symbol used in reasoning details.
    fn symbol(self) -> &'static str {
        match self {
            Hierarchy::Fast => "F",
            Hierarchy::Hardy => "H",
            Hierarchy::Slow => "G",
        }
    }
}

/// Evaluates `hierarchy` at `term` and `index`.
pub fn evaluate(
    hierarchy: Hierarchy,
    term: &Cnf,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<u64> {
    evaluate_at(hierarchy, term, index, 0, budget, trace)
}

fn evaluate_at(
    hierarchy: Hierarchy,
    term: &Cnf,
    index: u64,
    depth: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> Result<u64> {
    budget.spend(1)?;
    if depth > MAX_DEPTH {
        return Err(GogError::new(
            ErrorCode::GrowthTooDeep,
            format!("the evaluation exceeded the recursion depth limit of {MAX_DEPTH}"),
        ));
    }
    if term.is_zero() {
        let value = match hierarchy {
            Hierarchy::Fast => index.checked_add(1).ok_or_else(|| {
                GogError::new(ErrorCode::GrowthValueOverflow, format!("F_0({index}) does not fit the u64 value range"))
            })?,
            Hierarchy::Hardy => index,
            Hierarchy::Slow => 0,
        };
        trace.push(ReasoningStep {
            rule: hierarchy.rule_id().to_string(),
            statement: "applied the zero rule".to_string(),
            detail: Some(format!("{}({index}) = {value}", hierarchy.symbol())),
        });
        return Ok(value);
    }
    if let Some(predecessor) = term.predecessor() {
        match hierarchy {
            Hierarchy::Fast => {
                let repetitions = index.checked_add(1).ok_or_else(|| {
                    GogError::new(
                        ErrorCode::GrowthValueOverflow,
                        format!("the successor iteration count {index} + 1 does not fit the u64 range"),
                    )
                })?;
                trace.push(ReasoningStep {
                    rule: hierarchy.rule_id().to_string(),
                    statement: "applied the successor rule".to_string(),
                    detail: Some(format!("F_{}({index}) = F_{}^{repetitions}({index})", term.display(), predecessor.display())),
                });
                let mut value = index;
                for _ in 0..repetitions {
                    value = evaluate_at(hierarchy, &predecessor, value, depth + 1, budget, trace)?;
                }
                return Ok(value);
            }
            Hierarchy::Hardy => {
                let next = index.checked_add(1).ok_or_else(|| {
                    GogError::new(
                        ErrorCode::GrowthValueOverflow,
                        format!("the successor argument {index} + 1 does not fit the u64 value range"),
                    )
                })?;
                trace.push(ReasoningStep {
                    rule: hierarchy.rule_id().to_string(),
                    statement: "applied the successor rule".to_string(),
                    detail: Some(format!("H_{}({index}) = H_{}({next})", term.display(), predecessor.display())),
                });
                return evaluate_at(hierarchy, &predecessor, next, depth + 1, budget, trace);
            }
            Hierarchy::Slow => {
                trace.push(ReasoningStep {
                    rule: hierarchy.rule_id().to_string(),
                    statement: "applied the successor rule".to_string(),
                    detail: Some(format!("G_{}({index}) = G_{}({index}) + 1", term.display(), predecessor.display())),
                });
                let inner = evaluate_at(hierarchy, &predecessor, index, depth + 1, budget, trace)?;
                return inner.checked_add(1).ok_or_else(|| {
                    GogError::new(
                        ErrorCode::GrowthValueOverflow,
                        format!("G_{}({index}) = {inner} + 1 does not fit the u64 value range", term.display()),
                    )
                });
            }
        }
    }

    let outcome = cnf::expand(term, index, budget, trace)?;
    let FsOutcome::Expanded(next) = outcome else {
        return Err(GogError::new(
            ErrorCode::Internal,
            format!("the limit term {} has no fundamental-sequence observation at index {index}", term.display()),
        ));
    };
    trace.push(ReasoningStep {
        rule: hierarchy.rule_id().to_string(),
        statement: "applied the limit rule".to_string(),
        detail: Some(format!(
            "{}_{}({index}) = {}_{}({index})",
            hierarchy.symbol(),
            term.display(),
            hierarchy.symbol(),
            next.display()
        )),
    });
    evaluate_at(hierarchy, &next, index, depth + 1, budget, trace)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn value(hierarchy: Hierarchy, text: &str, index: u64) -> u64 {
        let term = cnf::parse(text).unwrap();
        evaluate(hierarchy, &term, index, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap()
    }

    #[test]
    fn fast_zero_rule_adds_one() {
        assert_eq!(value(Hierarchy::Fast, "0", 0), 1);
        assert_eq!(value(Hierarchy::Fast, "0", 7), 8);
    }

    #[test]
    fn fast_first_finite_levels_match_the_hand_computation() {
        // F_1(n) = F_0^{n+1}(n) = 2n + 1.
        assert_eq!(value(Hierarchy::Fast, "1", 0), 1);
        assert_eq!(value(Hierarchy::Fast, "1", 1), 3);
        assert_eq!(value(Hierarchy::Fast, "1", 2), 5);
        // F_2(2) = F_1(F_1(F_1(2))) = F_1(F_1(5)) = F_1(11) = 23.
        assert_eq!(value(Hierarchy::Fast, "2", 2), 23);
        // F_3(1) = F_2(F_2(1)) = F_2(7) = F_1^8(7) = 2047.
        assert_eq!(value(Hierarchy::Fast, "3", 1), 2047);
    }

    #[test]
    fn fast_limit_rule_uses_the_cnf_observation_index() {
        // omega[0] = 1 and omega[1] = 2 under the documented convention.
        assert_eq!(value(Hierarchy::Fast, "ω", 0), value(Hierarchy::Fast, "1", 0));
        assert_eq!(value(Hierarchy::Fast, "ω", 1), value(Hierarchy::Fast, "2", 1));
        // F_omega(0) = F_1(0) = 1 and F_omega(1) = F_2(1) = 7.
        assert_eq!(value(Hierarchy::Fast, "ω", 0), 1);
        assert_eq!(value(Hierarchy::Fast, "ω", 1), 7);
    }

    #[test]
    fn hardy_successor_adds_one_without_iteration() {
        // H_0(n) = n and H_m(n) = n + m for finite m.
        assert_eq!(value(Hierarchy::Hardy, "0", 5), 5);
        assert_eq!(value(Hierarchy::Hardy, "1", 5), 6);
        assert_eq!(value(Hierarchy::Hardy, "2", 5), 7);
        assert_eq!(value(Hierarchy::Hardy, "3", 1), 4);
    }

    #[test]
    fn hardy_limit_rule_uses_the_cnf_observation_index() {
        // H_omega(n) = H_{n+1}(n) = 2n + 1 under the documented convention.
        assert_eq!(value(Hierarchy::Hardy, "ω", 0), 1);
        assert_eq!(value(Hierarchy::Hardy, "ω", 1), 3);
        assert_eq!(value(Hierarchy::Hardy, "ω", 2), 5);
        // H_{omega+1}(0) = H_omega(1) = 3.
        assert_eq!(value(Hierarchy::Hardy, "ω+1", 0), 3);
    }

    #[test]
    fn slow_successor_adds_one_to_the_predecessor_value() {
        assert_eq!(value(Hierarchy::Slow, "0", 5), 0);
        assert_eq!(value(Hierarchy::Slow, "1", 5), 1);
        assert_eq!(value(Hierarchy::Slow, "2", 5), 2);
        assert_eq!(value(Hierarchy::Slow, "3", 1), 3);
    }

    #[test]
    fn slow_limit_rule_uses_the_cnf_observation_index() {
        // G_omega(n) = G_{n+1}(n) = n + 1 under the documented convention.
        assert_eq!(value(Hierarchy::Slow, "ω", 0), 1);
        assert_eq!(value(Hierarchy::Slow, "ω", 1), 2);
        assert_eq!(value(Hierarchy::Slow, "ω", 2), 3);
        assert_eq!(value(Hierarchy::Slow, "ω+1", 0), 2);
    }

    #[test]
    fn value_overflow_is_reported() {
        let zero = cnf::parse("0").unwrap();
        let error = evaluate(Hierarchy::Fast, &zero, u64::MAX, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap_err();
        assert_eq!(error.code, ErrorCode::GrowthValueOverflow);

        let one = cnf::parse("1").unwrap();
        let error = evaluate(Hierarchy::Fast, &one, u64::MAX, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap_err();
        assert_eq!(error.code, ErrorCode::GrowthValueOverflow);

        let error = evaluate(Hierarchy::Hardy, &one, u64::MAX, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap_err();
        assert_eq!(error.code, ErrorCode::GrowthValueOverflow);
    }

    #[test]
    fn budget_exhaustion_is_reported() {
        let term = cnf::parse("ω").unwrap();
        let error = evaluate(Hierarchy::Fast, &term, 5, &mut Budget::new(2), &mut Vec::new()).unwrap_err();
        assert_eq!(error.code, ErrorCode::BudgetExhausted);
    }
}
