//! Fast-growing hierarchy over Cantor normal form below epsilon-zero.
//!
//! The hierarchy is a derivation layer, not a notation: it consumes the
//! standard CNF terms and the fundamental sequences that this build already
//! implements. The rules are
//!
//! * `F_0(n) = n + 1`,
//! * `F_{α+1}(n) = F_α^{n+1}(n)` for a successor ordinal,
//! * `F_λ(n) = F_{λ[n]}(n)` for a limit ordinal,
//!
//! where `λ[n]` is [`cnf::expand`] at observation index `n`, i.e. the same
//! index convention documented for `fs`. Values are `u64`; overflow, excessive
//! recursion depth and budget exhaustion are reported instead of being
//! truncated.

use crate::budget::Budget;
use crate::error::{ErrorCode, GogError, Result};
use crate::reasoning::ReasoningStep;
use crate::systems::cnf::{self, Cnf, FsOutcome};

/// Maximum recursion depth of one evaluation.
///
/// The bound protects the native stack. Reaching it reports
/// `growth/too-deep`; it is not a claim about the hierarchy.
pub const MAX_DEPTH: u64 = 512;

/// Evaluates the fast-growing hierarchy at `term` and `index`.
pub fn evaluate(term: &Cnf, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<u64> {
    evaluate_at(term, index, 0, budget, trace)
}

fn evaluate_at(term: &Cnf, index: u64, depth: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<u64> {
    budget.spend(1)?;
    if depth > MAX_DEPTH {
        return Err(GogError::new(
            ErrorCode::GrowthTooDeep,
            format!("the evaluation exceeded the recursion depth limit of {MAX_DEPTH}"),
        ));
    }
    if term.is_zero() {
        let value = index.checked_add(1).ok_or_else(|| {
            GogError::new(ErrorCode::GrowthValueOverflow, format!("F_0({index}) does not fit the u64 value range"))
        })?;
        trace.push(ReasoningStep {
            rule: "fgh/definition@1".to_string(),
            statement: "applied the zero rule".to_string(),
            detail: Some(format!("F_0({index}) = {value}")),
        });
        return Ok(value);
    }
    if let Some(predecessor) = term.predecessor() {
        let repetitions = index.checked_add(1).ok_or_else(|| {
            GogError::new(
                ErrorCode::GrowthValueOverflow,
                format!("the successor iteration count {index} + 1 does not fit the u64 range"),
            )
        })?;
        trace.push(ReasoningStep {
            rule: "fgh/definition@1".to_string(),
            statement: "applied the successor rule".to_string(),
            detail: Some(format!("F_{}({index}) = F_{}^{repetitions}({index})", term.display(), predecessor.display())),
        });
        let mut value = index;
        for _ in 0..repetitions {
            value = evaluate_at(&predecessor, value, depth + 1, budget, trace)?;
        }
        return Ok(value);
    }

    let outcome = cnf::expand(term, index, budget, trace)?;
    let FsOutcome::Expanded(next) = outcome else {
        return Err(GogError::new(
            ErrorCode::Internal,
            format!("the limit term {} has no fundamental-sequence observation at index {index}", term.display()),
        ));
    };
    trace.push(ReasoningStep {
        rule: "fgh/definition@1".to_string(),
        statement: "applied the limit rule".to_string(),
        detail: Some(format!("F_{}({index}) = F_{}({index})", term.display(), next.display())),
    });
    evaluate_at(&next, index, depth + 1, budget, trace)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn value(text: &str, index: u64) -> u64 {
        let term = cnf::parse(text).unwrap();
        evaluate(&term, index, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap()
    }

    #[test]
    fn zero_rule_adds_one() {
        assert_eq!(value("0", 0), 1);
        assert_eq!(value("0", 7), 8);
    }

    #[test]
    fn first_finite_levels_match_the_hand_computation() {
        // F_1(n) = F_0^{n+1}(n) = 2n + 1.
        assert_eq!(value("1", 0), 1);
        assert_eq!(value("1", 1), 3);
        assert_eq!(value("1", 2), 5);
        // F_2(2) = F_1(F_1(F_1(2))) = F_1(F_1(5)) = F_1(11) = 23.
        assert_eq!(value("2", 2), 23);
        // F_3(1) = F_2(F_2(1)) = F_2(7) = F_1^8(7) = 2047.
        assert_eq!(value("3", 1), 2047);
    }

    #[test]
    fn limit_rule_uses_the_cnf_observation_index() {
        // omega[0] = 1 and omega[1] = 2 under the documented convention.
        assert_eq!(value("ω", 0), value("1", 0));
        assert_eq!(value("ω", 1), value("2", 1));
        // F_omega(0) = F_1(0) = 1 and F_omega(1) = F_2(1) = 7.
        assert_eq!(value("ω", 0), 1);
        assert_eq!(value("ω", 1), 7);
    }

    #[test]
    fn value_overflow_is_reported() {
        let zero = cnf::parse("0").unwrap();
        let error = evaluate(&zero, u64::MAX, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap_err();
        assert_eq!(error.code, ErrorCode::GrowthValueOverflow);

        let one = cnf::parse("1").unwrap();
        let error = evaluate(&one, u64::MAX, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap_err();
        assert_eq!(error.code, ErrorCode::GrowthValueOverflow);
    }

    #[test]
    fn budget_exhaustion_is_reported() {
        let term = cnf::parse("ω").unwrap();
        let error = evaluate(&term, 5, &mut Budget::new(2), &mut Vec::new()).unwrap_err();
        assert_eq!(error.code, ErrorCode::BudgetExhausted);
    }
}
