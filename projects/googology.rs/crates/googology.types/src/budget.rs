//! Work budget for on-demand fundamental-sequence observation.
//!
//! A budget counts rule applications and produced columns. It never implies a
//! termination proof: exhausting it reports a separate outcome.

use serde::Serialize;

use crate::error::{ErrorCode, GogError, Result};

/// Remaining work allowance for one observation step.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Budget {
    limit: u64,
    used: u64,
}

/// Serializable snapshot of a budget.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BudgetReport {
    /// Total allowance.
    pub limit: u64,
    /// Units consumed by the completed work.
    pub used: u64,
    /// Units still available.
    pub remaining: u64,
}

impl Budget {
    /// Creates a budget with `limit` units. Zero is a valid, immediately tight budget.
    pub fn new(limit: u64) -> Self {
        Self { limit, used: 0 }
    }

    /// Consumes `units`, or reports exhaustion without partially consuming.
    ///
    /// The running total must stay within the limit, so a request that would
    /// overflow `u64` is rejected instead of saturating back to the limit.
    pub fn spend(&mut self, units: u64) -> Result<()> {
        let requested = self.used.checked_add(units).ok_or_else(|| {
            GogError::new(
                ErrorCode::BudgetExhausted,
                format!("requested {units} units after {} used, which overflows the counter", self.used),
            )
        })?;
        if requested > self.limit {
            return Err(GogError::new(
                ErrorCode::BudgetExhausted,
                format!("requested {requested} units, limit is {}", self.limit),
            ));
        }
        self.used = requested;
        Ok(())
    }

    /// Units consumed so far.
    pub fn used(&self) -> u64 {
        self.used
    }

    /// Units still available.
    pub fn remaining(&self) -> u64 {
        self.limit - self.used
    }

    /// Serializable snapshot.
    pub fn report(&self) -> BudgetReport {
        BudgetReport { limit: self.limit, used: self.used, remaining: self.remaining() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn spend_accumulates_until_limit() {
        let mut budget = Budget::new(3);
        budget.spend(2).unwrap();
        budget.spend(1).unwrap();
        assert_eq!(budget.remaining(), 0);
        assert_eq!(budget.spend(1).unwrap_err().code, ErrorCode::BudgetExhausted);
        assert_eq!(budget.used(), 3);
    }

    #[test]
    fn exhaustion_does_not_partially_consume() {
        let mut budget = Budget::new(2);
        assert!(budget.spend(3).is_err());
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn a_full_counter_rejects_further_work() {
        let mut budget = Budget::new(u64::MAX);
        budget.spend(u64::MAX).unwrap();
        assert_eq!(budget.remaining(), 0);
        assert_eq!(budget.spend(1).unwrap_err().code, ErrorCode::BudgetExhausted);
        assert_eq!(budget.used(), u64::MAX);
    }
}
