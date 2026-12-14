//! 按需观察基本列的工作预算。
//!
//! 预算计量规则应用次数与产生的列数。它从不意味着
//! 终止证明：耗尽预算会单独报告一种结果。

use serde::Serialize;

use crate::error::{ErrorCode, GogError, Result};

/// 单次观察步骤的剩余工作量额度。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Budget {
    limit: u64,
    used: u64,
}

/// 预算的可序列化快照。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BudgetReport {
    /// 总允许额度。
    pub limit: u64,
    /// 已完成工作消耗的单位数。
    pub used: u64,
    /// 仍可用的单位数。
    pub remaining: u64,
}

impl Budget {
    /// 创建一个具有 `limit` 个单位的预算。零是合法且立即耗尽的预算。
    pub fn new(limit: u64) -> Self {
        Self { limit, used: 0 }
    }

    /// 消耗 `units`，或在耗尽时报告而不会部分消耗。
    ///
    /// 累计总量必须保持在限额之内，因此会使 `u64` 溢出的请求
    /// 会被拒绝，而不是饱和回限额。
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

    /// 到目前为止消耗的单位数。
    pub fn used(&self) -> u64 {
        self.used
    }

    /// 仍可用的单位数。
    pub fn remaining(&self) -> u64 {
        self.limit - self.used
    }

    /// 可序列化的快照。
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
