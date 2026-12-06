//! OpenGoogology core.
//!
//! The core owns notation systems, normalization, fundamental sequences,
//! cross-system bridges, budgets and reasoning records. Bindings map values and
//! never reimplement a mathematical rule.
//!
//! Three comparison kinds are kept separate: finite-integer size, ordinal-term
//! order and function-growth strength. A finite observation never establishes a
//! well-order or a termination proof.

#![deny(missing_docs)]

pub mod bridge;
pub mod budget;
pub mod diagram;
pub mod engine;
pub mod error;
pub mod growth;
pub mod pss_trans;
pub mod reasoning;
pub mod systems;
pub mod tex;

pub use bridge::{BRIDGES, BridgeMeta, BridgeReference};
pub use budget::{Budget, BudgetReport};
pub use diagram::{DiagramRange, DiagramReport, DiagramStep, DiagramStop, DiagramSummary};
pub use engine::{
    Bound, CompareReport, ConvertReport, Engine, FsReport, GrowthReport, Operand, OperandReport, ParseReport, RankReport,
};
pub use error::{ErrorCode, GogError, Result};
pub use reasoning::{RULES, Reason, ReasoningStep, RuleMeta, RuleReference};
pub use systems::{ComparisonKind, SystemId, SystemInfo};
pub use tex::render as render_tex;
