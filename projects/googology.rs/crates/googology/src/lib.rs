//! Public Rust facade for the OpenGoogology notation toolbox.

#![deny(missing_docs)]

pub mod diagram;
mod engine;
mod rules;
mod systems;

pub use engine::{
    Bound, CompareReport, ConvertReport, Engine, FsReport, GrowthReport, Operand, OperandReport, ParseReport, RankReport,
    StepReport,
};
pub use googology_bridge::{BRIDGES, BridgeMeta, BridgeReference};
pub use googology_growth::Hierarchy;
pub use googology_presentation::tex::render as render_tex;
pub use googology_types::{
    budget::{Budget, BudgetReport},
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, RuleMeta, RuleReference},
    system::{ComparisonKind, SystemId, SystemInfo},
};
