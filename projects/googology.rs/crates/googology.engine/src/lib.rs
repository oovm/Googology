//! System dispatcher and capability aggregation for OpenGoogology.
//!
//! The engine routes one `SystemId` to the capability crate that owns the
//! notation, selects eligible bridges and assembles cross-system reports. It
//! does not own a notation AST, a mathematical rule or localized prose.

#![deny(missing_docs)]

pub mod diagram;
mod engine;
mod rules;
mod systems;
pub mod vm;

pub use engine::{
    Bound, CompareReport, ConvertEdge, ConvertReport, DriveReport, DriveOp, Engine, FsReport, GrowthReport, Operand,
    OperandReport, ParseReport, RankReport, StepReport,
};
