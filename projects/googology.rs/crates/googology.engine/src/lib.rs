//! OpenGoogology 的系统调度与能力聚合。
//!
//! 引擎把一个 `SystemId` 路由到拥有该记法的能力 crate，
//! 挑选可用的桥并组装跨系统报告。它
//! 不拥有记法 AST、数学规则或本地化文案。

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
