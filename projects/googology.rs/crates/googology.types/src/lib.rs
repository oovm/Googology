//! 共享的标识符、预算、诊断与推导记录。

#![deny(missing_docs)]

pub mod budget;
pub mod diagnostic;
pub mod error;
pub mod reasoning;
pub mod system;

pub use googology_types_macros::Diagnostic;
