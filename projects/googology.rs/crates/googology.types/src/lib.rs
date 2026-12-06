//! Shared identifiers, budgets, diagnostics and reasoning records.

#![deny(missing_docs)]

pub mod budget;
pub mod diagnostic;
pub mod error;
pub mod reasoning;
pub mod system;

pub use googology_types_macros::Diagnostic;
