//! Diagram entry points with the registered notation versions.

use crate::systems;
use googology_types::{error::Result, system::SystemId};

pub use googology_presentation::diagram::{DiagramRange, DiagramReport, DiagramStep, DiagramStop, DiagramSummary};

/// Draws the mountain view of a BM4 term.
pub fn mountain(term: &str) -> Result<DiagramReport> {
    Ok(googology_presentation::diagram::mountain(term)?)
}

/// Draws recorded fundamental-sequence samples.
pub fn samples(system: SystemId, source: Option<&str>, samples: &[String], stop: Option<DiagramStop>) -> Result<DiagramReport> {
    Ok(googology_presentation::diagram::samples(system, systems::version(system), source, samples, stop)?)
}

/// Draws a recorded sequence of reduction steps.
pub fn reduction(system: SystemId, source: &str, steps: &[DiagramStep]) -> Result<DiagramReport> {
    Ok(googology_presentation::diagram::reduction(system, systems::version(system), source, steps)?)
}
