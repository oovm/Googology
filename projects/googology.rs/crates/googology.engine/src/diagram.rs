//! 带注册记法版本的图示入口。

use crate::systems;
use googology_types::{error::Result, system::SystemId};

pub use googology_presentation::diagram::{DiagramRange, DiagramReport, DiagramStep, DiagramStop, DiagramSummary};

/// 绘制 BM4 项的山视图。
pub fn mountain(term: &str) -> Result<DiagramReport> {
    Ok(googology_presentation::diagram::mountain(term)?)
}

/// 绘制记录下来的基本列取样。
pub fn samples(system: SystemId, source: Option<&str>, samples: &[String], stop: Option<DiagramStop>) -> Result<DiagramReport> {
    Ok(googology_presentation::diagram::samples(system, systems::version(system), source, samples, stop)?)
}

/// 绘制记录下来的归约步序列。
pub fn reduction(system: SystemId, source: &str, steps: &[DiagramStep]) -> Result<DiagramReport> {
    Ok(googology_presentation::diagram::reduction(system, systems::version(system), source, steps)?)
}
