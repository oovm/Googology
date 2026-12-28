//! 带注册记法版本的图示入口。

use crate::systems;
pub use googology_presentation::diagram::{
    BlockCandidate, DiagramAscendedCell, DiagramBlock, DiagramRange, DiagramReport, DiagramStep,
    DiagramStop, DiagramSummary,
};
use googology_types::{error::Result, system::SystemId};

/// 绘制某个记法系统的山视图。
pub fn mountain(system: SystemId, term: &str) -> Result<DiagramReport> {
    Ok(googology_presentation::diagram::mountain(system, term)?)
}

/// 绘制记录下来的基本列取样；`indices` 是每个取样条目携带的原观察指标。
pub fn samples(
    system: SystemId,
    source: Option<&str>,
    samples: &[String],
    indices: &[u64],
    stop: Option<DiagramStop>,
    rules: &[String],
) -> Result<DiagramReport> {
    Ok(googology_presentation::diagram::samples(system, systems::version(system), source, samples, indices, stop, rules)?)
}

/// 绘制记录下来的归约步序列。
pub fn reduction(system: SystemId, source: &str, steps: &[DiagramStep]) -> Result<DiagramReport> {
    Ok(googology_presentation::diagram::reduction(system, systems::version(system), source, steps)?)
}

/// 由一份已记录的块展开绘制块展开图；不执行展开。
pub fn block(system: SystemId, input: Option<&str>, record: &DiagramBlock) -> Result<DiagramReport> {
    Ok(googology_presentation::diagram::block(system, systems::version(system), input, record)?)
}
