//! 带注册记法版本的图示入口。

use crate::systems;
pub use googology_presentation::diagram::{
    AbyssDifferenceEndpoint, AbyssDifferenceEndpoints, AbyssDifferenceLeg, AbyssLaneCell, AbyssLaneRow, AbyssLanes,
    AbyssSummary, AbyssTrackedLeg, AbyssView, BlockCandidate, DiagramAscendedCell, DiagramBlock, DiagramRange, DiagramReport,
    DiagramStep, DiagramStop, DiagramSummary, LayerDirection,
};
use googology_types::{error::Result, system::SystemId};

/// 解析调用方给出的深渊视图名；未知名称属于图的非法选项。
pub fn parse_abyss_view(raw: &str) -> Result<AbyssView> {
    match raw {
        "numbers" => Ok(AbyssView::Numbers),
        "matrix" => Ok(AbyssView::Matrix),
        other => Err(googology_presentation::diagram::DiagramError::invalid_option(
            "view",
            format!("unknown abyss view `{other}`; use numbers or matrix"),
        ))?,
    }
}

/// 绘制某个记法系统的深渊图。
pub fn abyss(system: SystemId, term: &str, view: Option<AbyssView>, track: Option<i64>) -> Result<DiagramReport> {
    layered(system, term, view, track, LayerDirection::Abyss)
}

/// 原词在下的山脉图与原词在上的深渊图共用一套结构。
pub fn layered(
    system: SystemId,
    term: &str,
    view: Option<AbyssView>,
    track: Option<i64>,
    direction: LayerDirection,
) -> Result<DiagramReport> {
    let track = match track {
        None => None,
        Some(value) => Some(usize::try_from(value).map_err(|_| {
            googology_presentation::diagram::DiagramError::invalid_option(
                "track",
                format!("track column {value} is outside the valid column range"),
            )
        })?),
    };
    Ok(googology_presentation::diagram::layered(system, term, view, track, direction)?)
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
