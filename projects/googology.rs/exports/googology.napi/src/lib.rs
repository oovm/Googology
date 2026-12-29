//! OpenGoogology 的轻量 Node-API 表面。
//!
//! 每个导出接受一个带类型的 JS 请求对象并返回一个带类型的 JS 报告。
//! 数学整数以 `bigint` 传输；参数解析、帮助
//! 文本、本地化与退出码属于 TypeScript 层，而
//! 每一条数学规则都位于 Rust 能力 crate 中。

#![deny(missing_docs)]

use wae::{Error, Result, function, register_module};

use googology::{
    engine::{
        Engine, Operand,
        diagram::{self, DiagramStep, DiagramStop},
    },
    growth::{Basis, GrowthStateRecord, Hierarchy},
    presentation::tex::render as render_tex,
    types::{
        error::GogError,
        system::{ComparisonKind, SystemId},
    },
};
use googology_wire::{
    AbyssRequest, BlockRequest, CompareRequest, ConvertRequest, ExpansionRequest, MAX_STEPS, OperandRequest, ParseRequest,
    RankRequest, ReductionRequest, TexRequest, WireBridgeInfo, WireCompareReport, WireConvertReport, WireDiagramReport,
    WireDriveReport, WireDriveRequest, WireFsReport, WireFsRequest, WireGrowthReport, WireGrowthRequest,
    WireGrowthResumeRequest, WireParseReport, WireRankReport, WireRuleInfo, WireStepReport, WireStepRequest, WireSystemInfo,
};

fn argument_error(message: impl Into<String>) -> Error {
    Error::new(format!("native/argument-invalid: {}", message.into()))
}

/// 领域失败：稳定 code 走 `error.code`，结构化诊断走 `error.detail`。
///
/// 诊断报告携带更具体的代码时优先使用它（例如 `bms/unsupported-height`），
/// 否则回落到错误自带的传输代码。
fn fail(error: GogError) -> Error {
    let code = error.diagnostic.as_ref().map_or_else(|| error.code.as_str().to_string(), |report| report.code.to_string());
    let mut out = Error::new(error.message.clone()).code(code);
    if let Some(report) = &error.diagnostic {
        out = out.detail(serde_json::to_value(report).unwrap_or(serde_json::Value::Null));
    }
    out
}

/// 报告无法映射到共享类型时说明是内部问题，而不是把损坏的值传给宿主。
fn internal_error(message: String) -> Error {
    Error::new(format!("native/internal: {message}"))
}

fn request_system(raw: &str) -> Result<SystemId> {
    SystemId::parse(raw).ok_or_else(|| argument_error(format!("unknown system `{raw}`")))
}

fn request_operand(value: OperandRequest) -> Result<Operand> {
    Ok(Operand::new(request_system(&value.system)?, value.term))
}

fn request_kind(raw: Option<&str>) -> Result<Option<ComparisonKind>> {
    match raw {
        None => Ok(None),
        Some(text) => {
            ComparisonKind::parse(text).map(Some).ok_or_else(|| argument_error(format!("unknown comparison kind `{text}`")))
        }
    }
}

/// 帧数上限：先按共享常量检查，再转换为本平台可表示的执行参数。
fn frame_limit(steps: u64) -> std::result::Result<Option<usize>, GogError> {
    if steps == 0 {
        return Ok(None);
    }
    if steps > MAX_STEPS {
        return Err(GogError::new(
            googology::types::error::ErrorCode::InputOutOfDomain,
            format!("`steps` exceeds the shared frame limit ({MAX_STEPS})"),
        ));
    }
    Ok(Some(steps as usize))
}

/// 原生绑定的版本。
#[function]
fn version() -> Result<String> {
    Ok(env!("CARGO_PKG_VERSION").to_string())
}

/// 能力矩阵。
#[function]
fn systems() -> Result<Vec<WireSystemInfo>> {
    Ok(Engine.systems().iter().map(WireSystemInfo::from).collect())
}

/// 规则注册表。
#[function]
fn rules() -> Result<Vec<WireRuleInfo>> {
    Ok(Engine.rules().into_iter().map(WireRuleInfo::from).collect())
}

/// 桥注册表。
#[function]
fn bridges() -> Result<Vec<WireBridgeInfo>> {
    Ok(Engine.bridges().iter().map(WireBridgeInfo::from).collect())
}

/// 解析并规范化一个操作数。
#[function]
fn parse(request: ParseRequest) -> Result<WireParseReport> {
    Engine.parse(request_operand(request.operand)?).map_err(fail).map(|report| WireParseReport::from(&report))
}

/// 解析一种保留其字面书写形式的记法。
#[function]
fn parse_tree(request: ParseRequest) -> Result<WireParseReport> {
    Engine.parse_tree(request_operand(request.operand)?).map_err(fail).map(|report| WireParseReport::from(&report))
}

/// 比较两个操作数。
#[function]
fn compare(request: CompareRequest) -> Result<WireCompareReport> {
    let left = request_operand(request.left)?;
    let right = request_operand(request.right)?;
    let kind = request_kind(request.kind.as_deref())?;
    Engine.compare(left, right, kind).map_err(fail).map(|report| WireCompareReport::from(&report))
}

/// 为一个操作数定阶。
#[function]
fn rank(request: RankRequest) -> Result<WireRankReport> {
    let operand = Operand::new(request_system(&request.system)?, request.term);
    let kind = request_kind(request.kind.as_deref())?;
    Engine.rank(operand, kind).map_err(fail).map(|report| WireRankReport::from(&report))
}

/// 观察一个基本列步。
///
/// 请求与报告都由 `googology_wire` 的类型化结构定义：`index` / `budget`
/// 只接受 `bigint`，报告里的 `index`、预算与 `bms.copies` 以 `bigint` 返回。
#[function]
fn fs(request: WireFsRequest) -> Result<WireFsReport> {
    let system = request_system(&request.system)?;
    Engine
        .fs_with_options(
            system,
            &request.term,
            request.index_or_zero(),
            request.budget_or_default(),
            request.leg_based_ascension.unwrap_or(false),
        )
        .map_err(fail)
        .and_then(|report| WireFsReport::try_from(&report).map_err(internal_error))
}

/// 在一个操作数上求值一个推导层级。
#[function]
fn growth(request: WireGrowthRequest) -> Result<WireGrowthReport> {
    let system = request_system(&request.system)?;
    let index = request.index_or_zero();
    let budget = request.budget_or_default();
    let steps = request.steps_or_zero();
    let hierarchy = match request.hierarchy.as_deref() {
        None => Hierarchy::Fast,
        Some(raw) => {
            Hierarchy::parse(raw).ok_or_else(|| argument_error(format!("unknown hierarchy `{raw}`; use fgh or hardy")))?
        }
    };
    let basis = match request.basis.as_deref() {
        None => None,
        Some(raw) => Some(
            Basis::parse(raw)
                .ok_or_else(|| argument_error(format!("unknown basis `{raw}`; use native, cnf, veblen, bocf or mocf")))?,
        ),
    };
    Engine
        .growth_bounded(Operand::new(system, request.term), hierarchy, index, budget, basis, frame_limit(steps).map_err(fail)?)
        .map_err(fail)
        .and_then(|report| WireGrowthReport::try_from(&report).map_err(internal_error))
}

/// 从其记录的状态续跑一次增长求值。
#[function]
fn growth_resume(request: WireGrowthResumeRequest) -> Result<WireGrowthReport> {
    let budget = request.budget_or_default();
    let steps = request.steps_or_zero();
    let state = GrowthStateRecord::try_from(request.state).map_err(argument_error)?;
    Engine
        .growth_resume(state, budget, frame_limit(steps).map_err(fail)?)
        .map_err(fail)
        .and_then(|report| WireGrowthReport::try_from(&report).map_err(internal_error))
}

/// 由一个记法项渲染深渊图。
#[function]
fn diagram_abyss(request: AbyssRequest) -> Result<WireDiagramReport> {
    draw_layers(request, diagram::LayerDirection::Abyss)
}

/// 由同一记法项渲染山脉图。
#[function]
fn diagram_mountain(request: AbyssRequest) -> Result<WireDiagramReport> {
    draw_layers(request, diagram::LayerDirection::Mountain)
}

fn draw_layers(request: AbyssRequest, direction: diagram::LayerDirection) -> Result<WireDiagramReport> {
    let system = request_system(&request.system)?;
    let view = request.view.as_deref().map(diagram::parse_abyss_view).transpose().map_err(fail)?;
    diagram::layered(system, &request.term, view, request.track, direction)
        .map_err(fail)
        .and_then(|report| WireDiagramReport::try_from(&report).map_err(internal_error))
}

/// 渲染已经计算好的基本列取样。
#[function]
fn diagram_expansion(request: ExpansionRequest) -> Result<WireDiagramReport> {
    let system = request_system(&request.system)?;
    let stop = request.stop.map(DiagramStop::try_from).transpose().map_err(argument_error)?;
    diagram::samples(system, request.source.as_deref(), &request.samples, &request.indices, stop, &request.rules)
        .map_err(fail)
        .and_then(|report| WireDiagramReport::try_from(&report).map_err(internal_error))
}

/// 由一份已记录的块展开绘制块展开图。
#[function]
fn diagram_block(request: BlockRequest) -> Result<WireDiagramReport> {
    let system = request_system(&request.system)?;
    let record = diagram::DiagramBlock::from(&request.record);
    diagram::block(system, request.input.as_deref(), &record)
        .map_err(fail)
        .and_then(|report| WireDiagramReport::try_from(&report).map_err(internal_error))
}

/// 将一个已解析的项渲染为 TeX 片段。
#[function]
fn tex(request: TexRequest) -> Result<String> {
    render_tex(request_system(&request.system)?, &request.term).map_err(fail)
}

/// 渲染已经记录的连续展开步。
#[function]
fn diagram_reduction(request: ReductionRequest) -> Result<WireDiagramReport> {
    let system = request_system(&request.system)?;
    let steps = request
        .steps
        .into_iter()
        .map(DiagramStep::try_from)
        .collect::<std::result::Result<Vec<_>, _>>()
        .map_err(argument_error)?;
    diagram::reduction(system, &request.source, &steps)
        .map_err(fail)
        .and_then(|report| WireDiagramReport::try_from(&report).map_err(internal_error))
}

/// 执行一个确定性的推导步。
#[function]
fn step(request: WireStepRequest) -> Result<WireStepReport> {
    let system = request_system(&request.system)?;
    Engine.step(system, &request.term, request.copies_or_default()).map_err(fail).map(|report| WireStepReport::from(&report))
}

/// 通过统一执行器驱动一个请求。
#[function]
fn drive(request: WireDriveRequest) -> Result<WireDriveReport> {
    let system = request_system(&request.system)?;
    let budget = request.budget_or_default();
    let index = request.index_or_zero();
    let leg_based_ascension = request.leg_based_ascension.unwrap_or(false);
    let WireDriveRequest { term, op, mode, indices, copies, count, .. } = request;
    let indices = indices.unwrap_or_default();
    let copies = copies.unwrap_or_default();
    if leg_based_ascension && op != "fs" {
        return Err(argument_error("legBasedAscension is only valid for fs requests"));
    }
    let report = match op.as_str() {
        "fs" => match count {
            Some(count) => {
                let count = usize::try_from(count).map_err(|_| argument_error("`count` does not fit this platform"))?;
                Engine.reduction_with(system, &term, index, count, budget, leg_based_ascension)
            }
            None => match mode.as_deref().unwrap_or("sample") {
                "sample" => Engine.sample_with(system, &term, &indices, budget, leg_based_ascension),
                "run" => Engine.run_with(system, &term, &indices, budget, leg_based_ascension),
                other => return Err(argument_error(format!("unknown drive mode `{other}`; use sample or run"))),
            },
        },
        "step" => {
            let count =
                usize::try_from(count.unwrap_or(1)).map_err(|_| argument_error("`count` does not fit this platform"))?;
            Engine.run_steps(system, &term, count, budget)
        }
        "chop" => Engine.chop(system, &term, &copies, budget),
        other => return Err(argument_error(format!("unknown drive op `{other}`; use fs, step or chop"))),
    };
    report.map_err(fail).and_then(|report| WireDriveReport::try_from(&report).map_err(internal_error))
}

/// 将一个操作数转换到目标系统。
#[function]
fn convert(request: ConvertRequest) -> Result<WireConvertReport> {
    let operand = request_operand(request.from)?;
    let to = request_system(&request.to)?;
    let require = match request.require.as_deref() {
        None => googology::bridge::Preservation::Ordinal,
        Some(raw) => googology::bridge::Preservation::parse(raw)
            .ok_or_else(|| argument_error(format!("unknown relation `{raw}`; use ordinal or image")))?,
    };
    Engine.convert_with(operand, to, require).map_err(fail).map(|report| WireConvertReport::from(&report))
}

register_module![
    version,
    systems,
    rules,
    bridges,
    parse,
    parse_tree,
    compare,
    rank,
    fs,
    growth,
    growth_resume,
    step,
    drive,
    convert,
    tex,
    diagram_abyss,
    diagram_mountain,
    diagram_expansion,
    diagram_block,
    diagram_reduction
];
