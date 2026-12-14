//! OpenGoogology 的轻量 Node-API 表面。
//!
//! 每个导出接受一个带类型的 JS 请求对象并返回一个 JS 对象。
//! 数学整数以 `bigint` 传输；参数解析、帮助
//! 文本、本地化与退出码属于 TypeScript 层，而
//! 每一条数学规则都位于 Rust 能力 crate 中。

#![deny(missing_docs)]

use serde::Serialize;
use serde_json::Value;
use wae::{CallContext, Error, JsValue, Result, function, register_module};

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
    CompareRequest, ConvertRequest, DriveRequest, ExpansionRequest, GrowthRequest, GrowthResumeRequest, MountainRequest,
    OperandRequest, ParseRequest, RankRequest, ReductionRequest, StepRequest, TexRequest, WireFsReport, WireFsRequest,
    drive_math, growth_math, reasoning_math, request_math,
};

mod transport;

use wae::MathFields;

fn argument_error(message: impl Into<String>) -> Error {
    Error::new(format!("native/argument-invalid: {}", message.into()))
}

fn respond<T: Serialize + ?Sized>(ctx: &CallContext, value: &T, math: MathFields) -> Result<JsValue> {
    transport::respond(value, ctx.env(), math)
}

fn fail(error: GogError) -> Error {
    match &error.diagnostic {
        Some(report) => {
            Error::new(serde_json::to_string(report).unwrap_or_else(|_| format!("{}: {}", error.code.as_str(), error.message)))
        }
        None => Error::new(format!("{}: {}", error.code.as_str(), error.message)),
    }
}

/// 报告无法映射到共享类型时说明是内部问题，而不是把损坏的值传给宿主。
fn internal_error(message: String) -> Error {
    Error::new(format!("native/internal: {message}"))
}

fn typed_request<T: serde::de::DeserializeOwned>(ctx: &CallContext, name: &str) -> Result<T> {
    let value = ctx.args().first().copied().ok_or_else(|| argument_error("a required request object is missing"))?;
    let json = transport::request(value, request_math(name)).map_err(|error| argument_error(error.message()))?;
    serde_json::from_value(json).map_err(|error| argument_error(format!("{name} request: {error}")))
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

fn frame_limit(steps: u64) -> Result<Option<usize>> {
    match steps {
        0 => Ok(None),
        value => usize::try_from(value).map(Some).map_err(|_| argument_error("`steps` is too large")),
    }
}

/// 原生绑定的版本。
#[function]
fn version(ctx: CallContext) -> Result<JsValue> {
    ctx.env().string(env!("CARGO_PKG_VERSION"))
}

/// 能力矩阵。
#[function]
fn systems(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.systems(), transport::no_math)
}

/// 规则注册表。
#[function]
fn rules(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.rules(), transport::no_math)
}

/// 桥注册表。
#[function]
fn bridges(ctx: CallContext) -> Result<JsValue> {
    respond(&ctx, &Engine.bridges(), transport::no_math)
}

/// 解析并规范化一个操作数。
#[function]
fn parse(ctx: CallContext) -> Result<JsValue> {
    let request: ParseRequest = typed_request(&ctx, "parse")?;
    Engine.parse(request_operand(request.operand)?).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 解析一种保留其字面书写形式的记法。
#[function]
fn parse_tree(ctx: CallContext) -> Result<JsValue> {
    let request: ParseRequest = typed_request(&ctx, "parse_tree")?;
    Engine
        .parse_tree(request_operand(request.operand)?)
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 比较两个操作数。
#[function]
fn compare(ctx: CallContext) -> Result<JsValue> {
    let request: CompareRequest = typed_request(&ctx, "compare")?;
    let left = request_operand(request.left)?;
    let right = request_operand(request.right)?;
    let kind = request_kind(request.kind.as_deref())?;
    Engine.compare(left, right, kind).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 为一个操作数定阶。
#[function]
fn rank(ctx: CallContext) -> Result<JsValue> {
    let request: RankRequest = typed_request(&ctx, "rank")?;
    let operand = Operand::new(request_system(&request.system)?, request.term);
    let kind = request_kind(request.kind.as_deref())?;
    Engine.rank(operand, kind).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 观察一个基本列步。
///
/// 请求与报告都由 `googology_wire` 的类型化结构定义：`index` / `budget`
/// 只接受 `bigint`，报告里的 `index`、预算与 `bms.copies` 以 `bigint` 返回。
#[function]
fn fs(request: WireFsRequest) -> Result<WireFsReport> {
    let system = request_system(&request.system)?;
    Engine
        .fs(system, &request.term, request.index_or_zero(), request.budget_or_default())
        .map_err(fail)
        .and_then(|report| WireFsReport::try_from(&report).map_err(internal_error))
}

/// 在一个操作数上求值一个推导层级。
#[function]
fn growth(ctx: CallContext) -> Result<JsValue> {
    let request: GrowthRequest = typed_request(&ctx, "growth")?;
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
        .growth_bounded(Operand::new(system, request.term), hierarchy, index, budget, basis, frame_limit(steps)?)
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report, growth_math))
}

/// 从其记录的状态续跑一次增长求值。
#[function]
fn growth_resume(ctx: CallContext) -> Result<JsValue> {
    let request: GrowthResumeRequest = typed_request(&ctx, "growth_resume")?;
    let budget = request.budget_or_default();
    let steps = request.steps_or_zero();
    let state = serde_json::from_value::<GrowthStateRecord>(request.state)
        .map_err(|error| argument_error(format!("invalid `state`: {error}")))?;
    Engine
        .growth_resume(state, budget, frame_limit(steps)?)
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report, growth_math))
}

/// 由一个 BM4 项渲染山形图。
#[function]
fn diagram_mountain(ctx: CallContext) -> Result<JsValue> {
    let request: MountainRequest = typed_request(&ctx, "diagram_mountain")?;
    diagram::mountain(&request.term).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 渲染已经计算好的基本列取样。
#[function]
fn diagram_expansion(ctx: CallContext) -> Result<JsValue> {
    let request: ExpansionRequest = typed_request(&ctx, "diagram_expansion")?;
    let system = request_system(&request.system)?;
    let stop = match request.stop {
        None | Some(Value::Null) => None,
        Some(value) => Some(
            serde_json::from_value::<DiagramStop>(value).map_err(|error| argument_error(format!("invalid `stop`: {error}")))?,
        ),
    };
    diagram::samples(system, request.source.as_deref(), &request.samples, stop)
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 将一个已解析的项渲染为 TeX 片段。
#[function]
fn tex(ctx: CallContext) -> Result<JsValue> {
    let request: TexRequest = typed_request(&ctx, "tex")?;
    let value = render_tex(request_system(&request.system)?, &request.term).map_err(fail)?;
    ctx.env().string(&value)
}

/// 渲染已经记录的连续展开步。
#[function]
fn diagram_reduction(ctx: CallContext) -> Result<JsValue> {
    let request: ReductionRequest = typed_request(&ctx, "diagram_reduction")?;
    let system = request_system(&request.system)?;
    let steps = serde_json::from_value::<Vec<DiagramStep>>(request.steps)
        .map_err(|error| argument_error(format!("invalid `steps`: {error}")))?;
    diagram::reduction(system, &request.source, &steps)
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report, transport::no_math))
}

/// 执行一个确定性的推导步。
#[function]
fn step(ctx: CallContext) -> Result<JsValue> {
    let request: StepRequest = typed_request(&ctx, "step")?;
    let system = request_system(&request.system)?;
    Engine
        .step(system, &request.term, request.copies_or_default())
        .map_err(fail)
        .and_then(|report| respond(&ctx, &report, reasoning_math as MathFields))
}

/// 通过统一执行器驱动一个请求。
#[function]
fn drive(ctx: CallContext) -> Result<JsValue> {
    let request: DriveRequest = typed_request(&ctx, "drive")?;
    let system = request_system(&request.system)?;
    let budget = request.budget_or_default();
    let index = request.index_or_zero();
    let DriveRequest { term, op, mode, indices, copies, count, .. } = request;
    let indices = indices.unwrap_or_default();
    let copies = copies.unwrap_or_default();
    let report = match op.as_str() {
        "fs" => match count {
            Some(count) => {
                let count = usize::try_from(count).map_err(|_| argument_error("`count` does not fit this platform"))?;
                Engine.reduction(system, &term, index, count, budget)
            }
            None => match mode.as_deref().unwrap_or("sample") {
                "sample" => Engine.sample(system, &term, &indices, budget),
                "run" => Engine.run(system, &term, &indices, budget),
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
    report.map_err(fail).and_then(|report| respond(&ctx, &report, drive_math))
}

/// 将一个操作数转换到目标系统。
#[function]
fn convert(ctx: CallContext) -> Result<JsValue> {
    let request: ConvertRequest = typed_request(&ctx, "convert")?;
    let operand = request_operand(request.from)?;
    let to = request_system(&request.to)?;
    let require = match request.require.as_deref() {
        None => googology::bridge::Preservation::Ordinal,
        Some(raw) => googology::bridge::Preservation::parse(raw)
            .ok_or_else(|| argument_error(format!("unknown relation `{raw}`; use ordinal or image")))?,
    };
    Engine.convert_with(operand, to, require).map_err(fail).and_then(|report| respond(&ctx, &report, transport::no_math))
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
    diagram_mountain,
    diagram_expansion,
    diagram_reduction
];
