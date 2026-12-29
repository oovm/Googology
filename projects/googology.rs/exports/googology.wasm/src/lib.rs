//! OpenGoogology 的浏览器 WebAssembly 表面。
//!
//! 每个导出接受一个带类型的 JS 请求对象并返回一个带类型的 JS 报告。
//! 数学规则保留在 Rust 能力 crate 中；本 crate 只为浏览器适配值。
//! 数学整数在命名字段上与 `bigint` 相互映射，其余值保持
//! 各自的形状，不再经过 JSON 文本。

#![deny(missing_docs)]

use wasm_bindgen::prelude::*;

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
use wae_wasm::{FromWasm, ToWasm};

fn argument_error(message: impl Into<String>) -> JsValue {
    JsValue::from_str(&format!("wasm/argument-invalid: {}", message.into()))
}

fn request_system(raw: &str) -> Result<SystemId, JsValue> {
    SystemId::parse(raw).ok_or_else(|| argument_error(format!("unknown system `{raw}`")))
}

fn request_operand(value: OperandRequest) -> Result<Operand, JsValue> {
    Ok(Operand::new(request_system(&value.system)?, value.term))
}

fn request_kind(raw: Option<&str>) -> Result<Option<ComparisonKind>, JsValue> {
    match raw {
        None => Ok(None),
        Some(text) => {
            ComparisonKind::parse(text).map(Some).ok_or_else(|| argument_error(format!("unknown comparison kind `{text}`")))
        }
    }
}

/// 帧数上限：先按共享常量检查，再转换为本平台可表示的执行参数。
fn frame_limit(steps: u64) -> Result<Option<usize>, GogError> {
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

/// 把一份类型化报告写回宿主；失败属于内部问题，不是请求错误。
fn to_wasm<T: ToWasm>(value: T) -> Result<JsValue, JsValue> {
    value.to_wasm().map_err(|error| JsValue::from_str(&format!("wasm/internal: {}", error.message())))
}

/// 报告无法映射到共享类型时说明是内部问题，而不是把损坏的值传给宿主。
fn internal_error(message: String) -> JsValue {
    JsValue::from_str(&format!("wasm/internal: {message}"))
}

/// 领域失败：抛一个带 `code` 与 `detail` 的 JS `Error`，与 Node 侧一致。
///
/// 诊断报告携带更具体的代码时优先使用它（例如 `bms/unsupported-height`）。
fn fail(error: GogError) -> JsValue {
    let code = error.diagnostic.as_ref().map_or_else(|| error.code.as_str().to_string(), |report| report.code.to_string());
    let js = js_sys::Error::new(&error.message);
    let _ = js_sys::Reflect::set(&js, &JsValue::from_str("code"), &JsValue::from_str(&code));
    if let Some(report) = &error.diagnostic {
        if let Ok(detail) = serde_json::to_value(report) {
            if let Ok(value) = wae_wasm::json_to_js(&detail) {
                let _ = js_sys::Reflect::set(&js, &JsValue::from_str("detail"), &value);
            }
        }
    }
    js.into()
}

/// 浏览器绑定的版本，形式为 JSON 字符串。
#[wasm_bindgen]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_string()
}

/// 能力矩阵。
#[wasm_bindgen]
pub fn systems() -> Result<JsValue, JsValue> {
    to_wasm(Engine.systems().iter().map(WireSystemInfo::from).collect::<Vec<_>>())
}

/// 规则注册表。
#[wasm_bindgen]
pub fn rules() -> Result<JsValue, JsValue> {
    to_wasm(Engine.rules().into_iter().map(WireRuleInfo::from).collect::<Vec<_>>())
}

/// 桥注册表。
#[wasm_bindgen]
pub fn bridges() -> Result<JsValue, JsValue> {
    to_wasm(Engine.bridges().iter().map(WireBridgeInfo::from).collect::<Vec<_>>())
}

/// 解析并规范化一个操作数。
#[wasm_bindgen]
pub fn parse(request: JsValue) -> Result<JsValue, JsValue> {
    let request = ParseRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let report = Engine.parse(request_operand(request.operand)?).map_err(fail)?;
    to_wasm(WireParseReport::from(&report))
}

/// 解析一种保留其字面书写形式的记法。
#[wasm_bindgen]
pub fn parse_tree(request: JsValue) -> Result<JsValue, JsValue> {
    let request = ParseRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let report = Engine.parse_tree(request_operand(request.operand)?).map_err(fail)?;
    to_wasm(WireParseReport::from(&report))
}

/// 比较两个操作数。
#[wasm_bindgen]
pub fn compare(request: JsValue) -> Result<JsValue, JsValue> {
    let request = CompareRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let left = request_operand(request.left)?;
    let right = request_operand(request.right)?;
    let kind = request_kind(request.kind.as_deref())?;
    let report = Engine.compare(left, right, kind).map_err(fail)?;
    to_wasm(WireCompareReport::from(&report))
}

/// 为一个操作数定阶。
#[wasm_bindgen]
pub fn rank(request: JsValue) -> Result<JsValue, JsValue> {
    let request = RankRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let operand = Operand::new(request_system(&request.system)?, request.term);
    let kind = request_kind(request.kind.as_deref())?;
    let report = Engine.rank(operand, kind).map_err(fail)?;
    to_wasm(WireRankReport::from(&report))
}

/// 观察一个基本列步。
///
/// 请求与报告都由 `googology_wire` 的类型化结构定义：`index` / `budget`
/// 只接受 `bigint`，报告里的 `index`、预算与 `bms.copies` 以 `bigint` 返回。
#[wasm_bindgen]
pub fn fs(request: JsValue) -> Result<JsValue, JsValue> {
    let request = WireFsRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let system = request_system(&request.system)?;
    let report = Engine
        .fs_with_options(
            system,
            &request.term,
            request.index_or_zero(),
            request.budget_or_default(),
            request.leg_based_ascension.unwrap_or(false),
        )
        .map_err(fail)?;
    WireFsReport::try_from(&report)
        .map_err(|error| JsValue::from_str(&format!("wasm/internal: {error}")))?
        .to_wasm()
        .map_err(|error| JsValue::from_str(&format!("wasm/internal: {}", error.message())))
}

/// 在一个操作数上求值一个推导层级。
#[wasm_bindgen]
pub fn growth(request: JsValue) -> Result<JsValue, JsValue> {
    let request = WireGrowthRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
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
    let report = Engine
        .growth_bounded(Operand::new(system, request.term), hierarchy, index, budget, basis, frame_limit(steps).map_err(fail)?)
        .map_err(fail)?;
    WireGrowthReport::try_from(&report)
        .map_err(|error| JsValue::from_str(&format!("wasm/internal: {error}")))?
        .to_wasm()
        .map_err(|error| JsValue::from_str(&format!("wasm/internal: {}", error.message())))
}

/// 从其记录的状态续跑一次增长求值。
#[wasm_bindgen]
pub fn growth_resume(request: JsValue) -> Result<JsValue, JsValue> {
    let request = WireGrowthResumeRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let budget = request.budget_or_default();
    let steps = request.steps_or_zero();
    let state = GrowthStateRecord::try_from(request.state).map_err(argument_error)?;
    let report = Engine.growth_resume(state, budget, frame_limit(steps).map_err(fail)?).map_err(fail)?;
    WireGrowthReport::try_from(&report)
        .map_err(|error| JsValue::from_str(&format!("wasm/internal: {error}")))?
        .to_wasm()
        .map_err(|error| JsValue::from_str(&format!("wasm/internal: {}", error.message())))
}

/// 执行一个确定性的推导步。
#[wasm_bindgen]
pub fn step(request: JsValue) -> Result<JsValue, JsValue> {
    let request = WireStepRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let system = request_system(&request.system)?;
    let report = Engine.step(system, &request.term, request.copies_or_default()).map_err(fail)?;
    WireStepReport::from(&report).to_wasm().map_err(|error| JsValue::from_str(&format!("wasm/internal: {}", error.message())))
}

/// 将一个操作数转换到目标系统。
#[wasm_bindgen]
pub fn convert(request: JsValue) -> Result<JsValue, JsValue> {
    let request = ConvertRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let operand = request_operand(request.from)?;
    let to = request_system(&request.to)?;
    let require = match request.require.as_deref() {
        None => googology::bridge::Preservation::Ordinal,
        Some(raw) => googology::bridge::Preservation::parse(raw)
            .ok_or_else(|| argument_error(format!("unknown relation `{raw}`; use ordinal or image")))?,
    };
    let report = Engine.convert_with(operand, to, require).map_err(fail)?;
    to_wasm(WireConvertReport::from(&report))
}

/// 通过统一执行器驱动一个请求。
#[wasm_bindgen]
pub fn drive(request: JsValue) -> Result<JsValue, JsValue> {
    let request = WireDriveRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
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
    let report = report.map_err(fail)?;
    WireDriveReport::try_from(&report)
        .map_err(|error| JsValue::from_str(&format!("wasm/internal: {error}")))?
        .to_wasm()
        .map_err(|error| JsValue::from_str(&format!("wasm/internal: {}", error.message())))
}

/// 将一个已解析的项渲染为 TeX 片段。
#[wasm_bindgen]
pub fn tex(request: JsValue) -> Result<String, JsValue> {
    let request = TexRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    render_tex(request_system(&request.system)?, &request.term).map_err(fail)
}

/// 由一个记法项渲染深渊图。
#[wasm_bindgen]
pub fn diagram_abyss(request: JsValue) -> Result<JsValue, JsValue> {
    draw_layers(request, diagram::LayerDirection::Abyss)
}

/// 由同一记法项渲染山脉图。
#[wasm_bindgen]
pub fn diagram_mountain(request: JsValue) -> Result<JsValue, JsValue> {
    draw_layers(request, diagram::LayerDirection::Mountain)
}

fn draw_layers(request: JsValue, direction: diagram::LayerDirection) -> Result<JsValue, JsValue> {
    let request = AbyssRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let system = request_system(&request.system)?;
    let view = request.view.as_deref().map(diagram::parse_abyss_view).transpose().map_err(fail)?;
    let report = diagram::layered(system, &request.term, view, request.track, direction).map_err(fail)?;
    to_wasm(WireDiagramReport::try_from(&report).map_err(internal_error)?)
}

/// 渲染已经计算好的基本列取样。
#[wasm_bindgen]
pub fn diagram_expansion(request: JsValue) -> Result<JsValue, JsValue> {
    let request = ExpansionRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let system = request_system(&request.system)?;
    let stop = request.stop.map(DiagramStop::try_from).transpose().map_err(argument_error)?;
    let report = diagram::samples(system, request.source.as_deref(), &request.samples, &request.indices, stop, &request.rules)
        .map_err(fail)?;
    to_wasm(WireDiagramReport::try_from(&report).map_err(internal_error)?)
}

/// 由一份已记录的块展开绘制块展开图。
#[wasm_bindgen]
pub fn diagram_block(request: JsValue) -> Result<JsValue, JsValue> {
    let request = BlockRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let system = request_system(&request.system)?;
    let record = diagram::DiagramBlock::from(&request.record);
    let report = diagram::block(system, request.input.as_deref(), &record).map_err(fail)?;
    to_wasm(WireDiagramReport::try_from(&report).map_err(internal_error)?)
}

/// 渲染已经记录的连续展开步。
#[wasm_bindgen]
pub fn diagram_reduction(request: JsValue) -> Result<JsValue, JsValue> {
    let request = ReductionRequest::from_wasm(request).map_err(|error| argument_error(error.message()))?;
    let system = request_system(&request.system)?;
    let steps = request.steps.into_iter().map(DiagramStep::try_from).collect::<Result<Vec<_>, _>>().map_err(argument_error)?;
    let report = diagram::reduction(system, &request.source, &steps).map_err(fail)?;
    to_wasm(WireDiagramReport::try_from(&report).map_err(internal_error)?)
}
