//! Deterministic figures over the rules the engine already owns.
//!
//! Every node, edge, label and highlight here is decided by a rule fact:
//! the column entry and parent reference for a mountain, or the index and
//! result record of an expansion. Layout is a project-local adapter. Boost
//! Plotter only supplies the primitives and the SVG writer, and it never sees
//! notation values.
//!
//! Height in a mountain figure is the declared BMS column entry, not an
//! ordinal magnitude or a growth-strength claim. A missing rule is a stop
//! marker on the figure, not an invented edge.

use serde::Serialize;

use plotter_scene::{
    Color, DisplayScene, NodeKind, Point, Rect, SceneNode, SemanticRole, ShapeStyle, Size, TextAnchor, TextStyle,
};

use crate::budget::Budget;
use crate::error::{ErrorCode, GogError, Result};
use crate::reasoning::{self, ReasoningStep, RuleReference};
use crate::systems::{SystemId, bms, cnf, nat};

const FONT_FAMILY: &str = "ui-sans-serif, system-ui, -apple-system, Segoe UI, sans-serif";
const INK: Color = Color::rgb(17, 24, 39);
const MUTED: Color = Color::rgb(100, 116, 139);
const GRID: Color = Color::rgb(226, 232, 240);
const EDGE: Color = Color::rgb(100, 116, 139);
const NODE: Color = Color::rgb(37, 99, 235);
const LAST: Color = Color::rgb(185, 28, 28);
const ACCENT: Color = Color::rgb(13, 116, 144);
const PAPER: Color = Color::rgb(255, 255, 255);
const WASH: Color = Color::rgb(241, 245, 249);
const NODE_WASH: Color = Color::rgb(239, 246, 255);
const STOP_WASH: Color = Color::rgb(254, 242, 242);

/// Maximum columns drawn in one mountain figure.
const MAX_MOUNTAIN_COLUMNS: usize = 32;
/// Maximum samples drawn in one fundamental-sequence figure.
const MAX_EXPANSION_SAMPLES: u32 = 8;
/// Maximum steps drawn in one continuous-expansion figure.
const MAX_CONTINUOUS_STEPS: u32 = 6;

/// Figure families implemented by this build.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiagramKind {
    /// Mountain view of a BMS matrix: levels, parent references and the last
    /// column boundary.
    Mountain,
    /// Fundamental-sequence samples or a continuous expansion chain.
    Expansion,
}

impl DiagramKind {
    /// Parses a documented spelling.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().replace('_', "-").as_str() {
            "mountain" => Some(DiagramKind::Mountain),
            "expansion" => Some(DiagramKind::Expansion),
            _ => None,
        }
    }

    /// Canonical spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            DiagramKind::Mountain => "mountain",
            DiagramKind::Expansion => "expansion",
        }
    }
}

/// How an expansion figure reads its edges.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExpansionMode {
    /// Every child samples the same term at a different index.
    FundamentalSequence,
    /// Each result becomes the input of the next step.
    Continuous,
}

impl ExpansionMode {
    /// Parses a documented spelling.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().replace('_', "-").as_str() {
            "fundamental-sequence" | "samples" => Some(ExpansionMode::FundamentalSequence),
            "continuous" | "chain" => Some(ExpansionMode::Continuous),
            _ => None,
        }
    }

    /// Canonical spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            ExpansionMode::FundamentalSequence => "fundamental-sequence",
            ExpansionMode::Continuous => "continuous",
        }
    }
}

/// One figure request.
#[derive(Debug, Clone)]
pub struct DiagramRequest {
    /// Notation system of the input.
    pub system: SystemId,
    /// Surface text of the input.
    pub term: String,
    /// Requested figure family.
    pub kind: DiagramKind,
    /// Expansion reading; ignored by the mountain figure.
    pub mode: Option<ExpansionMode>,
    /// Requested sample or step count; ignored by the mountain figure.
    pub take: u32,
    /// Observation index used by a continuous expansion.
    pub index: u64,
    /// Work budget for expansion rules.
    pub budget: u64,
}

/// Inclusive range of observations actually drawn.
#[derive(Debug, Clone, Serialize)]
pub struct DiagramRange {
    /// First drawn observation.
    pub from: u64,
    /// Last drawn observation.
    pub to: u64,
    /// Number of drawn observations.
    pub count: u32,
}

/// Why a figure stopped before the requested range.
#[derive(Debug, Clone, Serialize)]
pub struct DiagramStop {
    /// Stable code, such as `rule/not-applicable` or `budget/exhausted`.
    pub code: String,
    /// Technical explanation.
    pub message: String,
    /// Observation index that could not be drawn.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub at_index: Option<u64>,
}

/// One expansion record behind an edge.
#[derive(Debug, Clone, Serialize)]
pub struct DiagramStep {
    /// Observation index used by the rule.
    pub index: u64,
    /// Input text of this step.
    pub from: String,
    /// Result text, when the rule expanded the input.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<String>,
    /// Rule that produced the result.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rule: Option<String>,
    /// `expanded`, `not-applicable` or `budget-exhausted`.
    pub status: &'static str,
}

/// Machine-readable description of one rendered figure.
#[derive(Debug, Clone, Serialize)]
pub struct DiagramSummary {
    /// Figure family.
    pub kind: &'static str,
    /// Expansion reading, when the figure is an expansion.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mode: Option<&'static str>,
    /// Notation system.
    pub system: String,
    /// Pinned ruleset, written `${system}@${version}`.
    pub ruleset: String,
    /// Surface text as supplied.
    pub input: String,
    /// Canonical text in the same system.
    pub normalized: String,
    /// Drawn nodes.
    pub nodes: usize,
    /// Drawn edges.
    pub edges: usize,
    /// Observations actually drawn.
    pub drawn: DiagramRange,
    /// Whether the requested range was cut to the figure limit.
    pub truncated: bool,
    /// Why the figure stopped early.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stop: Option<DiagramStop>,
    /// Rules used by the figure.
    pub rules: Vec<RuleReference>,
    /// Column entries, indexed by column, for a mountain figure.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub levels: Vec<u32>,
    /// Parent references, indexed by column, for a mountain figure.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub parents: Vec<Option<usize>>,
    /// Expansion records, when the figure is an expansion.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<DiagramStep>,
}

/// Rendered figure and its machine-readable summary.
#[derive(Debug, Clone, Serialize)]
pub struct DiagramReport {
    /// Deterministic SVG document.
    pub svg: String,
    /// Summary of what the figure draws.
    pub summary: DiagramSummary,
}

/// Renders one figure under the rules of the requested system.
pub fn build(request: &DiagramRequest) -> Result<DiagramReport> {
    match request.kind {
        DiagramKind::Mountain => mountain(request),
        DiagramKind::Expansion => expansion(request),
    }
}

/* ------------------------------------------------------------------------- */
/* Mountain                                                                  */
/* ------------------------------------------------------------------------- */

fn mountain(request: &DiagramRequest) -> Result<DiagramReport> {
    if request.system != SystemId::Bms {
        return Err(GogError::new(
            ErrorCode::DiagramUnsupported,
            format!(
                "no mountain rule is registered for `{}`; the mountain view requires the declared BM4 height-one subdomain",
                request.system.as_str()
            ),
        ));
    }

    let matrix = bms::parse(&request.term)?;
    let normalized = matrix.display();
    let mut levels: Vec<u32> = matrix.columns.iter().map(|column| column.first().copied().unwrap_or(0)).collect();
    let mut parents = matrix.parents();
    let total = levels.len();
    let truncated = total > MAX_MOUNTAIN_COLUMNS;
    levels.truncate(MAX_MOUNTAIN_COLUMNS);
    parents.truncate(MAX_MOUNTAIN_COLUMNS);
    let drawn = levels.len();

    let width = 760.0f64.max(128.0 + drawn.saturating_sub(1) as f64 * 84.0);
    let height = 440.0;
    let left = 68.0;
    let right = 28.0;
    let top = 100.0;
    let bottom = 150.0;
    let plot_width = width - left - right;
    let plot_height = height - top - bottom;
    let max_level = levels.iter().copied().max().unwrap_or(0).max(1);
    let step = plot_height / max_level as f64;

    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    scene.push(title("title", 32.0, 36.0, "Mountain view"));
    scene.push(label(
        "subtitle",
        32.0,
        58.0,
        format!("bms@1 · BM4 height-one · {normalized} · {drawn} columns"),
        12.0,
        MUTED,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    if truncated {
        scene.push(label(
            "truncated",
            width - 28.0,
            36.0,
            format!("truncated: {drawn} of {total} columns drawn"),
            10.0,
            LAST,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    if drawn == 0 {
        scene.push(label(
            "empty",
            left + plot_width / 2.0,
            top + plot_height / 2.0,
            "zero matrix: no columns to draw",
            13.0,
            MUTED,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }

    let grid_step = max_level.div_ceil(12).max(1);
    let mut level = 0u32;
    while level <= max_level {
        let y = top + plot_height - level as f64 * step;
        scene.push(line(
            &format!("grid-{level}"),
            Point::new(left - 8.0, y),
            Point::new(left + plot_width + 8.0, y),
            GRID,
            1.0,
            None,
            SemanticRole::Axis,
        ));
        scene.push(label(
            &format!("level-{level}"),
            left - 14.0,
            y + 4.0,
            level.to_string(),
            10.0,
            MUTED,
            TextAnchor::End,
            SemanticRole::Tick,
        ));
        if level > max_level - grid_step {
            break;
        }
        level += grid_step;
    }
    scene.push(label("level-axis", left - 14.0, top - 14.0, "level", 10.0, MUTED, TextAnchor::End, SemanticRole::Tick));

    let x_of = |index: usize| column_x(index, drawn, left, plot_width);
    let y_of = |index: usize| top + plot_height - levels[index] as f64 * step;

    if drawn > 1 {
        let boundary = x_of(drawn - 1) - 30.0;
        scene.push(line(
            "boundary-last",
            Point::new(boundary, top - 8.0),
            Point::new(boundary, top + plot_height + 8.0),
            ACCENT,
            1.2,
            Some([4.0, 4.0]),
            SemanticRole::Cluster,
        ));
        scene.push(label(
            "boundary-last-label",
            boundary - 5.0,
            top - 12.0,
            "last column boundary",
            9.0,
            ACCENT,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    for (index, parent) in parents.iter().enumerate().skip(1) {
        let Some(parent) = parent else {
            continue;
        };
        scene.push(line(
            &format!("edge-{index}"),
            Point::new(x_of(*parent), y_of(*parent)),
            Point::new(x_of(index), y_of(index)),
            EDGE,
            1.6,
            None,
            SemanticRole::Edge,
        ));
    }

    for index in 0..drawn {
        let is_last = index + 1 == drawn;
        let fill = if is_last { LAST } else { NODE };
        scene.push(
            SceneNode::new(NodeKind::Ellipse {
                center: Point::new(x_of(index), y_of(index)),
                radii: Size::new(12.0, 12.0),
                style: ShapeStyle::filled(fill),
            })
            .with_id(format!("column-{index}"))
            .with_role(SemanticRole::Node),
        );
        scene.push(label(
            &format!("column-{index}-value"),
            x_of(index),
            y_of(index) + 4.0,
            levels[index].to_string(),
            11.0,
            PAPER,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
        scene.push(label(
            &format!("column-{index}-name"),
            x_of(index),
            y_of(index) + 25.0,
            format!("c{index}"),
            10.0,
            INK,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
        let parent_text = parents[index].map_or_else(|| "p=—".to_string(), |parent| format!("p={parent}"));
        scene.push(label(
            &format!("column-{index}-parent"),
            x_of(index),
            y_of(index) + 38.0,
            parent_text,
            9.0,
            MUTED,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }

    legend(
        &mut scene,
        height,
        &[
            (
                LegendMark::Dot(NODE),
                "column: vertical position is its entry (level); height is not ordinal size or growth strength",
            ),
            (LegendMark::Line, "edge: parent = rightmost earlier column with a smaller entry"),
            (LegendMark::Dot(LAST), "red last column: the key boundary; each node shows its index c0..cn and its parent p=.."),
        ],
    );

    let stop = truncated.then(|| DiagramStop {
        code: "diagram/truncated".to_string(),
        message: format!("the matrix has {total} columns; the figure draws the first {drawn}"),
        at_index: Some(drawn as u64),
    });
    let edges = parents.iter().flatten().count();
    let summary = DiagramSummary {
        kind: "mountain",
        mode: None,
        system: SystemId::Bms.as_str().to_string(),
        ruleset: format!("{}@{}", SystemId::Bms.as_str(), SystemId::Bms.version()),
        input: request.term.clone(),
        normalized,
        nodes: drawn,
        edges,
        drawn: DiagramRange { from: 0, to: drawn.saturating_sub(1) as u64, count: drawn as u32 },
        truncated,
        stop,
        rules: vec![reasoning::reference("bms/syntax@1"), reasoning::reference("bms/fundamental-sequence@1")],
        levels,
        parents,
        steps: Vec::new(),
    };
    render(scene, summary)
}

/* ------------------------------------------------------------------------- */
/* Expansion                                                                 */
/* ------------------------------------------------------------------------- */

#[derive(Clone)]
enum SourceTerm {
    Nat(nat::NatTerm),
    Cnf(cnf::Cnf),
    Bms(bms::Matrix),
}

impl SourceTerm {
    fn display(&self) -> String {
        match self {
            SourceTerm::Nat(value) => value.display(),
            SourceTerm::Cnf(value) => value.display(),
            SourceTerm::Bms(value) => value.display(),
        }
    }
}

enum StepOutcome {
    Expanded { text: String, next: SourceTerm },
    Stop { code: String, message: String },
}

enum Sample {
    Term(String),
    Stop { label: String, detail: String },
}

enum ChainNode {
    Term(String),
    Stop { label: String, detail: String },
}

fn expansion(request: &DiagramRequest) -> Result<DiagramReport> {
    if request.take == 0 {
        return Err(GogError::new(ErrorCode::DiagramInvalidOption, "`take` must be at least 1"));
    }
    let mode = request.mode.unwrap_or(ExpansionMode::FundamentalSequence);
    let source = parse_source(request.system, &request.term)?;
    let normalized = source.display();
    let mut budget = Budget::new(request.budget);
    let mut trace = Vec::new();
    let rules = expansion_rules(request.system);
    let fs_rule = fundamental_sequence_rule(request.system);

    match mode {
        ExpansionMode::FundamentalSequence => {
            samples_figure(request, mode, source, normalized, &mut budget, &mut trace, rules, fs_rule)
        }
        ExpansionMode::Continuous => chain_figure(request, mode, source, normalized, &mut budget, &mut trace, rules, fs_rule),
    }
}

#[allow(clippy::too_many_arguments)]
fn samples_figure(
    request: &DiagramRequest,
    mode: ExpansionMode,
    source: SourceTerm,
    normalized: String,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
    rules: Vec<RuleReference>,
    fs_rule: &'static str,
) -> Result<DiagramReport> {
    let limit = request.take.min(MAX_EXPANSION_SAMPLES);
    let mut samples = Vec::new();
    let mut steps = Vec::new();
    let mut stop = None;
    for offset in 0..limit {
        let index = offset as u64;
        match expand_once(&source, index, budget, trace)? {
            StepOutcome::Expanded { text, .. } => {
                steps.push(DiagramStep {
                    index,
                    from: normalized.clone(),
                    result: Some(text.clone()),
                    rule: Some(fs_rule.to_string()),
                    status: "expanded",
                });
                samples.push(Sample::Term(text));
            }
            StepOutcome::Stop { code, message } => {
                steps.push(DiagramStep { index, from: normalized.clone(), result: None, rule: None, status: status_of(&code) });
                samples.push(Sample::Stop { label: outcome_label(&code).to_string(), detail: message.clone() });
                stop = Some(DiagramStop { code, message, at_index: Some(index) });
                break;
            }
        }
    }
    let truncated = stop.is_none() && request.take > limit;
    if truncated {
        stop = Some(DiagramStop {
            code: "diagram/truncated".to_string(),
            message: format!("the figure draws at most {MAX_EXPANSION_SAMPLES} samples; {} were requested", request.take),
            at_index: Some(limit as u64),
        });
    }

    let count = samples.len();
    let width = 760.0f64.max(96.0 + count as f64 * 150.0 + count.saturating_sub(1) as f64 * 28.0);
    let height = 470.0;
    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    scene.push(title("title", 32.0, 36.0, "Fundamental-sequence samples"));
    scene.push(label(
        "subtitle",
        32.0,
        58.0,
        format!("{} · {normalized} · indices 0..{} from the same term", ruleset(request.system), count.saturating_sub(1)),
        12.0,
        MUTED,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    if truncated {
        scene.push(label(
            "truncated",
            width - 32.0,
            36.0,
            format!("truncated: {count} of {} samples drawn", request.take),
            10.0,
            LAST,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let root_y = 118.0;
    let root_width = (text_width(&normalized, 13.0) + 32.0).clamp(120.0, 300.0);
    scene.push(box_node(
        "term-root",
        (width - root_width) / 2.0,
        root_y - 23.0,
        root_width,
        46.0,
        Some(WASH),
        Some(EDGE),
        None,
        10.0,
        SemanticRole::Node,
    ));
    scene.push(label(
        "term-root-text",
        width / 2.0,
        root_y + 5.0,
        normalized.clone(),
        13.0,
        INK,
        TextAnchor::Middle,
        SemanticRole::Label,
    ));
    scene.push(label(
        "term-root-note",
        width / 2.0,
        root_y - 36.0,
        "α (same input for every edge)",
        10.0,
        MUTED,
        TextAnchor::Middle,
        SemanticRole::Label,
    ));

    let child_y = 300.0;
    let box_width = ((width - 96.0 - (count as f64 - 1.0) * 24.0) / count as f64).clamp(90.0, 170.0);
    let first = 48.0 + box_width / 2.0;
    let last = width - 48.0 - box_width / 2.0;
    for (offset, sample) in samples.iter().enumerate() {
        let center = child_center(offset, count, first, last);
        let index = offset as u64;
        let top_y = match sample {
            Sample::Term(_) => child_y - 25.0,
            Sample::Stop { .. } => child_y - 30.0,
        };
        scene.push(line(
            &format!("edge-{index}"),
            Point::new(width / 2.0, root_y + 23.0),
            Point::new(center, top_y),
            EDGE,
            1.5,
            None,
            SemanticRole::Edge,
        ));
        let label_x = width / 2.0 + (center - width / 2.0) * 0.55;
        let label_y = root_y + 23.0 + (top_y - (root_y + 23.0)) * 0.55 + 4.0;
        edge_label(&mut scene, &format!("edge-{index}-label"), label_x, label_y, format!("[{index}]"));

        match sample {
            Sample::Term(text) => {
                scene.push(box_node(
                    &format!("sample-{index}"),
                    center - box_width / 2.0,
                    child_y - 25.0,
                    box_width,
                    50.0,
                    Some(NODE_WASH),
                    Some(NODE),
                    None,
                    10.0,
                    SemanticRole::Node,
                ));
                scene.push(label(
                    &format!("sample-{index}-text"),
                    center,
                    child_y + 4.0,
                    fit_text(text, box_width - 16.0, 12.0),
                    12.0,
                    INK,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
            }
            Sample::Stop { label: stop_label, detail } => {
                scene.push(box_node(
                    &format!("sample-{index}"),
                    center - box_width / 2.0,
                    child_y - 30.0,
                    box_width,
                    60.0,
                    Some(STOP_WASH),
                    Some(LAST),
                    Some([5.0, 4.0]),
                    10.0,
                    SemanticRole::Node,
                ));
                scene.push(label(
                    &format!("sample-{index}-stop"),
                    center,
                    child_y - 4.0,
                    stop_label.clone(),
                    12.0,
                    LAST,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
                scene.push(label(
                    &format!("sample-{index}-detail"),
                    center,
                    child_y + 14.0,
                    fit_text(detail, box_width - 16.0, 9.0),
                    9.0,
                    MUTED,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
            }
        }
        scene.push(label(
            &format!("sample-{index}-name"),
            center,
            child_y + 52.0,
            format!("α[{index}]"),
            10.0,
            MUTED,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }
    if truncated {
        scene.push(label(
            "truncated-note",
            width / 2.0,
            child_y + 76.0,
            format!("only {count} of {} requested samples are drawn; the summary reports truncated=true", request.take),
            10.0,
            LAST,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }

    legend(
        &mut scene,
        height,
        &[
            (LegendMark::Dot(NODE), "same α: each child is α[i] for a different index i; samples do not feed each other"),
            (LegendMark::Line, "edge label [i] = observation index used by the fundamental-sequence rule"),
            (
                LegendMark::Dot(LAST),
                "dashed red = rule not applicable or budget exhausted; a truncated range is marked on the figure",
            ),
        ],
    );

    let summary = DiagramSummary {
        kind: "expansion",
        mode: Some(mode.as_str()),
        system: request.system.as_str().to_string(),
        ruleset: ruleset(request.system),
        input: request.term.clone(),
        normalized,
        nodes: 1 + count,
        edges: count,
        drawn: DiagramRange { from: 0, to: count.saturating_sub(1) as u64, count: count as u32 },
        truncated,
        stop,
        rules,
        levels: Vec::new(),
        parents: Vec::new(),
        steps,
    };
    render(scene, summary)
}

#[allow(clippy::too_many_arguments)]
fn chain_figure(
    request: &DiagramRequest,
    mode: ExpansionMode,
    source: SourceTerm,
    normalized: String,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
    rules: Vec<RuleReference>,
    fs_rule: &'static str,
) -> Result<DiagramReport> {
    let limit = request.take.min(MAX_CONTINUOUS_STEPS);
    let mut chain = vec![ChainNode::Term(normalized.clone())];
    let mut steps = Vec::new();
    let mut stop = None;
    let mut current = source;
    for step in 0..limit {
        let from = current.display();
        match expand_once(&current, request.index, budget, trace)? {
            StepOutcome::Expanded { text, next } => {
                steps.push(DiagramStep {
                    index: request.index,
                    from,
                    result: Some(text.clone()),
                    rule: Some(fs_rule.to_string()),
                    status: "expanded",
                });
                chain.push(ChainNode::Term(text));
                current = next;
            }
            StepOutcome::Stop { code, message } => {
                steps.push(DiagramStep { index: request.index, from, result: None, rule: None, status: status_of(&code) });
                chain.push(ChainNode::Stop { label: outcome_label(&code).to_string(), detail: message.clone() });
                stop = Some(DiagramStop { code, message, at_index: Some(step as u64) });
                break;
            }
        }
    }
    let truncated = stop.is_none() && request.take > limit;
    if truncated {
        stop = Some(DiagramStop {
            code: "diagram/truncated".to_string(),
            message: format!("the figure draws at most {MAX_CONTINUOUS_STEPS} steps; {} were requested", request.take),
            at_index: Some(limit as u64),
        });
    }

    let count = chain.len();
    let width = 760.0f64.max(64.0 + count as f64 * 150.0 + count.saturating_sub(1) as f64 * 30.0);
    let height = 450.0;
    let mut scene = DisplayScene::new(Size::new(width, height));
    scene.push(background(width, height));
    scene.push(title("title", 32.0, 36.0, "Continuous expansion"));
    scene.push(label(
        "subtitle",
        32.0,
        58.0,
        format!("{} · {normalized} · index {} at every step", ruleset(request.system), request.index),
        12.0,
        MUTED,
        TextAnchor::Start,
        SemanticRole::Label,
    ));
    if truncated {
        scene.push(label(
            "truncated",
            width - 32.0,
            36.0,
            format!("truncated: {} of {} steps drawn", steps.len(), request.take),
            10.0,
            LAST,
            TextAnchor::End,
            SemanticRole::Label,
        ));
    }

    let row_y = 220.0;
    let box_width = ((width - 96.0 - (count as f64 - 1.0) * 30.0) / count as f64).clamp(90.0, 170.0);
    let first = 48.0 + box_width / 2.0;
    let last = width - 48.0 - box_width / 2.0;
    scene.push(label("input-note", first, row_y - 44.0, "input", 10.0, MUTED, TextAnchor::Middle, SemanticRole::Label));

    for (offset, node) in chain.iter().enumerate() {
        let center = child_center(offset, count, first, last);
        if offset > 0 {
            let previous = child_center(offset - 1, count, first, last);
            scene.push(line(
                &format!("edge-{offset}"),
                Point::new(previous + box_width / 2.0, row_y),
                Point::new(center - box_width / 2.0, row_y),
                EDGE,
                1.5,
                None,
                SemanticRole::Edge,
            ));
            edge_label(
                &mut scene,
                &format!("edge-{offset}-label"),
                (previous + center) / 2.0,
                row_y - 9.0,
                format!("[{}]", request.index),
            );
        }
        match node {
            ChainNode::Term(text) => {
                scene.push(box_node(
                    &format!("chain-{offset}"),
                    center - box_width / 2.0,
                    row_y - 23.0,
                    box_width,
                    46.0,
                    Some(NODE_WASH),
                    Some(NODE),
                    None,
                    10.0,
                    SemanticRole::Node,
                ));
                scene.push(label(
                    &format!("chain-{offset}-text"),
                    center,
                    row_y + 4.0,
                    fit_text(text, box_width - 16.0, 12.0),
                    12.0,
                    INK,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
            }
            ChainNode::Stop { label: stop_label, detail } => {
                scene.push(box_node(
                    &format!("chain-{offset}"),
                    center - box_width / 2.0,
                    row_y - 28.0,
                    box_width,
                    56.0,
                    Some(STOP_WASH),
                    Some(LAST),
                    Some([5.0, 4.0]),
                    10.0,
                    SemanticRole::Node,
                ));
                scene.push(label(
                    &format!("chain-{offset}-stop"),
                    center,
                    row_y - 4.0,
                    stop_label.clone(),
                    12.0,
                    LAST,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
                scene.push(label(
                    &format!("chain-{offset}-detail"),
                    center,
                    row_y + 13.0,
                    fit_text(detail, box_width - 16.0, 9.0),
                    9.0,
                    MUTED,
                    TextAnchor::Middle,
                    SemanticRole::Label,
                ));
            }
        }
        scene.push(label(
            &format!("chain-{offset}-name"),
            center,
            row_y + 46.0,
            if offset == 0 { "input".to_string() } else { format!("step {offset}") },
            9.0,
            MUTED,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }
    if truncated {
        scene.push(label(
            "truncated-note",
            width / 2.0,
            row_y + 86.0,
            format!("only {} of {} requested steps are drawn; the summary reports truncated=true", steps.len(), request.take),
            10.0,
            LAST,
            TextAnchor::Middle,
            SemanticRole::Label,
        ));
    }

    legend(
        &mut scene,
        height,
        &[
            (LegendMark::Line, "left to right: the result of each step becomes the input of the next step"),
            (LegendMark::Dot(EDGE), "edge label [i] = observation index used on that step; the summary lists every record"),
            (
                LegendMark::Dot(LAST),
                "dashed red = rule not applicable or budget exhausted; a truncated range is marked on the figure",
            ),
        ],
    );

    let drawn_steps = steps.len();
    let summary = DiagramSummary {
        kind: "expansion",
        mode: Some(mode.as_str()),
        system: request.system.as_str().to_string(),
        ruleset: ruleset(request.system),
        input: request.term.clone(),
        normalized,
        nodes: count,
        edges: count.saturating_sub(1),
        drawn: DiagramRange { from: 0, to: drawn_steps.saturating_sub(1) as u64, count: drawn_steps as u32 },
        truncated,
        stop,
        rules,
        levels: Vec::new(),
        parents: Vec::new(),
        steps,
    };
    render(scene, summary)
}

fn parse_source(system: SystemId, text: &str) -> Result<SourceTerm> {
    Ok(match system {
        SystemId::Nat => SourceTerm::Nat(nat::NatTerm::parse(text)?),
        SystemId::Cnf => SourceTerm::Cnf(cnf::parse(text)?),
        SystemId::Bms => SourceTerm::Bms(bms::parse(text)?),
    })
}

fn expand_once(term: &SourceTerm, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<StepOutcome> {
    let outcome = match term {
        SourceTerm::Nat(_) => {
            return Ok(StepOutcome::Stop {
                code: "rule/not-applicable".to_string(),
                message: "the `nat` system has no fundamental-sequence rule; finite integers are not limit terms".to_string(),
            });
        }
        SourceTerm::Cnf(value) => cnf::expand(value, index, budget, trace).map(|outcome| match outcome {
            cnf::FsOutcome::Expanded(next) => StepOutcome::Expanded { text: next.display(), next: SourceTerm::Cnf(next) },
            cnf::FsOutcome::NotApplicable(reason) => StepOutcome::Stop { code: reason.code, message: reason.message },
        }),
        SourceTerm::Bms(value) => bms::expand(value, index, budget, trace).map(|outcome| match outcome {
            bms::FsOutcome::Expanded(next) => StepOutcome::Expanded { text: next.display(), next: SourceTerm::Bms(next) },
            bms::FsOutcome::NotApplicable(reason) => StepOutcome::Stop { code: reason.code, message: reason.message },
        }),
    };
    match outcome {
        Ok(outcome) => Ok(outcome),
        Err(error) if error.code == ErrorCode::BudgetExhausted => {
            Ok(StepOutcome::Stop { code: error.code.as_str().to_string(), message: error.message })
        }
        Err(error) => Err(error),
    }
}

fn expansion_rules(system: SystemId) -> Vec<RuleReference> {
    let syntax = match system {
        SystemId::Nat => "nat/decimal@1",
        SystemId::Cnf => "cnf/syntax@1",
        SystemId::Bms => "bms/syntax@1",
    };
    let mut rules = vec![reasoning::reference(syntax)];
    if system != SystemId::Nat {
        rules.push(reasoning::reference(fundamental_sequence_rule(system)));
    }
    rules
}

fn fundamental_sequence_rule(system: SystemId) -> &'static str {
    match system {
        SystemId::Nat => "rule/not-applicable",
        SystemId::Cnf => "cnf/fundamental-sequence@1",
        SystemId::Bms => "bms/fundamental-sequence@1",
    }
}

fn status_of(code: &str) -> &'static str {
    if code == "budget/exhausted" { "budget-exhausted" } else { "not-applicable" }
}

fn outcome_label(code: &str) -> &'static str {
    if code == "budget/exhausted" { "budget exhausted" } else { "not applicable" }
}

fn ruleset(system: SystemId) -> String {
    format!("{}@{}", system.as_str(), system.version())
}

/* ------------------------------------------------------------------------- */
/* Scene helpers                                                             */
/* ------------------------------------------------------------------------- */

fn render(scene: DisplayScene, summary: DiagramSummary) -> Result<DiagramReport> {
    let svg =
        scene.to_svg().map_err(|error| GogError::new(ErrorCode::Internal, format!("scene serialization failed: {error}")))?;
    Ok(DiagramReport { svg, summary })
}

fn background(width: f64, height: f64) -> SceneNode {
    SceneNode::new(NodeKind::Rect { rect: Rect::new(0.0, 0.0, width, height), style: ShapeStyle::filled(PAPER) })
        .with_id("background")
        .with_role(SemanticRole::Background)
}

fn title(id: &str, x: f64, y: f64, content: &str) -> SceneNode {
    let mut node = label(id, x, y, content, 19.0, INK, TextAnchor::Start, SemanticRole::Title);
    if let NodeKind::Text { style, .. } = &mut node.kind {
        style.font_weight = Some(600);
    }
    node
}

#[allow(clippy::too_many_arguments)]
fn label(
    id: &str,
    x: f64,
    y: f64,
    content: impl Into<String>,
    size: f64,
    color: Color,
    anchor: TextAnchor,
    role: SemanticRole,
) -> SceneNode {
    SceneNode::new(NodeKind::Text {
        position: Point::new(x, y),
        text: content.into(),
        style: TextStyle {
            fill: Some(color),
            opacity: 1.0,
            font_family: Some(FONT_FAMILY.to_string()),
            font_size: size,
            font_weight: None,
            text_anchor: anchor,
        },
    })
    .with_id(id)
    .with_role(role)
}

fn line(id: &str, from: Point, to: Point, color: Color, width: f64, dash: Option<[f64; 2]>, role: SemanticRole) -> SceneNode {
    let mut style = ShapeStyle::stroked(color, width);
    style.dash = dash;
    SceneNode::new(NodeKind::Line { from, to, style }).with_id(id).with_role(role)
}

#[allow(clippy::too_many_arguments)]
fn box_node(
    id: &str,
    x: f64,
    y: f64,
    width: f64,
    height: f64,
    fill: Option<Color>,
    stroke: Option<Color>,
    dash: Option<[f64; 2]>,
    radius: f64,
    role: SemanticRole,
) -> SceneNode {
    let style =
        ShapeStyle { fill, stroke, stroke_width: if stroke.is_some() { 1.5 } else { 0.0 }, dash, ..ShapeStyle::default() };
    SceneNode::new(NodeKind::RoundedRect { rect: Rect::new(x, y, width, height), radius, style }).with_id(id).with_role(role)
}

fn edge_label(scene: &mut DisplayScene, id: &str, center_x: f64, baseline_y: f64, content: String) {
    let width = text_width(&content, 10.0) + 8.0;
    scene.push(box_node(
        &format!("{id}-bg"),
        center_x - width / 2.0,
        baseline_y - 10.0,
        width,
        14.0,
        Some(PAPER),
        None,
        None,
        3.0,
        SemanticRole::EdgeLabelBackdrop,
    ));
    scene.push(label(id, center_x, baseline_y, content, 10.0, ACCENT, TextAnchor::Middle, SemanticRole::EdgeLabel));
}

enum LegendMark {
    Dot(Color),
    Line,
}

fn legend(scene: &mut DisplayScene, height: f64, rows: &[(LegendMark, &str)]) {
    let first = height - 84.0;
    for (index, (mark, text)) in rows.iter().enumerate() {
        let y = first + index as f64 * 26.0;
        match mark {
            LegendMark::Dot(color) => {
                scene.push(
                    SceneNode::new(NodeKind::Ellipse {
                        center: Point::new(48.0, y - 4.0),
                        radii: Size::new(7.0, 7.0),
                        style: ShapeStyle::filled(*color),
                    })
                    .with_id(format!("legend-{index}-mark"))
                    .with_role(SemanticRole::Legend),
                );
            }
            LegendMark::Line => {
                scene.push(line(
                    &format!("legend-{index}-mark"),
                    Point::new(38.0, y - 4.0),
                    Point::new(58.0, y - 4.0),
                    EDGE,
                    1.6,
                    None,
                    SemanticRole::Legend,
                ));
            }
        }
        scene.push(label(
            &format!("legend-{index}-text"),
            68.0,
            y,
            *text,
            10.0,
            MUTED,
            TextAnchor::Start,
            SemanticRole::Legend,
        ));
    }
}

fn column_x(index: usize, count: usize, left: f64, width: f64) -> f64 {
    if count <= 1 { left + width / 2.0 } else { left + index as f64 * width / (count - 1) as f64 }
}

fn child_center(index: usize, count: usize, first: f64, last: f64) -> f64 {
    if count <= 1 { (first + last) / 2.0 } else { first + index as f64 * (last - first) / (count - 1) as f64 }
}

fn text_width(text: &str, size: f64) -> f64 {
    text.chars().map(|ch| if ch.is_ascii() { 0.56 } else { 0.92 }).sum::<f64>() * size
}

fn fit_text(text: &str, max_width: f64, size: f64) -> String {
    if text_width(text, size) <= max_width {
        return text.to_string();
    }
    let ellipsis = "…";
    let budget = (max_width - text_width(ellipsis, size)).max(0.0);
    let mut output = String::new();
    let mut used = 0.0;
    for ch in text.chars() {
        let width = text_width(&ch.to_string(), size);
        if used + width > budget {
            break;
        }
        output.push(ch);
        used += width;
    }
    output.push('…');
    output
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request(kind: DiagramKind, system: SystemId, term: &str) -> DiagramRequest {
        DiagramRequest { system, term: term.to_string(), kind, mode: None, take: 4, index: 0, budget: 8192 }
    }

    #[test]
    fn mountain_records_parents_and_draws_an_svg() {
        let report = build(&request(DiagramKind::Mountain, SystemId::Bms, "(0)(1)(2)(1)")).unwrap();
        assert_eq!(report.summary.parents, vec![None, Some(0), Some(1), Some(0)]);
        assert_eq!(report.summary.levels, vec![0, 1, 2, 1]);
        assert_eq!(report.summary.nodes, 4);
        assert_eq!(report.summary.edges, 3);
        assert!(report.svg.contains("column-3"));
        assert!(report.svg.starts_with("<svg"));
    }

    #[test]
    fn mountain_is_unsupported_outside_bms() {
        let error = build(&request(DiagramKind::Mountain, SystemId::Cnf, "omega^2")).unwrap_err();
        assert_eq!(error.code, ErrorCode::DiagramUnsupported);
    }

    #[test]
    fn samples_do_not_feed_each_other() {
        let report = build(&request(DiagramKind::Expansion, SystemId::Cnf, "ω^2")).unwrap();
        assert_eq!(report.summary.mode, Some("fundamental-sequence"));
        let results: Vec<_> = report.summary.steps.iter().map(|step| step.result.clone().unwrap()).collect();
        assert_eq!(results, vec!["ω", "ω·2", "ω·3", "ω·4"]);
        assert_eq!(report.summary.nodes, 5);
        assert_eq!(report.summary.drawn.count, 4);
    }

    #[test]
    fn continuous_chain_feeds_the_next_step_and_stops() {
        let mut request = request(DiagramKind::Expansion, SystemId::Cnf, "ω^2");
        request.mode = Some(ExpansionMode::Continuous);
        let report = build(&request).unwrap();
        assert_eq!(report.summary.mode, Some("continuous"));
        assert_eq!(report.summary.steps[0].result.as_deref(), Some("ω"));
        assert_eq!(report.summary.steps[1].result.as_deref(), Some("1"));
        assert_eq!(report.summary.steps[2].status, "not-applicable");
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "rule/not-applicable");
    }

    #[test]
    fn budget_exhaustion_becomes_a_stop_marker() {
        let mut request = request(DiagramKind::Expansion, SystemId::Cnf, "ω^2");
        request.budget = 0;
        let report = build(&request).unwrap();
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "budget/exhausted");
        assert_eq!(report.summary.steps[0].status, "budget-exhausted");
    }

    #[test]
    fn truncation_is_marked_on_the_figure() {
        let mut request = request(DiagramKind::Expansion, SystemId::Cnf, "ω^2");
        request.take = 20;
        let report = build(&request).unwrap();
        assert!(report.summary.truncated);
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "diagram/truncated");
        assert_eq!(report.summary.steps.len(), MAX_EXPANSION_SAMPLES as usize);
        assert!(report.svg.contains("truncated-note"));
    }

    #[test]
    fn a_rule_stop_before_the_limit_is_not_truncation() {
        let mut request = request(DiagramKind::Expansion, SystemId::Cnf, "ω");
        request.mode = Some(ExpansionMode::Continuous);
        request.take = 20;
        let report = build(&request).unwrap();
        assert!(!report.summary.truncated);
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "rule/not-applicable");
    }

    #[test]
    fn a_long_mountain_is_truncated_and_labelled() {
        let term: String = (0..=32).map(|value| format!("({value})")).collect();
        let report = build(&request(DiagramKind::Mountain, SystemId::Bms, &term)).unwrap();
        assert!(report.summary.truncated);
        assert_eq!(report.summary.nodes, MAX_MOUNTAIN_COLUMNS);
        assert!(report.svg.contains("truncated:"));
    }

    #[test]
    fn nat_expansion_is_drawn_as_not_applicable() {
        let report = build(&request(DiagramKind::Expansion, SystemId::Nat, "42")).unwrap();
        assert_eq!(report.summary.stop.as_ref().unwrap().code, "rule/not-applicable");
        assert_eq!(report.summary.rules.len(), 1);
    }
}
