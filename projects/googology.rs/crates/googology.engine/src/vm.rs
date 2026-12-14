//! One driver for state transitions.
//!
//! A program owns its state, instruction and one-step rule. The driver only
//! decides where the next state and the next instruction come from, commits a
//! state after a successful step and records the path. Sampling, continuous
//! execution and fixed-instruction reduction differ in those two choices only.

use serde::Serialize;

use googology_types::{
    budget::{Budget, BudgetReport},
    error::{ErrorCode, Result},
    reasoning::{Reason, ReasoningStep},
};

/// A state that can be written back into its notation.
pub trait State: Clone {
    /// Canonical text of this state.
    fn render(&self) -> String;
}

/// One instruction of a program.
pub trait Instruction {
    /// Canonical text of this instruction.
    fn render(&self) -> String;
}

impl Instruction for u64 {
    fn render(&self) -> String {
        self.to_string()
    }
}

impl Instruction for () {
    fn render(&self) -> String {
        "step".to_string()
    }
}

/// Result of one program step.
pub enum Outcome<S, E> {
    /// The rule produced the next state and its structured event.
    Advanced {
        /// State after the step.
        next: S,
        /// Structured record of the step.
        event: E,
    },
    /// The rule confirms that no further step exists.
    Halted,
    /// The rule does not apply to this state and instruction.
    NotApplicable(Reason),
}

/// Budget and derivation record shared by every attempt of one request.
pub struct Context<'a> {
    budget: &'a mut Budget,
    reasoning: &'a mut Vec<ReasoningStep>,
    cancelled: bool,
}

impl<'a> Context<'a> {
    /// Creates a context over one request budget and derivation record.
    pub fn new(budget: &'a mut Budget, reasoning: &'a mut Vec<ReasoningStep>) -> Self {
        Self { budget, reasoning, cancelled: false }
    }

    /// Borrows the budget and the derivation record together.
    pub fn work(&mut self) -> (&mut Budget, &mut Vec<ReasoningStep>) {
        (self.budget, self.reasoning)
    }

    /// Charges work against the shared budget.
    pub fn charge(&mut self, units: u64) -> Result<()> {
        self.budget.spend(units)
    }

    /// Appends one derivation step produced by a program.
    pub fn trace(&mut self, step: ReasoningStep) {
        self.reasoning.push(step);
    }

    /// Whether the caller asked the driver to stop before the next attempt.
    pub fn cancelled(&self) -> bool {
        self.cancelled
    }

    /// Marks the request as cancelled.
    pub fn cancel(&mut self) {
        self.cancelled = true;
    }
}

/// A static program over one state type.
pub trait Program {
    /// Native state.
    type State: State;
    /// One instruction.
    type Input: Instruction;
    /// Structured event of a successful step.
    type Event: Serialize;

    /// Rule id of the step this program performs on `state`.
    fn rule(&self, state: &Self::State) -> &'static str;

    /// Performs one step.
    fn exec(&self, state: &Self::State, input: &Self::Input, cx: &mut Context<'_>)
    -> Result<Outcome<Self::State, Self::Event>>;
}

/// Where the next state and instruction come from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// Every attempt starts from the source state.
    Sample,
    /// A successful attempt becomes the state of the next attempt.
    Run,
}

/// One committed step of a driven path.
#[derive(Debug, Clone, Serialize)]
pub struct Edge {
    /// Zero-based position in the request.
    pub offset: usize,
    /// Instruction text as supplied.
    pub input: String,
    /// State before the step.
    pub from: String,
    /// State after the step.
    pub to: String,
    /// Rule that produced this step.
    pub rule: String,
    /// Structured event emitted by the step.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub event: Option<serde_json::Value>,
}

/// Outcome of one driven request.
#[derive(Debug, Clone, Serialize)]
pub struct Report {
    /// `completed`, `halted`, `not-applicable`, `budget-exhausted` or `cancelled`.
    pub status: &'static str,
    /// Source state text.
    pub source: String,
    /// State after the last committed step.
    pub current: String,
    /// Number of committed steps.
    pub advanced: usize,
    /// Position of the first attempt that did not commit.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub offset: Option<usize>,
    /// Committed steps.
    pub steps: Vec<Edge>,
    /// Rule ids used by committed steps, in first-use order.
    pub rules: Vec<String>,
    /// Budget snapshot.
    pub budget: BudgetReport,
    /// Present when the request stopped before consuming every instruction.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// Drives one program over a list of instructions.
///
/// Attempts are charged one unit before execution. Only a successful step
/// commits a state and an edge. Exhausting the input list completes the
/// request even when the list is empty.
pub fn drive<P: Program>(
    program: &P,
    source: &P::State,
    inputs: &[P::Input],
    mode: Mode,
    budget_limit: u64,
    output_limit: usize,
) -> Result<Report> {
    let mut budget = Budget::new(budget_limit);
    let mut reasoning = Vec::new();
    let mut cx = Context::new(&mut budget, &mut reasoning);
    let source_text = source.render();
    let mut current = source.clone();
    let mut steps: Vec<Edge> = Vec::new();
    let mut rules: Vec<String> = Vec::new();
    let mut status = "completed";
    let mut offset = None;
    let mut reason = None;

    for (position, input) in inputs.iter().enumerate() {
        if cx.cancelled() {
            status = "cancelled";
            offset = Some(position);
            reason = Some(Reason::new("operation/aborted", "the request was cancelled before the next attempt"));
            break;
        }
        if steps.len() >= output_limit {
            status = "resource-limit";
            offset = Some(position);
            reason = Some(Reason::new(
                "resource/output-limit",
                format!("the request would record more than {output_limit} steps"),
            ));
            break;
        }
        if let Err(error) = cx.charge(1) {
            status = "budget-exhausted";
            offset = Some(position);
            reason = Some(Reason::from_error(&error));
            break;
        }
        if mode == Mode::Sample {
            current = source.clone();
        }
        let from = current.render();
        match program.exec(&current, input, &mut cx) {
            Ok(Outcome::Advanced { next, event }) => {
                let to = next.render();
                let rule = program.rule(&current).to_string();
                if !rules.contains(&rule) {
                    rules.push(rule.clone());
                }
                let event = serde_json::to_value(&event).ok();
                steps.push(Edge { offset: position, input: input.render(), from, to, rule, event });
                if mode == Mode::Run {
                    current = next;
                }
            }
            Ok(Outcome::Halted) => {
                status = "halted";
                offset = Some(position);
                reason = Some(Reason::new("rule/halted", "the rule confirms that no further step exists"));
                break;
            }
            Ok(Outcome::NotApplicable(detail)) => {
                status = "not-applicable";
                offset = Some(position);
                reason = Some(detail);
                break;
            }
            Err(error) if error.code == ErrorCode::BudgetExhausted => {
                status = "budget-exhausted";
                offset = Some(position);
                reason = Some(Reason::from_error(&error));
                break;
            }
            Err(error) => return Err(error),
        }
    }

    Ok(Report {
        status,
        source: source_text,
        current: current.render(),
        advanced: steps.len(),
        offset,
        steps,
        rules,
        budget: budget.report(),
        reason,
    })
}

/// Drives a program with one repeated instruction `count` times.
pub fn reduce<P: Program>(
    program: &P,
    source: &P::State,
    input: P::Input,
    count: usize,
    budget_limit: u64,
    output_limit: usize,
) -> Result<Report>
where
    P::Input: Clone,
{
    let inputs = vec![input; count.min(output_limit.saturating_add(1))];
    drive(program, source, &inputs, Mode::Run, budget_limit, output_limit)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Debug)]
    struct Counter(u64);

    impl State for Counter {
        fn render(&self) -> String {
            self.0.to_string()
        }
    }

    struct Decrement;

    impl Program for Decrement {
        type State = Counter;
        type Input = u64;
        type Event = ();

        fn rule(&self, _state: &Self::State) -> &'static str {
            "test/decrement@1"
        }

        fn exec(&self, state: &Self::State, input: &Self::Input, cx: &mut Context<'_>) -> Result<Outcome<Self::State, ()>> {
            if state.0 == 0 {
                return Ok(Outcome::Halted);
            }
            if *input == 0 {
                return Ok(Outcome::NotApplicable(Reason::new("test/zero", "zero does not decrement")));
            }
            cx.charge(1)?;
            Ok(Outcome::Advanced { next: Counter(state.0 - 1), event: () })
        }
    }

    #[test]
    fn run_commits_only_successful_steps() {
        let report = drive(&Decrement, &Counter(3), &[1, 1, 0, 1], Mode::Run, 100, 16).unwrap();
        assert_eq!(report.status, "not-applicable");
        assert_eq!(report.advanced, 2);
        assert_eq!(report.offset, Some(2));
        assert_eq!(report.current, "1");
        assert_eq!(report.steps.len(), 2);
    }

    #[test]
    fn sample_restarts_from_the_source() {
        let report = drive(&Decrement, &Counter(3), &[1, 1], Mode::Sample, 100, 16).unwrap();
        assert_eq!(report.status, "completed");
        assert_eq!(report.current, "3");
        assert_eq!(report.steps[0].to, "2");
        assert_eq!(report.steps[1].to, "2");
    }

    #[test]
    fn an_empty_plan_completes() {
        let report = drive(&Decrement, &Counter(3), &[], Mode::Run, 100, 16).unwrap();
        assert_eq!(report.status, "completed");
        assert_eq!(report.current, "3");
        assert_eq!(report.budget.used, 0);
    }

    #[test]
    fn a_zero_budget_commits_nothing() {
        let report = drive(&Decrement, &Counter(3), &[1], Mode::Run, 0, 16).unwrap();
        assert_eq!(report.status, "budget-exhausted");
        assert_eq!(report.advanced, 0);
        assert_eq!(report.offset, Some(0));
    }

    #[test]
    fn halting_is_observed_only_when_the_next_attempt_runs() {
        let report = drive(&Decrement, &Counter(1), &[1, 1], Mode::Run, 100, 16).unwrap();
        assert_eq!(report.status, "halted");
        assert_eq!(report.advanced, 1);
        assert_eq!(report.offset, Some(1));
        assert_eq!(report.current, "0");
    }

    #[test]
    fn reduce_caps_its_plan_at_the_output_limit() {
        let report = reduce(&Decrement, &Counter(1_000_000), 1, 1_000_000, 1_000_000, 10).unwrap();
        assert_eq!(report.status, "resource-limit");
        assert_eq!(report.advanced, 10);
        assert_eq!(report.offset, Some(10));
    }
}
