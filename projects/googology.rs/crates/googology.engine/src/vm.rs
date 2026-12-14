//! 状态转移的单一驱动器。
//!
//! 程序拥有自己的状态、指令与单步规则。驱动器只
//! 决定下一个状态与下一条指令从何而来，在一次成功
//! 的步之后提交状态并记录路径。取样、连续
//! 执行与固定指令归约仅在这两处选择上不同。

use serde::Serialize;

use googology_types::{
    budget::{Budget, BudgetReport},
    error::{ErrorCode, Result},
    reasoning::{Reason, ReasoningStep},
};

/// 可以写回其记法的状态。
pub trait State: Clone {
    /// 该状态的规范文本。
    fn render(&self) -> String;
}

/// 程序的一条指令。
pub trait Instruction {
    /// 该指令的规范文本。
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

/// 程序单步的结果。
pub enum Outcome<S, E> {
    /// 规则产生了下一个状态及其结构化事件。
    Advanced {
        /// 该步之后的状态。
        next: S,
        /// 该步的结构化记录。
        event: E,
    },
    /// 规则确认不存在进一步的步。
    Halted,
    /// 规则不适用于该状态与指令。
    NotApplicable(Reason),
}

/// 一次请求的每次尝试共享的预算与推导记录。
pub struct Context<'a> {
    budget: &'a mut Budget,
    reasoning: &'a mut Vec<ReasoningStep>,
    cancelled: bool,
}

impl<'a> Context<'a> {
    /// 在一次请求的预算与推导记录之上创建上下文。
    pub fn new(budget: &'a mut Budget, reasoning: &'a mut Vec<ReasoningStep>) -> Self {
        Self { budget, reasoning, cancelled: false }
    }

    /// 同时借用预算与推导记录。
    pub fn work(&mut self) -> (&mut Budget, &mut Vec<ReasoningStep>) {
        (self.budget, self.reasoning)
    }

    /// 向共享预算记账工作量。
    pub fn charge(&mut self, units: u64) -> Result<()> {
        self.budget.spend(units)
    }

    /// 追加程序产生的一条推导步。
    pub fn trace(&mut self, step: ReasoningStep) {
        self.reasoning.push(step);
    }

    /// 调用方是否要求驱动器在下次尝试之前停止。
    pub fn cancelled(&self) -> bool {
        self.cancelled
    }

    /// 将该请求标记为已取消。
    pub fn cancel(&mut self) {
        self.cancelled = true;
    }
}

/// 针对一种状态类型的静态程序。
pub trait Program {
    /// 原生状态。
    type State: State;
    /// 一条指令。
    type Input: Instruction;
    /// 一次成功步的结构化事件。
    type Event: Serialize;

    /// 该程序对 `state` 执行的步所属的规则 id。
    fn rule(&self, state: &Self::State) -> &'static str;

    /// 执行一步。
    fn exec(&self, state: &Self::State, input: &Self::Input, cx: &mut Context<'_>)
    -> Result<Outcome<Self::State, Self::Event>>;
}

/// 下一个状态与下一条指令的来源。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// 每次尝试都从源状态开始。
    Sample,
    /// 一次成功的尝试成为下次尝试的状态。
    Run,
}

/// 被驱动路径中一条已提交的步。
#[derive(Debug, Clone, Serialize)]
pub struct Edge {
    /// 在请求中从零开始的位置。
    pub offset: usize,
    /// 按提供原样保存的指令文本。
    pub input: String,
    /// 该步之前的状态。
    pub from: String,
    /// 该步之后的状态。
    pub to: String,
    /// 产生该步的规则。
    pub rule: String,
    /// 该步发出的结构化事件。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub event: Option<serde_json::Value>,
}

/// 一次被驱动请求的结果。
#[derive(Debug, Clone, Serialize)]
pub struct Report {
    /// `completed`、`halted`、`not-applicable`、`budget-exhausted` 或 `cancelled`。
    pub status: &'static str,
    /// 源状态文本。
    pub source: String,
    /// 最后一条已提交步之后的状态。
    pub current: String,
    /// 已提交步的数量。
    pub advanced: usize,
    /// 第一个未提交的尝试的位置。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub offset: Option<usize>,
    /// 已提交的步。
    pub steps: Vec<Edge>,
    /// 已提交步使用的规则 id，按首次使用顺序排列。
    pub rules: Vec<String>,
    /// 预算快照。
    pub budget: BudgetReport,
    /// 当请求在消耗完所有指令之前停止时存在。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// 在一个指令列表上驱动一个程序。
///
/// 每次尝试在执行前记入一个单位。只有成功的步
/// 才提交状态与边。耗尽输入列表也会完成
/// 请求，即使该列表为空。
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

/// 用一条重复指令把程序驱动 `count` 次。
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
