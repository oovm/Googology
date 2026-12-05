/**
 * Public API of `@sxo/googology`.
 *
 * `new Googology()` owns the session. `parse` produces immutable `Term`
 * values, and the Rust core remains the only place where mathematical rules
 * live.
 */

export { Googology } from './engine.js';
export { GoogologyError, NotImplementedError, errorCodes, isGoogologyError } from './errors.js';
export type { GoogologyErrorCode, GoogologyErrorOptions, GoogologyErrorParams } from './errors.js';
export type {
    BridgeInfo,
    BridgeReference,
    BudgetReport,
    CompareOptions,
    CompareResult,
    ComparisonKind,
    ConvertOptions,
    ConvertResult,
    DiagramKind,
    DiagramOptions,
    DiagramRange,
    DiagramResult,
    DiagramStep,
    DiagramStop,
    DiagramSummary,
    ExpansionMode,
    FundamentalOptions,
    FundamentalResult,
    GoogologyOptions,
    Order,
    ParseOptions,
    RankBound,
    RankOptions,
    RankResult,
    RankScale,
    Reason,
    ReasoningStep,
    RuleInfo,
    RuleReference,
    SequenceItem,
    SequenceOptions,
    SystemId,
    SystemInfo,
    Term,
} from './types.js';
