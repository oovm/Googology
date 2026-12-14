/**
 * Public API of `@sxo/googology`.
 *
 * Importing a system selects it: `cnf.parse` returns a `CnfTerm`, `bms.parse`
 * returns a `BmsTerm`. Same-system methods are typed; `compare` is the generic
 * cross-system entry. Every mathematical rule lives in the Rust core.
 */

export {
    bms,
    bocf,
    bridges,
    cnf,
    compare,
    fgh,
    goodstein,
    hardy,
    hydra,
    isSystemId,
    mocf,
    nat,
    pss,
    rules,
    sgh,
    systems,
    veblen,
    version,
} from './systems.js';
export {
    BmsTerm,
    BocfTerm,
    CnfTerm,
    DEFAULT_BUDGET,
    ExpansionTrace,
    GoodsteinTerm,
    HydraTerm,
    MocfTerm,
    NatTerm,
    PssTerm,
    VeblenTerm,
    isTerm,
    termFromRecord,
} from './terms.js';
export type {
    AnyTerm,
    BmsExpansion,
    DerivationOptions,
    DerivationStep,
    DerivationTrace,
    ExpansionStep,
    FundamentalSequence,
    OrdinalTerm,
    ReductionTrace,
    SampleEntry,
    SampleStop,
    Sampling,
    SamplingOptions,
    TermRecord,
} from './terms.js';
export { GoogologyError, NotImplementedError, errorCodes, isGoogologyError } from './errors.js';
export type { GoogologyErrorCode, GoogologyErrorOptions, GoogologyErrorParams } from './errors.js';
export type {
    BridgeInfo,
    BridgeReference,
    BudgetReport,
    CompareOptions,
    CompareResult,
    ComparisonKind,
    DiagramKind,
    DiagramRange,
    DiagramResult,
    DiagramStep,
    DiagramStop,
    DiagramSummary,
    ExpansionMode,
    Figure,
    FundamentalAtOptions,
    FundamentalSequenceOptions,
    GrowthOptions,
    GrowthResult,
    Hierarchy,
    Order,
    ParseAttempt,
    ParseOptions,
    Reason,
    ReasoningStep,
    ReductionOptions,
    RuleInfo,
    RuleReference,
    SequenceTakeOptions,
    SystemId,
    SystemInfo,
} from './types.js';
