/**
 * Public API of `@wae/gog`.
 *
 * Use `new Gog()` for a session, or the named `compare`, `rank`, `fs` and
 * `convert` functions for orthogonal calls.
 */

export { FsObservation, Gog, isSystemId, parseOperand } from './engine.js';
export type { KindOptions } from './engine.js';
export { GogError, NotImplementedError, errorCodes, isGogError } from './errors.js';
export type { GogErrorCode, GogErrorOptions } from './errors.js';
export * as service from './service.js';
export type {
    Bound,
    BridgeInfo,
    BridgeReference,
    CompareReport,
    ComparisonKind,
    ConvertReport,
    FsOptions,
    FsReport,
    ObserveOptions,
    Operand,
    OperandReport,
    RankReport,
    Reason,
    ReasoningStep,
    RuleInfo,
    RuleReference,
    SystemId,
    SystemInfo,
} from './types.js';
