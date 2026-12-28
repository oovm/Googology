/**
 * Operations that accept an already parsed term.
 *
 * This entry never exports a notation reader and never guesses a system from
 * text. Every mathematical step still runs in the native core.
 */

import {
    GoodsteinTerm,
    HydraTerm,
    convertTerm,
    rankTerm,
    compareTerms,
    parseDerivationTraceRecord,
    parseExpansionTraceRecord,
    parseSamplingRecord,
    replayRunRecord,
    runPlan,
    toDerivationTraceRecord,
    toExpansionTraceRecord,
    toRunRecord,
    toSamplingRecord,
} from './terms.js';
import type {
    AnyTerm,
    BmsExpansionRecord,
    BlockExpansionRecord,
    ConversionResult,
    DerivationTraceRecord,
    ExpansionStepRecord,
    ExpansionTraceRecord,
    FundamentalSequence,
    OrdinalTerm,
    RankResult,
    RunPlan,
    RunRecord,
    RunReplay,
    RunResult,
    RunPlanRecord,
    RunStepRecord,
    SamplingEntryRecord,
    SamplingRecord,
    SamplingStopRecord,
    YExpansionRecord,
} from './terms.js';
import type { FundamentalSequenceOptions } from './types.js';
import { bridges, fgh, hardy, resumeGrowth, rules, sgh } from './systems.js';

export { compareTerms as compare, rankTerm as rank, convertTerm as convert };
export { bridges, fgh, hardy, resumeGrowth, rules, sgh };
export { replayRunRecord, toRunRecord };
export { parseDerivationTraceRecord, parseExpansionTraceRecord, toDerivationTraceRecord, toExpansionTraceRecord };
export { parseSamplingRecord, toSamplingRecord };
export type {
    BmsExpansionRecord,
    BlockExpansionRecord,
    DerivationTraceRecord,
    ExpansionStepRecord,
    ExpansionTraceRecord,
    RunPlanRecord,
    RunRecord,
    RunReplay,
    RunStepRecord,
    SamplingEntryRecord,
    SamplingRecord,
    SamplingStopRecord,
    YExpansionRecord,
};

/** Returns the fundamental sequence of a term that supports expansion. */
export function fundamentalSequence<T extends OrdinalTerm>(
    source: T,
    options: FundamentalSequenceOptions = {},
): FundamentalSequence<T> {
    return source.fundamentalSequence(options) as unknown as FundamentalSequence<T>;
}

/** Runs one Goodstein step or one hydra chop step. */
export function step(source: GoodsteinTerm): GoodsteinTerm | null;
export function step(source: HydraTerm, copies: bigint): HydraTerm | null;
export function step(source: AnyTerm, copies?: bigint): AnyTerm | null {
    if (source instanceof GoodsteinTerm) {
        return source.step();
    }
    if (source instanceof HydraTerm) {
        if (copies === undefined) {
            throw new TypeError('a hydra chop requires an explicit copy count');
        }
        return source.step(copies);
    }
    throw new TypeError(`the \`${source.system}\` system has no step action`);
}

/** Drives a plan continuously from one parsed term. */
export function run(
    source: OrdinalTerm,
    plan: { readonly op: 'fs'; readonly indices: readonly bigint[] },
    options?: { readonly budget?: number; readonly signal?: AbortSignal },
): RunResult;
export function run(
    source: GoodsteinTerm,
    plan: { readonly op: 'step'; readonly count: number },
    options?: { readonly budget?: number; readonly signal?: AbortSignal },
): RunResult;
export function run(
    source: HydraTerm,
    plan: { readonly op: 'chop'; readonly copies: readonly bigint[] },
    options?: { readonly budget?: number; readonly signal?: AbortSignal },
): RunResult;
export function run(
    source: AnyTerm,
    plan: RunPlan,
    options: { readonly budget?: number; readonly signal?: AbortSignal } = {},
): RunResult {
    return runPlan(source, plan, options);
}

export type {
    AnyTerm,
    ConversionResult,
    ConversionStep,
    FundamentalSequence,
    OrdinalTerm,
    RankResult,
    RankReading,
    RunPlan,
    RunResult,
    RunStatus,
    RunStep,
    Scale,
} from './terms.js';
export type {
    Basis,
    CompareOptions,
    CompareResult,
    ComparisonKind,
    GrowthFrame,
    GrowthOptions,
    GrowthResult,
    GrowthState,
    Hierarchy,
    Order,
    Reason,
    RuleReference,
} from './types.js';
export { GoogologyError, NotImplementedError, errorCodes, isGoogologyError } from './errors.js';
export type { GoogologyErrorCode, GoogologyErrorOptions, GoogologyErrorParams } from './errors.js';
