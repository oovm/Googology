/**
 * Immutable, system-qualified terms and the operations each system supports.
 *
 * A term knows its system at the type level: `cnf.compare` accepts only
 * `CnfTerm`, so mixing systems is a compile error. Every mathematical step
 * still runs in the native core.
 */

import { GoogologyError, throwIfAborted } from './errors.js';
import * as service from './service.js';
import type {
    FundamentalAtOptions,
    FundamentalSequenceOptions,
    ReductionOptions,
    SequenceTakeOptions,
    SystemId,
    WireBmsExpansion,
    WireFsReport,
} from './types.js';

/** Default work budget of one sampling operation. */
export const DEFAULT_BUDGET = 8192;

/** Serializable form of a term. */
export interface TermRecord {
    readonly system: SystemId;
    readonly ruleset: string;
    readonly text: string;
}

/** One fundamental-sequence sample derived from a recorded step. */
export interface ExpansionStep {
    readonly index: bigint;
    readonly from: string;
    readonly result?: string;
    readonly rule?: string;
    readonly status: 'expanded' | 'not-applicable' | 'budget-exhausted';
}

/** One observable step of a deterministic derivation. */
export interface DerivationStep {
    /** One-based step number. */
    readonly index: number;
    /** The term after the step. */
    readonly text: string;
    readonly ordinalBefore?: string;
    readonly ordinalAfter?: string;
}

/** A bounded deterministic derivation run. */
export interface DerivationTrace {
    readonly system: SystemId;
    readonly start: string;
    readonly steps: readonly DerivationStep[];
    readonly finished: boolean;
    readonly reason: 'finished' | 'step-limit' | 'not-applicable';
}

/** Options for a bounded derivation run. */
export interface DerivationOptions {
    /** Maximum number of steps. Defaults to 100 and is capped at 10000. */
    readonly maxSteps?: number;
}

/** Data a reduction figure needs. A plain object with these fields is accepted. */
export interface ReductionTrace {
    readonly system: SystemId;
    readonly ruleset: string;
    readonly source: string;
    readonly steps: readonly ExpansionStep[];
}

/** A recorded continuous expansion; iterable over its steps. */
export class ExpansionTrace implements ReductionTrace {
    constructor(
        readonly system: SystemId,
        readonly ruleset: string,
        readonly source: string,
        readonly steps: readonly ExpansionStep[],
    ) {
        Object.freeze(this);
    }

    *[Symbol.iterator](): Iterator<ExpansionStep> {
        yield* this.steps;
    }

    /** Multi-line TeX derivation of every recorded step. */
    toTex(): string {
        return alignedTex(
            this.steps.map((step) => {
                const left = `\\left(${texOf(this.system, step.from)}\\right)[${step.index}]`;
                if (step.status === 'expanded' && step.result !== undefined) {
                    return `${left} &= ${texOf(this.system, step.result)}`;
                }
                return `${left} &= \\text{${step.status === 'budget-exhausted' ? 'budget exhausted' : 'not applicable'}}`;
            }),
        );
    }
}

/** The BM4 split behind one expansion. */
export interface BmsExpansion {
    readonly parent: number;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    readonly copies: number;
    readonly added: readonly string[];
    readonly result: string;
}

/** Why a sampling stopped before reaching the requested count. */
export interface SampleStop {
    readonly code: string;
    readonly message: string;
    readonly atIndex?: bigint;
}

/** One recorded sample: original term, actual index and pinned rule version. */
export interface SampleEntry<T extends OrdinalTerm> {
    readonly index: bigint;
    readonly term: T;
    readonly ruleset: string;
    readonly rule?: string;
    readonly bms?: BmsExpansion;
}

/** A finite sample record with its source and truncation state. */
export interface Sampling<T extends OrdinalTerm> {
    readonly source: T;
    readonly ruleset: string;
    readonly entries: readonly SampleEntry<T>[];
    readonly truncated: boolean;
    readonly stop?: SampleStop;
    /** Multi-line TeX for every recorded sample and any stop. */
    toTex(): string;
}

/** Options accepted by `sample`. */
export interface SamplingOptions {
    /** Samples to attempt. Defaults to 4. */
    readonly take?: number;
    /** Total sampling budget across the record. */
    readonly budget?: number;
    readonly signal?: AbortSignal;
}

/** Lazy fundamental-sequence view of one term. */
export interface FundamentalSequence<T extends OrdinalTerm> {
    /** Term every sample starts from. */
    readonly source: T;
    /** Pinned ruleset of the samples. */
    readonly ruleset: string;
    /** Takes one sample by index; `0n` is the first sample. */
    at(index: bigint, options?: FundamentalAtOptions): T;
    /** Takes the first `count` samples as a normal array. */
    take(count: number, options?: SequenceTakeOptions): readonly T[];
    /** Records samples with indices, rule version, BM4 split and stop state. */
    sample(options?: SamplingOptions): Sampling<T>;
    /** Records a continuous expansion: each result feeds the next step. */
    reduction(options?: ReductionOptions): ExpansionTrace;
    [Symbol.iterator](): Iterator<T>;
}

/** Base shape shared by every parsed term. */
abstract class TermBase<S extends SystemId> {
    protected constructor(
        readonly system: S,
        readonly ruleset: string,
        readonly text: string,
    ) {
        Object.freeze(this);
    }

    toString(): string {
        return this.text;
    }

    /** TeX fragment without `$...$` or `\\[...\\]`. */
    toTex(): string {
        return texOf(this.system, this.text);
    }

    toJSON(): TermRecord {
        return { system: this.system, ruleset: this.ruleset, text: this.text };
    }
}

/** A parsed finite integer. */
export class NatTerm extends TermBase<'nat'> {
    constructor(ruleset: string, text: string) {
        super('nat', ruleset, text);
    }
}

/** A parsed Cantor normal form below epsilon-zero. */
export class CnfTerm extends TermBase<'cnf'> {
    constructor(ruleset: string, text: string) {
        super('cnf', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<CnfTerm> {
        return new SequenceImpl(this, (ruleset, text) => new CnfTerm(ruleset, text), options);
    }

    /** Continuous expansion starting from this term. */
    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this, options);
    }
}

/** A parsed BM4 height-one standard form. */
export class BmsTerm extends TermBase<'bms'> {
    constructor(ruleset: string, text: string) {
        super('bms', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<BmsTerm> {
        return new SequenceImpl(this, (ruleset, text) => new BmsTerm(ruleset, text), options);
    }

    /** Continuous expansion starting from this term. */
    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this, options);
    }
}

/** A parsed binary Veblen normal form. */
export class VeblenTerm extends TermBase<'veblen'> {
    constructor(ruleset: string, text: string) {
        super('veblen', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<VeblenTerm> {
        return new SequenceImpl(this, (ruleset, text) => new VeblenTerm(ruleset, text), options);
    }

    /** Continuous expansion starting from this term. */
    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this, options);
    }
}

/**
 * A parsed Buchholz ψ normal form with ν ≤ ω.
 *
 * Expansion follows the six-rule Buchholz list for terms of cofinality ω.
 * Terms of uncountable cofinality, such as ψ_1(0), report `rule/not-applicable`
 * instead of an approximation.
 */
export class BocfTerm extends TermBase<'bocf'> {
    constructor(ruleset: string, text: string) {
        super('bocf', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<BocfTerm> {
        return new SequenceImpl(this, (ruleset, text) => new BocfTerm(ruleset, text), options);
    }

    /** Continuous expansion starting from this term. */
    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this, options);
    }
}

/** Terms that own a fundamental sequence. */
export type OrdinalTerm = CnfTerm | BmsTerm | VeblenTerm | BocfTerm | MocfTerm | HydraTerm | PssTerm;

/**
 * A parsed Madore ψ normal form below ε_{Ω+1}.
 *
 * Standard-form terms only. The source's rules 1–8, 10 and 11 expand terms of
 * cofinality ω; terms of cofinality Ω, such as Ω and Ω^2, report
 * `rule/not-applicable` instead of an approximation.
 */
export class MocfTerm extends TermBase<'mocf'> {
    constructor(ruleset: string, text: string) {
        super('mocf', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<MocfTerm> {
        return new SequenceImpl(this, (ruleset, text) => new MocfTerm(ruleset, text), options);
    }

    /** Continuous expansion starting from this term. */
    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this, options);
    }
}

/**
 * A parsed Kirby–Paris hydra below ε₀.
 *
 * The term is the canonical tree of its ordinal value. Fundamental sequences
 * expand the ordinal and convert the result back to the canonical tree; the
 * chop game is exposed as `step`, not as an ω-indexed sequence.
 */
export class HydraTerm extends TermBase<'hydra'> {
    constructor(ruleset: string, text: string) {
        super('hydra', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<HydraTerm> {
        return new SequenceImpl(this, (ruleset, text) => new HydraTerm(ruleset, text), options);
    }

    /** Continuous expansion starting from this term. */
    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this, options);
    }

    /**
     * One Kirby–Paris chop step; `null` once only the bare root remains.
     *
     * The literal tree is preserved across steps, so successive calls follow
     * the battle shape rather than a normalized representative.
     */
    step(copies = 1n): HydraTerm | null {
        const report = service.step('hydra', this.text, copies);
        if (report.status === 'stepped' && report.result !== undefined) {
            return new HydraTerm(this.ruleset, report.result);
        }
        return null;
    }

    /**
     * Runs the hydra battle for at most `maxSteps` steps.
     *
     * Step `n` copies the parent subtree `n` times, matching the usual stage
     * numbering. The trace stops early when the bare root is reached.
     */
    battle(options: DerivationOptions = {}): DerivationTrace {
        return derive('hydra', this.text, (index) => BigInt(index), options);
    }
}

/**
 * A parsed Goodstein hereditary base representation below ε₀.
 *
 * The term keeps its base annotation and hereditary digits. Comparison uses
 * the exact ordinal rank; `step` performs one Goodstein step and returns the
 * next term, or `null` once the representation denotes zero.
 */
export class GoodsteinTerm extends TermBase<'goodstein'> {
    constructor(ruleset: string, text: string) {
        super('goodstein', ruleset, text);
    }

    /** One Goodstein step; `null` when the term has already reached zero. */
    step(): GoodsteinTerm | null {
        const report = service.step('goodstein', this.text);
        if (report.status === 'stepped' && report.result !== undefined) {
            return new GoodsteinTerm(this.ruleset, report.result);
        }
        return null;
    }

    /**
     * Runs the Goodstein sequence for at most `maxSteps` steps.
     *
     * Each step bumps the base, rewrites the digits and subtracts one. The
     * trace stops early once the representation denotes zero.
     */
    sequence(options: DerivationOptions = {}): DerivationTrace {
        return derive('goodstein', this.text, () => 1n, options);
    }
}

/**
 * A parsed reduced two-row pair sequence (PSS).
 *
 * Comparison is lexicographic over the columns. Expansion follows the parent
 * rule of the cited formalization; zero-like terms report `not-applicable`.
 */
export class PssTerm extends TermBase<'pss'> {
    constructor(ruleset: string, text: string) {
        super('pss', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<PssTerm> {
        return new SequenceImpl(this, (ruleset, text) => new PssTerm(ruleset, text), options);
    }

    /** Continuous expansion starting from this term. */
    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this, options);
    }
}

/** Every parsed term. */
export type AnyTerm =
    | NatTerm
    | CnfTerm
    | BmsTerm
    | VeblenTerm
    | BocfTerm
    | MocfTerm
    | HydraTerm
    | GoodsteinTerm
    | PssTerm;

/** Whether `value` looks like a parsed term. */
export function isTerm(value: unknown): value is AnyTerm {
    if (typeof value !== 'object' || value === null) {
        return false;
    }
    const candidate = value as { system?: unknown; ruleset?: unknown; text?: unknown; toString?: unknown };
    return (
        (candidate.system === 'nat' ||
            candidate.system === 'cnf' ||
            candidate.system === 'bms' ||
            candidate.system === 'veblen' ||
            candidate.system === 'bocf' ||
            candidate.system === 'mocf' ||
            candidate.system === 'hydra' ||
            candidate.system === 'goodstein' ||
            candidate.system === 'pss') &&
        typeof candidate.ruleset === 'string' &&
        typeof candidate.text === 'string' &&
        typeof candidate.toString === 'function'
    );
}

/** Builds the concrete term class for a system. */
export function makeTerm(system: SystemId, ruleset: string, text: string): AnyTerm {
    switch (system) {
        case 'nat':
            return new NatTerm(ruleset, text);
        case 'cnf':
            return new CnfTerm(ruleset, text);
        case 'bms':
            return new BmsTerm(ruleset, text);
        case 'veblen':
            return new VeblenTerm(ruleset, text);
        case 'bocf':
            return new BocfTerm(ruleset, text);
        case 'mocf':
            return new MocfTerm(ruleset, text);
        case 'hydra':
            return new HydraTerm(ruleset, text);
        case 'goodstein':
            return new GoodsteinTerm(ruleset, text);
        case 'pss':
            return new PssTerm(ruleset, text);
    }
}

/** Default number of steps in a bounded derivation run. */
const DEFAULT_DERIVATION_STEPS = 100;

/** Hard cap on the number of steps in a bounded derivation run. */
const MAX_DERIVATION_STEPS = 10_000;

function clampDerivationSteps(options: DerivationOptions): number {
    const requested = options.maxSteps ?? DEFAULT_DERIVATION_STEPS;
    if (!Number.isFinite(requested) || requested <= 0) {
        return 0;
    }
    return Math.min(Math.floor(requested), MAX_DERIVATION_STEPS);
}

function derive(
    system: SystemId,
    start: string,
    copiesAt: (index: number) => bigint,
    options: DerivationOptions,
): DerivationTrace {
    const limit = clampDerivationSteps(options);
    const steps: DerivationStep[] = [];
    let text = start;
    for (let index = 1; index <= limit; index += 1) {
        const report = service.step(system, text, copiesAt(index));
        if (report.status !== 'stepped' || report.result === undefined) {
            return {
                system,
                start,
                steps,
                finished: report.status === 'finished',
                reason: report.status === 'finished' ? 'finished' : 'not-applicable',
            };
        }
        steps.push({
            index,
            text: report.result,
            ordinalBefore: report.ordinal_before,
            ordinalAfter: report.ordinal_after,
        });
        text = report.result;
    }
    return { system, start, steps, finished: false, reason: 'step-limit' };
}

function checkBudget(value: number, name: string): number {
    if (!Number.isSafeInteger(value) || value < 0) {
        throw new GoogologyError('input/out-of-domain', `${name} must be a non-negative safe integer`, {
            params: { name, value },
        });
    }
    return value;
}

function checkCount(value: number, name: string): number {
    if (!Number.isSafeInteger(value) || value < 0) {
        throw new GoogologyError('input/out-of-domain', `${name} must be a non-negative safe integer`, {
            params: { name, value },
        });
    }
    return value;
}

function checkIndex(value: bigint): bigint {
    if (typeof value !== 'bigint' || value < 0n || value > 0xffff_ffff_ffff_ffffn) {
        throw new GoogologyError('input/out-of-domain', 'the fundamental-sequence index must be a non-negative u64 bigint', {
            params: { index: String(value) },
        });
    }
    return value;
}

function fsRule(report: WireFsReport): string | undefined {
    return report.rules.find((rule) => rule.id.includes('fundamental-sequence'))?.id;
}

function texOf(system: SystemId, text: string): string {
    return service.tex(system, text);
}

function alignedTex(lines: readonly string[]): string {
    return `\\begin{aligned}\n${lines.join(' \\\\\n')}\n\\end{aligned}`;
}

function mapBms(value: WireBmsExpansion | undefined): BmsExpansion | undefined {
    if (value === undefined) {
        return undefined;
    }
    return {
        parent: value.parent,
        good: [...value.good],
        bad: [...value.bad],
        copies: value.copies,
        added: [...value.added],
        result: value.result,
    };
}

function stopError(report: WireFsReport, index: bigint, system: SystemId): GoogologyError {
    if (report.status === 'budget-exhausted') {
        return new GoogologyError('budget/exhausted', `the budget ran out at index ${index}; the sample is missing`, {
            recoverable: true,
            params: { system, index: index.toString() },
        });
    }
    return new GoogologyError('rule/not-applicable', report.reason?.message ?? 'no fundamental-sequence rule applies', {
        recoverable: true,
        params: { system, index: index.toString(), reason: report.reason?.code },
    });
}

class SequenceImpl<T extends OrdinalTerm> implements FundamentalSequence<T> {
    readonly ruleset: string;
    private readonly budget: number;
    private readonly signal: AbortSignal | undefined;

    constructor(
        readonly source: T,
        private readonly make: (ruleset: string, text: string) => T,
        options: FundamentalSequenceOptions,
    ) {
        this.ruleset = source.ruleset;
        this.budget = checkBudget(options.budget ?? DEFAULT_BUDGET, 'budget');
        this.signal = options.signal;
    }

    at(index: bigint, options: FundamentalAtOptions = {}): T {
        throwIfAborted(options.signal);
        checkIndex(index);
        const budget = checkBudget(options.budget ?? this.budget, 'budget');
        const report = service.fs(this.source.system, this.source.text, index, budget);
        if (report.status === 'expanded' && report.result !== undefined) {
            return this.make(this.ruleset, report.result);
        }
        throw stopError(report, index, this.source.system);
    }

    take(count: number, options: SequenceTakeOptions = {}): readonly T[] {
        throwIfAborted(options.signal);
        checkCount(count, 'count');
        let remaining = checkBudget(options.budget ?? this.budget, 'budget');
        const samples: T[] = [];
        for (let offset = 0; offset < count; offset += 1) {
            throwIfAborted(options.signal);
            const index = BigInt(offset);
            const report = service.fs(this.source.system, this.source.text, index, remaining);
            remaining = Math.max(0, report.budget.remaining);
            if (report.status === 'expanded' && report.result !== undefined) {
                samples.push(this.make(this.ruleset, report.result));
                continue;
            }
            throw stopError(report, index, this.source.system);
        }
        return samples;
    }

    sample(options: SamplingOptions = {}): Sampling<T> {
        throwIfAborted(options.signal);
        const take = checkCount(options.take ?? 4, 'take');
        let remaining = checkBudget(options.budget ?? this.budget, 'budget');
        const entries: SampleEntry<T>[] = [];
        let stop: SampleStop | undefined;
        for (let offset = 0; offset < take; offset += 1) {
            throwIfAborted(options.signal);
            const index = BigInt(offset);
            const report = service.fs(this.source.system, this.source.text, index, remaining);
            remaining = Math.max(0, report.budget.remaining);
            if (report.status === 'expanded' && report.result !== undefined) {
                entries.push({
                    index,
                    term: this.make(this.ruleset, report.result),
                    ruleset: this.ruleset,
                    rule: fsRule(report),
                    bms: mapBms(report.bms),
                });
                continue;
            }
            stop = {
                code: report.status === 'budget-exhausted' ? 'budget/exhausted' : 'rule/not-applicable',
                message: report.reason?.message ?? 'the fundamental sequence stopped before this index',
                atIndex: index,
            };
            break;
        }
        return new SamplingImpl(this.source, this.ruleset, entries, entries.length < take, stop);
    }

    *[Symbol.iterator](): Iterator<T> {
        let remaining = this.budget;
        for (let index = 0n; ; index += 1n) {
            throwIfAborted(this.signal);
            const report = service.fs(this.source.system, this.source.text, index, remaining);
            remaining = Math.max(0, report.budget.remaining);
            if (report.status === 'expanded' && report.result !== undefined) {
                yield this.make(this.ruleset, report.result);
                continue;
            }
            throw stopError(report, index, this.source.system);
        }
    }

    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this.source, options, (ruleset, text) => this.make(ruleset, text));
    }
}

class SamplingImpl<T extends OrdinalTerm> implements Sampling<T> {
    constructor(
        readonly source: T,
        readonly ruleset: string,
        readonly entries: readonly SampleEntry<T>[],
        readonly truncated: boolean,
        readonly stop?: SampleStop,
    ) {
        Object.freeze(this);
    }

    toTex(): string {
        const source = `\\left(${texOf(this.source.system, this.source.text)}\\right)`;
        const lines = this.entries.map((entry) => `${source}[${entry.index}] &= ${entry.term.toTex()}`);
        if (this.stop !== undefined) {
            const index = this.stop.atIndex ?? BigInt(this.entries.length);
            const label = this.stop.code === 'budget/exhausted' ? 'budget exhausted' : 'not applicable';
            lines.push(`${source}[${index}] &= \\text{${label}}`);
        }
        return alignedTex(lines);
    }
}

function reduce<T extends OrdinalTerm>(
    source: T,
    options: ReductionOptions,
    make: (ruleset: string, text: string) => T = (ruleset, text) => makeTerm(source.system, ruleset, text) as T,
): ExpansionTrace {
    throwIfAborted(options.signal);
    const take = checkCount(options.take ?? 4, 'take');
    const index = checkIndex(options.index ?? 0n);
    let remaining = checkBudget(options.budget ?? DEFAULT_BUDGET, 'budget');

    const steps: ExpansionStep[] = [];
    let current: T = source;
    for (let step = 0; step < take; step += 1) {
        throwIfAborted(options.signal);
        const report = service.fs(current.system, current.text, index, remaining);
        remaining = Math.max(0, report.budget.remaining);
        if (report.status === 'expanded' && report.result !== undefined) {
            steps.push({
                index,
                from: current.text,
                result: report.result,
                rule: fsRule(report),
                status: 'expanded',
            });
            current = make(current.ruleset, report.result);
            continue;
        }
        steps.push({
            index,
            from: current.text,
            status: report.status === 'budget-exhausted' ? 'budget-exhausted' : 'not-applicable',
        });
        break;
    }

    return new ExpansionTrace(source.system, source.ruleset, source.text, steps);
}
