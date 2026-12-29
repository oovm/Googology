/**
 * Immutable, system-qualified terms and the operations each system supports.
 *
 * A term knows its system at the type level: `cnf.compare` accepts only
 * `CnfTerm`, so mixing systems is a compile error. Every mathematical step
 * still runs in the native core.
 */

import { GoogologyError, throwIfAborted, type GoogologyErrorCode } from './errors.js';
import * as service from './service.js';
import type {
    AscendedCell,
    BlockCandidate,
    BridgeReference,
    BudgetReport,
    CompareOptions,
    CompareResult,
    ComparisonKind,
    CandidateRelation,
    FundamentalAtOptions,
    FundamentalSequenceOptions,
    Order,
    Reason,
    ReasoningStep,
    ReductionOptions,
    RuleReference,
    SequenceTakeOptions,
    SystemId,
    WireBudgetReport,
    WireBmsExpansion,
    WireDriveReport,
} from './types.js';

/** Default work budget of one sampling operation. */
export const DEFAULT_BUDGET = 8192;

const SYSTEM_IDS: readonly SystemId[] = [
    'nat',
    'cnf',
    'bms',
    'veblen',
    'bocf',
    'mocf',
    'hydra',
    'goodstein',
    'pss',
    'prss',
    '0-y',
    '1-y',
    'w-y',
];

let installedVersions: ReadonlyMap<SystemId, string> | undefined;

function installedVersion(system: SystemId): string {
    if (installedVersions === undefined) {
        installedVersions = new Map<SystemId, string>(service.systems().map((info) => [info.id as SystemId, info.version]));
    }
    const version = installedVersions.get(system);
    if (version === undefined) {
        throw new GoogologyError('system/unknown', `unknown system \`${system}\``, { params: { system } });
    }
    return version;
}

/** Serializable form of a term. */
export interface TermRecord {
    readonly system: SystemId;
    readonly ruleset: string;
    readonly text: string;
}

/** Legacy inputs accepted for one compatibility round; outputs always use the canonical id. */
const LEGACY_SYSTEM_ALIASES: Readonly<Record<string, SystemId>> = { '0y': '0-y' };

/** Normalizes a system id read from input or a stored record to the canonical spelling. */
export function normalizeSystemId(raw: unknown): SystemId | undefined {
    if (typeof raw !== 'string') {
        return undefined;
    }
    const value = LEGACY_SYSTEM_ALIASES[raw] ?? raw;
    return (SYSTEM_IDS as readonly string[]).includes(value) ? (value as SystemId) : undefined;
}

/** Rewrites one legacy `0y@1` or `0y/...` id from a stored record to `0-y`. */
function normalizeLegacyRuleId(id: string): string {
    return id.startsWith('0y@') || id.startsWith('0y/') ? `0-y${id.slice(2)}` : id;
}

export type ExpansionStepStatus =
    | 'expanded'
    | 'not-applicable'
    | 'budget-exhausted'
    | 'cancelled'
    | 'resource-limit';

/** One fundamental-sequence sample derived from a recorded step. */
export interface ExpansionStep {
    readonly index: bigint;
    readonly from: string;
    readonly result?: string;
    readonly rule?: string;
    readonly status: ExpansionStepStatus;
}

/** One observable step of a deterministic derivation. */
export interface DerivationStep {
    /** One-based step number, not a fundamental-sequence observation index. */
    readonly index: number;
    /** The term after the step. */
    readonly text: string;
    /** The term before the step. */
    readonly from?: string;
    /** The term after the step (same value as `text` for recorded steps). */
    readonly result?: string;
    /** The deterministic rule that produced this step. */
    readonly rule?: string;
    /** Whether the step advanced or recorded a rule stop. */
    readonly status?: ExpansionStepStatus;
    readonly ordinalBefore?: string;
    readonly ordinalAfter?: string;
}

/** A bounded deterministic derivation run. */
export interface DerivationTrace {
    readonly system: SystemId;
    /** Pinned system ruleset, for example `goodstein@1` or `hydra@1`. */
    readonly ruleset: string;
    readonly start: string;
    readonly steps: readonly DerivationStep[];
    readonly finished: boolean;
    readonly reason: 'finished' | 'step-limit' | 'not-applicable';
}

/** A saved derivation trace with an explicit schema version. */
export interface DerivationTraceRecord extends DerivationTrace {
    readonly schema: 1;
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

/** One continuous expansion step as stored in a versioned JSON record. */
export interface ExpansionStepRecord {
    /** Decimal `u64` string of the observation index. */
    readonly index: string;
    readonly from: string;
    readonly result?: string;
    readonly rule?: string;
    readonly status: ExpansionStepStatus;
}

/** A saved continuous expansion trace with an explicit schema version. */
export interface ExpansionTraceRecord {
    readonly schema: 1;
    readonly system: SystemId;
    readonly ruleset: string;
    readonly source: string;
    readonly steps: readonly ExpansionStepRecord[];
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
                const label =
                    step.status === 'budget-exhausted'
                        ? 'budget exhausted'
                        : step.status === 'cancelled'
                          ? 'cancelled'
                          : step.status === 'resource-limit'
                            ? 'resource limit'
                            : 'not applicable';
                return `${left} &= \\text{${label}}`;
            }),
        );
    }
}

/** The BM4 split behind one expansion. */
export interface BmsExpansion {
    /** Parent column of the last column (canonical name shared by wire, record and CLI). */
    readonly root: number;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    readonly copies: bigint;
    readonly added: readonly string[];
    readonly result: string;
    /** Multi-row expansions report the active row; height-one splits omit it. */
    readonly activeRow?: number;
    /** Per-row ascension offsets; present only for multi-row expansions. */
    readonly delta?: readonly string[];
    /** Cells that receive the ascension offset; present only for multi-row expansions. */
    readonly ascended?: readonly AscendedCell[];
}

/** The 0-Y block-copy split behind one expansion. */
export interface YExpansion {
    readonly root: number;
    readonly activeRow: number;
    readonly width: number;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    readonly copies: bigint;
    readonly head: string;
    readonly added: readonly string[];
    readonly result: string;
    readonly removed?: string;
    readonly candidates?: readonly BlockCandidate[];
}

/** Block expansion record used by PSS, PrSS, 0-Y and the block figure. */
export interface BlockExpansion {
    /** The actual fundamental-sequence rule that produced the record. */
    readonly rule?: string;
    readonly root?: number;
    readonly activeRow?: number;
    readonly width?: number;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    readonly copies: bigint;
    readonly head?: string;
    readonly removed?: string;
    readonly added: readonly string[];
    readonly delta: readonly string[];
    readonly ascended: readonly AscendedCell[];
    readonly result: string;
    readonly candidates: readonly BlockCandidate[];
}

export type { BlockCandidate } from './types.js';

/** The BM4 split snapshot stored inside a saved sampling entry. */
export interface BmsExpansionRecord {
    readonly root: number;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    readonly copies: string;
    readonly added: readonly string[];
    readonly result: string;
    readonly activeRow?: number;
    readonly delta?: readonly string[];
    readonly ascended?: readonly AscendedCell[];
}

/** The 0-Y block-copy split snapshot stored inside a saved sampling entry. */
export interface YExpansionRecord {
    readonly root: number;
    readonly activeRow: number;
    readonly width: number;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    readonly copies: string;
    readonly head: string;
    readonly added: readonly string[];
    readonly result: string;
    readonly removed?: string;
    readonly candidates?: readonly BlockCandidate[];
}

/** The structural block snapshot stored inside a saved sampling entry. */
export interface BlockExpansionRecord {
    readonly rule?: string;
    readonly root?: number;
    readonly activeRow?: number;
    readonly width?: number;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    readonly copies: string;
    readonly head?: string;
    readonly removed?: string;
    readonly added: readonly string[];
    readonly delta: readonly string[];
    readonly ascended: readonly AscendedCell[];
    readonly result: string;
    readonly candidates: readonly BlockCandidate[];
}

/** One saved fundamental-sequence sample with exact decimal observation fields. */
export interface SamplingEntryRecord {
    readonly index: string;
    readonly term: string;
    readonly rule: string;
    readonly bms?: BmsExpansionRecord;
    readonly y?: YExpansionRecord;
    readonly block?: BlockExpansionRecord;
}

/** Stop details stored in a saved sampling record. */
export interface SamplingStopRecord {
    readonly code: string;
    readonly message: string;
    readonly atIndex?: string;
}

/** A saved fundamental-sequence sampling record with an explicit schema version. */
export interface SamplingRecord {
    readonly schema: 1;
    readonly system: SystemId;
    readonly ruleset: string;
    readonly source: string;
    readonly entries: readonly SamplingEntryRecord[];
    readonly truncated: boolean;
    readonly stop?: SamplingStopRecord;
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
    readonly y?: YExpansion;
    readonly block?: BlockExpansion;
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
    /** Samples to attempt. Defaults to 4 unless `indices` is given. */
    readonly take?: number;
    /** Explicit observation indices to sample in order; cannot be combined with `take`. */
    readonly indices?: readonly bigint[];
    /** Total sampling budget across the record. */
    readonly budget?: number;
    /** Use the official ω-Y legBasedAscension=true expansion; valid only for `w-y`. */
    readonly legBasedAscension?: boolean;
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
        const expected = `${system}@${installedVersion(system)}`;
        if (ruleset !== expected) {
            throw new GoogologyError(
                'rule/unavailable',
                `this build provides \`${expected}\`, not the requested \`${ruleset}\`; parse the text to obtain an executable term`,
                { params: { system, expected, actual: ruleset } },
            );
        }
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

    /** Compares this term with another through the native rules. */
    compare(other: AnyTerm, options: CompareOptions = {}): CompareResult {
        return compareTerms(this as unknown as AnyTerm, other, options);
    }

    /** Reads the ordinal rank of this term. */
    rank(options: { readonly kind?: ComparisonKind; readonly details?: boolean } = {}): RankResult {
        return rankTerm(this as unknown as AnyTerm, options);
    }

    /** Converts this term to another system and returns the target term. */
    convert(
        target: SystemId,
        options: { readonly require?: 'ordinal' | 'image'; readonly details?: boolean } = {},
    ): ConversionResult {
        return convertTerm(this as unknown as AnyTerm, target, options);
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
export type OrdinalTerm =
    | CnfTerm
    | BmsTerm
    | VeblenTerm
    | BocfTerm
    | MocfTerm
    | HydraTerm
    | PssTerm
    | PrssTerm
    | ZeroYTerm
    | OneYTerm
    | OmegaYTerm;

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

/**
 * Primitive Sequence System surface.
 *
 * A standard primitive sequence is a leading 1 followed by positive integers
 * each at most the previous entry plus one. Its notation order is lexicographic
 * and its own fundamental-sequence rule finds the nearest strictly smaller
 * parent, copies the bad block verbatim `index + 1` times and deletes the tail.
 * No ordinal value, rank or bridge is registered for this fragment.
 */
export class PrssTerm extends TermBase<'prss'> {
    constructor(ruleset: string, text: string) {
        super('prss', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<PrssTerm> {
        return new SequenceImpl(this, (ruleset, text) => new PrssTerm(ruleset, text), options);
    }

    /** Continuous expansion starting from this term. */
    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this, options);
    }
}

/**
 * A parsed 0-Y numeric word.
 *
 * The word is a leading 1 followed by positive integers. Comparison is the
 * lexicographic order of the written word. Expansion rebuilds the BM4 tape,
 * copies the block selected by the last active row and reads the word back.
 * The standard generated domain is a subset of the accepted words and no
 * ordinal value is registered.
 */
export class ZeroYTerm extends TermBase<'0-y'> {
    constructor(ruleset: string, text: string) {
        super('0-y', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<ZeroYTerm> {
        return new SequenceImpl(this, (ruleset, text) => new ZeroYTerm(ruleset, text), options);
    }

    /** Continuous expansion starting from this term. */
    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this, options);
    }
}

/** A parsed 1-Y numeric word (official whYmountain expansion, notation order only). */
export class OneYTerm extends TermBase<'1-y'> {
    constructor(ruleset: string, text: string) {
        super('1-y', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<OneYTerm> {
        return new SequenceImpl(this, (ruleset, text) => new OneYTerm(ruleset, text), options);
    }

    /** Continuous expansion starting from this term. */
    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(this, options);
    }
}

/** A parsed ω-Y numeric word (official StudyAndExpandSequence default setting, notation order only). */
export class OmegaYTerm extends TermBase<'w-y'> {
    constructor(ruleset: string, text: string) {
        super('w-y', ruleset, text);
    }

    /** Fundamental sequence of this term. */
    fundamentalSequence(options: FundamentalSequenceOptions = {}): FundamentalSequence<OmegaYTerm> {
        return new SequenceImpl(this, (ruleset, text) => new OmegaYTerm(ruleset, text), options);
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
    | PssTerm
    | PrssTerm
    | ZeroYTerm
    | OneYTerm
    | OmegaYTerm;

/** Whether `value` is an executable parsed term rather than a plain record. */
export function isTerm(value: unknown): value is AnyTerm {
    return value instanceof TermBase;
}

/** Restores an executable term from its record, re-parsing under the recorded version. */
export function termFromRecord(record: TermRecord): AnyTerm {
    if (typeof record !== 'object' || record === null) {
        throw new GoogologyError('input/out-of-domain', 'expected a term record with system, ruleset and text');
    }
    const { system: rawSystem, ruleset: rawRuleset, text } = record;
    const system = normalizeSystemId(rawSystem);
    if (system === undefined || typeof text !== 'string' || typeof rawRuleset !== 'string') {
        throw new GoogologyError('input/out-of-domain', 'the record is not a serialized term', {
            params: { system: String(rawSystem) },
        });
    }
    const ruleset = normalizeLegacyRuleId(rawRuleset);
    const report = service.parse(system, text);
    if (`${system}@${report.version}` !== ruleset) {
        throw new GoogologyError(
            'rule/unavailable',
            `the record was written under \`${ruleset}\`, but this build provides \`${system}@${report.version}\``,
            { params: { expected: ruleset, actual: `${system}@${report.version}` } },
        );
    }
    return makeTerm(system, ruleset, report.normalized);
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
        case 'prss':
            return new PrssTerm(ruleset, text);
        case '0-y':
            return new ZeroYTerm(ruleset, text);
        case '1-y':
            return new OneYTerm(ruleset, text);
        case 'w-y':
            return new OmegaYTerm(ruleset, text);
    }
}

/** One exact or unavailable rank reading. */
export interface RankReading {
    readonly status: 'exact';
    readonly kind: ComparisonKind;
    readonly scale: Scale;
    readonly term: AnyTerm;
    readonly value: string;
    readonly rules: readonly RuleReference[];
    readonly reasoning?: readonly ReasoningStep[];
}

/** A rank request that produced no exact reading. */
export interface RankUnavailable {
    readonly status: 'undetermined';
    readonly kind: ComparisonKind;
    readonly rules: readonly RuleReference[];
    readonly reasoning?: readonly ReasoningStep[];
    readonly reason: Reason;
}

/** Result of one rank request. */
export type RankResult = RankReading | RankUnavailable;

/** One executed bridge edge behind a conversion. */
export interface ConversionStep {
    readonly id: string;
    readonly from: string;
    readonly to: string;
    readonly input: string;
    readonly output: string;
}

/** Result of one conversion request. */
export type ConversionResult =
    | {
          readonly status: 'converted';
          readonly term: AnyTerm;
          readonly relation: 'ordinal' | 'image';
          readonly steps: readonly ConversionStep[];
          readonly rules: readonly RuleReference[];
          readonly bridges: readonly BridgeReference[];
          readonly reasoning?: readonly ReasoningStep[];
      }
    | {
          readonly status: 'undetermined';
          readonly rules: readonly RuleReference[];
          readonly steps: readonly ConversionStep[];
          readonly bridge?: BridgeReference;
          readonly bridges: readonly BridgeReference[];
          readonly reasoning?: readonly ReasoningStep[];
          readonly reason: Reason;
      };

/** One committed step of a driven plan. */
export interface RunStep {
    readonly offset: number;
    readonly input: string;
    readonly from: string;
    readonly to: string;
    readonly rule: string;
    readonly bms?: BmsExpansion;
    readonly y?: YExpansion;
    readonly block?: BlockExpansion;
}

/** A plan that can be driven continuously. */
export type RunPlan =
    | { readonly op: 'fs'; readonly indices: readonly bigint[] }
    | { readonly op: 'step'; readonly count: number }
    | { readonly op: 'chop'; readonly copies: readonly bigint[] };

/** Status of a driven plan. */
export type RunStatus = 'completed' | 'halted' | 'not-applicable' | 'budget-exhausted' | 'cancelled' | 'resource-limit';

/** Result of one driven plan. */
export interface RunResult {
    readonly status: RunStatus;
    readonly op: RunPlan['op'];
    /** Ruleset that executed the plan, written as `system@version`. */
    readonly ruleset: string;
    /** The plan that was driven, kept for replay. */
    readonly plan: RunPlan;
    readonly source: AnyTerm;
    readonly current: AnyTerm;
    readonly advanced: number;
    readonly offset?: number;
    readonly steps: readonly RunStep[];
    readonly rules: readonly RuleReference[];
    readonly budget: BudgetReport;
    readonly reason?: Reason;
}

/**
 * JSON-safe structural block record shared by every block-bearing step.
 *
 * Field names and types are the same as the SDK `BlockExpansion` and the
 * native wire block record; only the wide `copies` counter is written as a
 * decimal string so the record survives JSON without losing precision.
 */
export interface RunBlockRecord {
    /** Actual fundamental-sequence rule that produced the record. */
    readonly rule?: string;
    readonly root?: number;
    readonly activeRow?: number;
    readonly width?: number;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    /** Decimal string so the record survives JSON. */
    readonly copies: string;
    readonly head?: string;
    readonly removed?: string;
    readonly added: readonly string[];
    readonly delta: readonly string[];
    readonly ascended: readonly AscendedCell[];
    readonly result: string;
    readonly candidates: readonly BlockCandidate[];
}

/** JSON-safe form of one committed run step. */
export interface RunStepRecord {
    readonly offset: number;
    readonly input: string;
    readonly from: string;
    readonly to: string;
    readonly rule: string;
    readonly bms?: RunBlockRecord;
    readonly y?: RunBlockRecord;
    readonly block?: RunBlockRecord;
}

/** JSON-safe plan kept in a run record; wide integers are decimal strings. */
export type RunPlanRecord =
    | { readonly op: 'fs'; readonly indices: readonly string[] }
    | { readonly op: 'step'; readonly count: number }
    | { readonly op: 'chop'; readonly copies: readonly string[] };

/**
 * A persistable record of one driven run.
 *
 * The record is data, not an executable term: it pins the source term, the
 * actual plan, the rule version, the initial budget and the first uncommitted
 * offset. `replayRunRecord` restores a fresh result and checks every step.
 */
export interface RunRecord {
    readonly schema: 1;
    readonly source: TermRecord;
    readonly ruleset: string;
    readonly plan: RunPlanRecord;
    readonly status: RunStatus;
    readonly advanced: number;
    readonly offset?: number;
    readonly steps: readonly RunStepRecord[];
    readonly rules: readonly RuleReference[];
    readonly budget: BudgetReport;
    readonly reason?: Reason;
}

/** Result of replaying one persisted record. */
export interface RunReplay {
    readonly result: RunResult;
    readonly matches: boolean;
    readonly mismatches: readonly string[];
    /** Legacy fields that were read with a canonical replacement. */
    readonly normalized: readonly string[];
}

function recordBms(bms: BmsExpansion | undefined, rule: string): RunBlockRecord | undefined {
    if (bms === undefined) {
        return undefined;
    }
    return {
        rule,
        root: bms.root,
        ...(bms.activeRow === undefined ? {} : { activeRow: bms.activeRow }),
        good: [...bms.good],
        bad: [...bms.bad],
        copies: bms.copies.toString(),
        added: [...bms.added],
        delta: [...(bms.delta ?? [])],
        ascended: (bms.ascended ?? []).map((cell) => ({ column: cell.column, row: cell.row })),
        result: bms.result,
        candidates: [],
    };
}

function recordY(y: YExpansion | undefined, rule: string): RunBlockRecord | undefined {
    if (y === undefined) {
        return undefined;
    }
    return {
        rule,
        root: y.root,
        activeRow: y.activeRow,
        width: y.width,
        good: [...y.good],
        bad: [...y.bad],
        copies: y.copies.toString(),
        head: y.head,
        added: [...y.added],
        delta: [],
        ascended: [],
        result: y.result,
        candidates: (y.candidates ?? []).map((candidate) => ({ ...candidate })),
        ...(y.removed === undefined ? {} : { removed: y.removed }),
    };
}

function recordBlock(block: BlockExpansion | undefined, rule: string): RunBlockRecord | undefined {
    if (block === undefined) {
        return undefined;
    }
    return {
        rule: block.rule ?? rule,
        ...(block.root === undefined ? {} : { root: block.root }),
        ...(block.activeRow === undefined ? {} : { activeRow: block.activeRow }),
        ...(block.width === undefined ? {} : { width: block.width }),
        good: [...block.good],
        bad: [...block.bad],
        copies: block.copies.toString(),
        ...(block.head === undefined ? {} : { head: block.head }),
        ...(block.removed === undefined ? {} : { removed: block.removed }),
        added: [...block.added],
        delta: [...block.delta],
        ascended: (block.ascended ?? []).map((cell) => ({ column: cell.column, row: cell.row })),
        result: block.result,
        candidates: block.candidates.map((candidate) => ({ ...candidate })),
    };
}

/** Converts one run result into a JSON-safe record. */
export function toRunRecord(result: RunResult): RunRecord {
    const plan: RunPlanRecord =
        result.plan.op === 'fs'
            ? { op: 'fs', indices: result.plan.indices.map((index) => index.toString()) }
            : result.plan.op === 'chop'
              ? { op: 'chop', copies: result.plan.copies.map((copies) => copies.toString()) }
              : { op: 'step', count: result.plan.count };
    return {
        schema: 1,
        source: result.source.toJSON(),
        ruleset: result.ruleset,
        plan,
        status: result.status,
        advanced: result.advanced,
        ...(result.offset === undefined ? {} : { offset: result.offset }),
        steps: result.steps.map((step) => ({
            offset: step.offset,
            input: step.input,
            from: step.from,
            to: step.to,
            rule: step.rule,
            ...(step.bms === undefined ? {} : { bms: recordBms(step.bms, step.rule)! }),
            ...(step.y === undefined ? {} : { y: recordY(step.y, step.rule)! }),
            ...(step.block === undefined ? {} : { block: recordBlock(step.block, step.rule)! }),
        })),
        rules: result.rules.map((rule) => ({ ...rule })),
        budget: { limit: result.budget.limit, used: result.budget.used, remaining: result.budget.remaining },
        ...(result.reason === undefined
            ? {}
            : {
                  reason: {
                      ...result.reason,
                      ...(result.reason.params === undefined ? {} : { params: { ...result.reason.params } }),
                  },
              }),
    };
}

function decimalFromRecord(text: string, where: string): bigint {
    if (typeof text !== 'string' || !/^\d+$/.test(text)) {
        throw new GoogologyError('input/out-of-domain', `${where} must be a decimal integer string`, {
            params: { value: String(text) },
        });
    }
    return BigInt(text);
}

function planFromRecord(plan: RunPlanRecord): RunPlan {
    if (typeof plan !== 'object' || plan === null) {
        throw new GoogologyError('input/out-of-domain', 'the run record has no plan');
    }
    switch (plan.op) {
        case 'fs':
            if (!Array.isArray(plan.indices)) {
                throw new GoogologyError('input/out-of-domain', 'the run record plan has no indices');
            }
            return { op: 'fs', indices: plan.indices.map((text, index) => decimalFromRecord(text, `plan.indices[${index}]`)) };
        case 'chop':
            if (!Array.isArray(plan.copies)) {
                throw new GoogologyError('input/out-of-domain', 'the run record plan has no copies');
            }
            return { op: 'chop', copies: plan.copies.map((text, index) => decimalFromRecord(text, `plan.copies[${index}]`)) };
        case 'step':
            if (!Number.isSafeInteger(plan.count) || plan.count < 0) {
                throw new GoogologyError('input/out-of-domain', 'the run record plan has no valid count');
            }
            return { op: 'step', count: plan.count };
        default:
            throw new GoogologyError('input/out-of-domain', 'the run record plan has an unknown op', {
                params: { op: String((plan as { op?: unknown }).op) },
            });
    }
}

/** Stored block after legacy field normalization; callers listed in `legacy` were renamed or retyped. */
type StoredBlock = Partial<RunBlockRecord> & { readonly [key: string]: unknown };

const CANDIDATE_RELATIONS: readonly CandidateRelation[] = ['less', 'equal', 'greater', 'unknown'];

function storedInteger(raw: unknown, where: string, legacy: string[]): number | undefined {
    if (raw === undefined || raw === null) {
        return undefined;
    }
    if (typeof raw === 'number' && Number.isSafeInteger(raw) && raw >= 0) {
        return raw;
    }
    if (typeof raw === 'string' && /^(0|[1-9]\d*)$/.test(raw)) {
        const value = Number(raw);
        if (Number.isSafeInteger(value)) {
            legacy.push(`${where}: decimal string normalized to number`);
            return value;
        }
    }
    throw new GoogologyError('input/out-of-domain', `${where} must be a non-negative integer`, {
        params: { value: String(raw) },
    });
}

function storedStrings(raw: unknown, where: string): readonly string[] | undefined {
    if (raw === undefined) {
        return undefined;
    }
    if (!Array.isArray(raw) || raw.some((item) => typeof item !== 'string')) {
        throw new GoogologyError('input/out-of-domain', `${where} must be an array of strings`, {
            params: { value: String(raw) },
        });
    }
    return [...(raw as string[])];
}

function storedCandidates(raw: unknown, where: string): readonly BlockCandidate[] | undefined {
    if (raw === undefined) {
        return undefined;
    }
    if (!Array.isArray(raw)) {
        throw new GoogologyError('input/out-of-domain', `${where} must be an array of candidates`);
    }
    return raw.map((item, index) => {
        const at = `${where}[${index}]`;
        if (typeof item !== 'object' || item === null || Array.isArray(item)) {
            throw new GoogologyError('input/out-of-domain', `${at} must be an object`);
        }
        const candidate = item as Record<string, unknown>;
        if (typeof candidate.column !== 'number' || !Number.isSafeInteger(candidate.column) || candidate.column < 0) {
            throw new GoogologyError('input/out-of-domain', `${at}.column must be a non-negative integer`);
        }
        if (typeof candidate.value !== 'string') {
            throw new GoogologyError('input/out-of-domain', `${at}.value must be a string`);
        }
        if (typeof candidate.accepted !== 'boolean') {
            throw new GoogologyError('input/out-of-domain', `${at}.accepted must be a boolean`);
        }
        let relation: CandidateRelation | undefined;
        if (candidate.relation !== undefined) {
            if (
                typeof candidate.relation !== 'string' ||
                !CANDIDATE_RELATIONS.includes(candidate.relation as CandidateRelation)
            ) {
                throw new GoogologyError('input/out-of-domain', `${at}.relation must be less, equal or greater`);
            }
            relation = candidate.relation as CandidateRelation;
        }
        return {
            column: candidate.column,
            value: candidate.value,
            accepted: candidate.accepted,
            ...(relation === undefined ? {} : { relation }),
        };
    });
}

function storedAscended(raw: unknown, where: string): readonly AscendedCell[] | undefined {
    if (raw === undefined) {
        return undefined;
    }
    if (!Array.isArray(raw)) {
        throw new GoogologyError('input/out-of-domain', `${where} must be an array of ascended cells`);
    }
    return raw.map((item, index) => {
        const at = `${where}[${index}]`;
        if (typeof item !== 'object' || item === null || Array.isArray(item)) {
            throw new GoogologyError('input/out-of-domain', `${at} must be an object`);
        }
        const cell = item as Record<string, unknown>;
        if (typeof cell.column !== 'number' || !Number.isSafeInteger(cell.column) || cell.column < 0) {
            throw new GoogologyError('input/out-of-domain', `${at}.column must be a non-negative integer`);
        }
        if (typeof cell.row !== 'number' || !Number.isSafeInteger(cell.row) || cell.row < 0) {
            throw new GoogologyError('input/out-of-domain', `${at}.row must be a non-negative integer`);
        }
        return { column: cell.column, row: cell.row };
    });
}

function storedBlock(raw: unknown, where: string, legacy: string[]): StoredBlock | undefined {
    if (raw === undefined || raw === null) {
        return undefined;
    }
    if (typeof raw !== 'object' || Array.isArray(raw)) {
        throw new GoogologyError('input/out-of-domain', `${where} must be a block record object`);
    }
    const source = raw as Record<string, unknown>;
    let rootRaw = source.root;
    if (rootRaw === undefined && source.parent !== undefined) {
        rootRaw = source.parent;
        legacy.push(`${where}.parent: legacy alias for root`);
    }
    let activeRaw = source.activeRow;
    if (activeRaw === undefined && source.active_row !== undefined) {
        activeRaw = source.active_row;
        legacy.push(`${where}.active_row: legacy alias for activeRow`);
    }
    const root = storedInteger(rootRaw, `${where}.root`, legacy);
    const activeRow = storedInteger(activeRaw, `${where}.activeRow`, legacy);
    const width = storedInteger(source.width, `${where}.width`, legacy);
    const good = storedStrings(source.good, `${where}.good`);
    const bad = storedStrings(source.bad, `${where}.bad`);
    const added = storedStrings(source.added, `${where}.added`);
    if (good === undefined || bad === undefined || added === undefined) {
        throw new GoogologyError('input/out-of-domain', `${where} is missing good, bad or added columns`);
    }
    if (typeof source.result !== 'string') {
        throw new GoogologyError('input/out-of-domain', `${where}.result must be a string`);
    }
    const copiesRaw = source.copies;
    let copies: string;
    if (typeof copiesRaw === 'string' && /^\d+$/.test(copiesRaw)) {
        copies = copiesRaw;
    } else if (typeof copiesRaw === 'number' && Number.isSafeInteger(copiesRaw) && copiesRaw >= 0) {
        copies = String(copiesRaw);
        legacy.push(`${where}.copies: number normalized to decimal string`);
    } else {
        throw new GoogologyError('input/out-of-domain', `${where}.copies must be a decimal integer string or number`);
    }
    const delta = storedStrings(source.delta, `${where}.delta`);
    const ascended = storedAscended(source.ascended, `${where}.ascended`);
    const candidates = storedCandidates(source.candidates, `${where}.candidates`);
    return {
        ...(typeof source.rule === 'string' ? { rule: normalizeLegacyRuleId(source.rule) } : {}),
        ...(root === undefined ? {} : { root }),
        ...(activeRow === undefined ? {} : { activeRow }),
        ...(width === undefined ? {} : { width }),
        good,
        bad,
        copies,
        ...(typeof source.head === 'string' ? { head: source.head } : {}),
        ...(typeof source.removed === 'string' ? { removed: source.removed } : {}),
        added,
        ...(delta === undefined ? {} : { delta }),
        ...(ascended === undefined ? {} : { ascended }),
        result: source.result,
        ...(candidates === undefined ? {} : { candidates }),
    };
}

function candidateKey(candidate: BlockCandidate): string {
    return `${candidate.column}:${candidate.value}:${candidate.accepted}:${candidate.relation ?? 'unknown'}`;
}

function ascendedKey(cell: AscendedCell): string {
    return `${cell.column}:${cell.row}`;
}

function compareScalar(
    mismatches: string[],
    where: string,
    expected: unknown,
    actual: unknown,
): void {
    if (expected === undefined) {
        if (actual !== undefined) {
            mismatches.push(`${where}: missing in record, replay has ${JSON.stringify(actual)}`);
        }
        return;
    }
    if (actual === undefined) {
        mismatches.push(`${where}: record has ${JSON.stringify(expected)}, replay has no value`);
        return;
    }
    if (expected !== actual) {
        mismatches.push(`${where}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`);
    }
}

function compareList(
    mismatches: string[],
    where: string,
    expected: readonly string[] | undefined,
    actual: readonly string[],
): void {
    if (expected === undefined) {
        mismatches.push(`${where}: missing in record, replay has ${JSON.stringify(actual)}`);
        return;
    }
    if (expected.join('|') !== actual.join('|')) {
        mismatches.push(`${where}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`);
    }
}

function compareStoredBlock(
    kind: 'bms' | 'y' | 'block',
    expected: StoredBlock | undefined,
    actual: RunBlockRecord | undefined,
    where: string,
    mismatches: string[],
): void {
    const label = `${where}.${kind}`;
    if (expected === undefined || actual === undefined) {
        if (expected !== actual) {
            mismatches.push(
                expected === undefined
                    ? `${label}: missing in record, replay produced ${actual === undefined ? 'none' : 'a block'}`
                    : `${label}: record has a block but replay produced none`,
            );
        }
        return;
    }
    for (const field of ['rule', 'root', 'activeRow', 'width', 'head', 'removed', 'copies', 'result'] as const) {
        compareScalar(mismatches, `${label}.${field}`, expected[field], actual[field]);
    }
    compareList(mismatches, `${label}.good`, expected.good, actual.good);
    compareList(mismatches, `${label}.bad`, expected.bad, actual.bad);
    compareList(mismatches, `${label}.added`, expected.added, actual.added);
    compareList(mismatches, `${label}.delta`, expected.delta, actual.delta);
    if (expected.ascended === undefined) {
        mismatches.push(`${label}.ascended: missing in record, replay has ${actual.ascended.length} cells`);
    } else {
        const left = expected.ascended.map(ascendedKey).join('|');
        const right = actual.ascended.map(ascendedKey).join('|');
        if (left !== right) {
            mismatches.push(`${label}.ascended: expected [${left}], got [${right}]`);
        }
    }
    if (expected.candidates === undefined) {
        mismatches.push(`${label}.candidates: missing in record, replay has ${actual.candidates.length} candidates`);
    } else {
        const left = expected.candidates.map(candidateKey).join('|');
        const right = actual.candidates.map(candidateKey).join('|');
        if (left !== right) {
            mismatches.push(`${label}.candidates: expected [${left}], got [${right}]`);
        }
    }
}

type StoredStep = Omit<RunStepRecord, 'bms' | 'y' | 'block'> & {
    readonly bms?: StoredBlock;
    readonly y?: StoredBlock;
    readonly block?: StoredBlock;
};

function runMismatches(record: RunRecord, steps: readonly StoredStep[], result: RunResult): string[] {
    const mismatches: string[] = [];
    if (record.ruleset !== result.ruleset) {
        mismatches.push(`ruleset: expected ${record.ruleset}, got ${result.ruleset}`);
    }
    if (record.status !== result.status) {
        mismatches.push(`status: expected ${record.status}, got ${result.status}`);
    }
    if (record.advanced !== result.advanced) {
        mismatches.push(`advanced: expected ${record.advanced}, got ${result.advanced}`);
    }
    if ((record.offset ?? null) !== (result.offset ?? null)) {
        mismatches.push(`offset: expected ${String(record.offset)}, got ${String(result.offset)}`);
    }
    for (const field of ['limit', 'used', 'remaining'] as const) {
        if (record.budget[field] !== result.budget[field]) {
            mismatches.push(`budget.${field}: expected ${record.budget[field]}, got ${result.budget[field]}`);
        }
    }
    const expectedRules = record.rules.map((rule) => rule.id).join('|');
    const actualRules = result.rules.map((rule) => rule.id).join('|');
    if (expectedRules !== actualRules) {
        mismatches.push(`rules: expected ${expectedRules}, got ${actualRules}`);
    }
    if (record.steps.length !== result.steps.length) {
        mismatches.push(`steps: expected ${record.steps.length}, got ${result.steps.length}`);
    }
    const shared = Math.min(steps.length, result.steps.length);
    for (let index = 0; index < shared; index++) {
        const expected = steps[index]!;
        const actual = result.steps[index]!;
        const where = `steps[${index}]`;
        if (expected.offset !== actual.offset) mismatches.push(`${where}.offset: expected ${expected.offset}, got ${actual.offset}`);
        if (expected.input !== actual.input) mismatches.push(`${where}.input: expected ${expected.input}, got ${actual.input}`);
        if (expected.from !== actual.from) mismatches.push(`${where}.from: expected ${expected.from}, got ${actual.from}`);
        if (expected.to !== actual.to) mismatches.push(`${where}.to: expected ${expected.to}, got ${actual.to}`);
        if (expected.rule !== actual.rule) mismatches.push(`${where}.rule: expected ${expected.rule}, got ${actual.rule}`);
        compareStoredBlock('bms', expected.bms, recordBms(actual.bms, actual.rule), where, mismatches);
        compareStoredBlock('y', expected.y, recordY(actual.y, actual.rule), where, mismatches);
        compareStoredBlock('block', expected.block, recordBlock(actual.block, actual.rule), where, mismatches);
    }
    if ((record.reason?.code ?? null) !== (result.reason?.code ?? null)) {
        mismatches.push(`reason: expected ${record.reason?.code ?? 'none'}, got ${result.reason?.code ?? 'none'}`);
    }
    return mismatches;
}

/**
 * Replays a persisted record in a fresh execution and checks every step.
 *
 * A stale `ruleset` is rejected by `termFromRecord` before any work runs.
 * Step-level differences are reported in `mismatches` instead of throwing, so
 * a caller can decide whether to fail, warn or keep the replay for inspection.
 * Legacy field spellings are read with an explicit entry in `normalized`;
 * fields absent from a record are reported as mismatches, never defaulted.
 */
function normalizeRunRecord(record: RunRecord): { record: RunRecord; steps: StoredStep[]; legacy: string[] } {
    const legacy: string[] = [];
    const source = record.source;
    const normalizedSource: TermRecord =
        typeof source === 'object' && source !== null && (source.system as string) === '0y'
            ? { ...source, system: '0-y', ruleset: normalizeLegacyRuleId(source.ruleset) }
            : source;
    if (normalizedSource !== source) {
        legacy.push('source.system: 0y normalized to 0-y');
    }
    const steps: StoredStep[] = record.steps.map((step, index) => {
        const where = `steps[${index}]`;
        const bms = storedBlock(step.bms, `${where}.bms`, legacy);
        const y = storedBlock(step.y, `${where}.y`, legacy);
        const block = storedBlock(step.block, `${where}.block`, legacy);
        return {
            ...step,
            rule: normalizeLegacyRuleId(step.rule),
            ...(bms === undefined ? { bms: undefined } : { bms }),
            ...(y === undefined ? { y: undefined } : { y }),
            ...(block === undefined ? { block: undefined } : { block }),
        };
    });
    const normalized: RunRecord = {
        ...record,
        source: normalizedSource,
        ruleset: normalizeLegacyRuleId(record.ruleset),
        steps: steps as unknown as readonly RunStepRecord[],
        rules: record.rules.map((rule) => ({ ...rule, id: normalizeLegacyRuleId(rule.id) })),
        ...(record.reason === undefined
            ? {}
            : { reason: { ...record.reason, code: normalizeLegacyRuleId(record.reason.code) } }),
    };
    return { record: normalized, steps, legacy };
}

export function replayRunRecord(record: RunRecord): RunReplay {
    if (typeof record !== 'object' || record === null || record.schema !== 1) {
        throw new GoogologyError('input/out-of-domain', 'expected a run record with schema 1');
    }
    if (!Array.isArray(record.steps)) {
        throw new GoogologyError('input/out-of-domain', 'the run record has no steps array');
    }
    const { record: normalized, steps, legacy } = normalizeRunRecord(record);
    const source = termFromRecord(normalized.source);
    const plan = planFromRecord(normalized.plan);
    const result = runPlan(source, plan, { budget: normalized.budget.limit });
    const mismatches = runMismatches(normalized, steps, result);
    return { result, matches: mismatches.length === 0, mismatches, normalized: legacy };
}

/** Ordinal scale used by exact rank readings. */
export type Scale = 'cnf' | 'veblen' | 'bocf' | 'mocf';

function assertInstalled(term: AnyTerm): void {
    const expected = `${term.system}@${installedVersion(term.system)}`;
    if (term.ruleset !== expected) {
        throw new GoogologyError(
            'rule/unavailable',
            `the term was parsed under \`${term.ruleset}\`, but this build provides \`${expected}\`; re-parse the text`,
            { params: { expected, actual: term.ruleset } },
        );
    }
}

function requireTerm(value: unknown): AnyTerm {
    if (!isTerm(value)) {
        throw new GoogologyError('input/out-of-domain', 'expected a term produced by a system `parse`');
    }
    return value;
}

/** Parses a term in a named system and returns the executable object. */
export function makeParsedTerm(system: SystemId, text: string): AnyTerm {
    const report = service.parse(system, text);
    return makeTerm(system, `${system}@${report.version}`, report.normalized);
}

function scaleOf(system: SystemId): Scale {    switch (system) {
        case 'veblen':
            return 'veblen';
        case 'bocf':
            return 'bocf';
        case 'mocf':
            return 'mocf';
        case 'nat':
        case 'cnf':
        case 'bms':
        case 'hydra':
        case 'goodstein':
        case 'pss':
        case 'prss':
        case '0-y':
        case '1-y':
        case 'w-y':
            return 'cnf';
    }
}

function nativeKind(system: SystemId): ComparisonKind {
    if (system === 'nat') return 'finite-size';
    if (system === 'pss' || system === '0-y' || system === '1-y' || system === 'w-y') return 'notation-order';
    return 'ordinal-order';
}

function mapOrder(relation: string | undefined): Order | undefined {
    if (relation === 'lt') return 'less';
    if (relation === 'eq') return 'equal';
    if (relation === 'gt') return 'greater';
    return undefined;
}

/** Compares two executable terms through the native rules. */
export function compareTerms(left: AnyTerm, right: AnyTerm, options: CompareOptions = {}): CompareResult {
    requireTerm(left);
    requireTerm(right);
    assertInstalled(left);
    assertInstalled(right);
    if (options.budget !== undefined) {
        if (!Number.isSafeInteger(options.budget) || options.budget < 0) {
            throw new GoogologyError('input/out-of-domain', '`budget` must be a non-negative safe integer', {
                params: { budget: options.budget },
            });
        }
        if (options.budget === 0) {
            return {
                status: 'budget_exhausted',
                kind: options.kind ?? (left.system === right.system ? nativeKind(left.system) : 'ordinal-order'),
                rules: [],
                reason: {
                    code: 'budget/exhausted',
                    message: 'a zero budget permits no comparison work; raise `budget` to run the bounded comparison',
                },
            };
        }
    }
    const report = service.compare(
        { system: left.system, term: left.text },
        { system: right.system, term: right.text },
        options.kind,
    );
    const order = mapOrder(report.relation);
    if (report.status === 'decided' && order !== undefined) {
        return {
            status: 'decided',
            kind: service.wireKind(report.kind),
            order,
            comparedIn: report.compared_in === undefined ? undefined : (report.compared_in as SystemId),
            bridge: report.bridge,
            bridges: report.bridges,
            rules: report.rules,
            reasoning: options.details === true ? service.wireReasoning(report.reasoning) : undefined,
        };
    }
    return {
        status: 'undetermined',
        kind: service.wireKind(report.kind),
        rules: report.rules,
        reasoning: options.details === true ? service.wireReasoning(report.reasoning) : undefined,
        reason:
            report.reason ??
            ({ code: 'rule/unavailable', message: 'no rule decided this pair' } as Reason),
    };
}

/** Reads the ordinal rank of one executable term. */
export function rankTerm(
    term: AnyTerm,
    options: { readonly kind?: ComparisonKind; readonly details?: boolean } = {},
): RankResult {
    requireTerm(term);
    assertInstalled(term);
    const report = service.rank(term.system, term.text, options.kind);
    if (report.status === 'exact' && report.value !== undefined) {
        const scale = scaleOf(term.system);
        return {
            status: 'exact',
            kind: service.wireKind(report.kind),
            scale,
            term: makeParsedTerm(scale, report.value),
            value: report.value,
            rules: report.rules,
            reasoning: options.details === true ? service.wireReasoning(report.reasoning) : undefined,
        };
    }
    return {
        status: 'undetermined',
        kind: service.wireKind(report.kind),
        rules: report.rules,
        reasoning: options.details === true ? service.wireReasoning(report.reasoning) : undefined,
        reason:
            report.reason ??
            ({ code: 'rule/unavailable', message: 'no registered rule produced an exact rank' } as Reason),
    };
}

/** Converts one executable term and returns the target term. */
export function convertTerm(
    term: AnyTerm,
    target: SystemId,
    options: { readonly require?: 'ordinal' | 'image'; readonly details?: boolean } = {},
): ConversionResult {
    requireTerm(term);
    assertInstalled(term);
    const report = service.convert({ system: term.system, term: term.text }, target, options.require ?? 'ordinal');
    const steps: ConversionStep[] = (report.steps ?? []).map((step) => ({
        id: step.bridge.id,
        from: step.from,
        to: step.to,
        input: step.input,
        output: step.output,
    }));
    if (report.status === 'converted' && report.result !== undefined) {
        return {
            status: 'converted',
            term: makeParsedTerm(target, report.result.normalized),
            relation: report.relation === 'image' ? 'image' : 'ordinal',
            steps,
            rules: report.rules,
            bridges: report.bridges ?? [],
            reasoning: options.details === true ? service.wireReasoning(report.reasoning) : undefined,
        };
    }
    return {
        status: 'undetermined',
        rules: report.rules,
        steps,
        bridge: report.bridge,
        bridges: report.bridges ?? [],
        reasoning: options.details === true ? service.wireReasoning(report.reasoning) : undefined,
        reason:
            report.reason ??
            ({ code: 'bridge/unregistered', message: 'no registered bridge accepted this term' } as Reason),
    };
}

/** Drives a sampling, continuous or repeated plan through one batch request. */
export function runPlan(
    source: AnyTerm,
    plan: RunPlan,
    options: { readonly budget?: number; readonly signal?: AbortSignal } = {},
): RunResult {
    requireTerm(source);
    assertInstalled(source);
    throwIfAborted(options.signal);
    const budget = checkBudget(options.budget ?? DEFAULT_BUDGET, 'budget');
    if (plan.op === 'fs') {
        for (const index of plan.indices) {
            checkIndex(index);
        }
    }
    const replay: RunPlan =
        plan.op === 'fs'
            ? Object.freeze({ op: 'fs' as const, indices: Object.freeze([...plan.indices]) })
            : plan.op === 'chop'
              ? Object.freeze({ op: 'chop' as const, copies: Object.freeze([...plan.copies]) })
              : Object.freeze({ op: 'step' as const, count: plan.count });
    const report = service.drive(source.system, source.text, {
        op: plan.op,
        mode: plan.op === 'fs' ? 'run' : undefined,
        indices: plan.op === 'fs' ? plan.indices : undefined,
        copies: plan.op === 'chop' ? plan.copies : undefined,
        count: plan.op === 'step' ? plan.count : undefined,
        budget,
    });
    const steps: RunStep[] = report.steps.map((step) => ({
        offset: step.offset,
        input: step.input,
        from: step.from,
        to: step.to,
        rule: step.rule,
        bms: mapBms(step.event?.bms as WireBmsEvent | undefined),
        y: mapY(step.event?.y as WireYEvent | undefined),
        block: mapBlock((step.event?.block ?? step.event?.y) as WireBlockEvent | undefined),
    }));
    return {
        status: report.status as RunStatus,
        op: plan.op,
        ruleset: `${source.system}@${report.version}`,
        plan: replay,
        source,
        current: makeTerm(source.system, source.ruleset, report.current),
        advanced: report.advanced,
        offset: report.offset,
        steps,
        rules: report.rules,
        budget: numericBudget(report.budget),
        reason: report.reason,
    };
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
    if (limit === 0) {
        return {
            system,
            ruleset: `${system}@${installedVersion(system)}`,
            start,
            steps: [],
            finished: false,
            reason: 'step-limit',
        };
    }
    if (system === 'goodstein') {
        const report = service.drive(system, start, { op: 'step', count: limit, budget: DEFAULT_BUDGET });
        const steps: DerivationStep[] = report.steps.map((step, offset) => ({
            index: offset + 1,
            text: step.to,
            from: step.from,
            result: step.to,
            rule: step.rule,
            status: 'expanded',
            ordinalBefore:
                typeof step.event?.ordinal_before === 'string' ? step.event.ordinal_before : undefined,
            ordinalAfter: typeof step.event?.ordinal_after === 'string' ? step.event.ordinal_after : undefined,
        }));
        return {
            system,
            ruleset: `${system}@${report.version}`,
            start,
            steps,
            finished: report.status === 'halted',
            reason:
                report.status === 'halted'
                    ? 'finished'
                    : report.status === 'completed'
                      ? 'step-limit'
                      : 'not-applicable',
        };
    }
    if (system === 'hydra') {
        const copies = Array.from({ length: limit }, (_, offset) => copiesAt(offset + 1));
        const report = service.drive(system, start, { op: 'chop', copies, budget: DEFAULT_BUDGET });
        const steps: DerivationStep[] = report.steps.map((step, offset) => ({
            index: offset + 1,
            text: step.to,
            from: step.from,
            result: step.to,
            rule: step.rule,
            status: 'expanded',
            ordinalBefore:
                typeof step.event?.ordinal_before === 'string' ? step.event.ordinal_before : undefined,
            ordinalAfter: typeof step.event?.ordinal_after === 'string' ? step.event.ordinal_after : undefined,
        }));
        return {
            system,
            ruleset: `${system}@${report.version}`,
            start,
            steps,
            finished: report.status === 'halted',
            reason:
                report.status === 'halted'
                    ? 'finished'
                    : report.status === 'completed'
                      ? 'step-limit'
                      : 'not-applicable',
        };
    }
    throw new GoogologyError('rule/not-applicable', `the \`${system}\` system has no bounded derivation driver`, {
        params: { system },
    });
}

function derivationInvalid(message: string, params?: Readonly<Record<string, unknown>>): never {
    throw new GoogologyError('diagram/invalid-option', message, params === undefined ? undefined : { params });
}

/** Validates one recorded derivation chain without parsing terms or rerunning rules. */
export function validateDerivationTrace(value: unknown): DerivationTrace {
    if (typeof value !== 'object' || value === null || Array.isArray(value)) {
        derivationInvalid('a derivation trace must be an object');
    }
    const raw = value as Record<string, unknown>;
    if (raw.schema !== undefined && raw.schema !== 1) {
        derivationInvalid('a derivation record must have schema 1', { field: 'schema', value: String(raw.schema) });
    }
    const system = raw.system;
    if (system !== 'goodstein' && system !== 'hydra') {
        derivationInvalid('a derivation trace only supports `goodstein` and `hydra`', {
            field: 'system',
            value: String(system),
        });
    }
    const expectedRuleset = `${system}@${installedVersion(system)}`;
    if (typeof raw.ruleset !== 'string' || raw.ruleset !== expectedRuleset) {
        derivationInvalid(`a ${system} derivation record must pin ruleset \`${expectedRuleset}\``, {
            field: 'ruleset',
            value: String(raw.ruleset),
        });
    }
    if (typeof raw.start !== 'string' || raw.start.length === 0) {
        derivationInvalid('a derivation trace needs a non-empty `start`', { field: 'start' });
    }
    const start = raw.start;
    const finished = raw.finished;
    if (typeof finished !== 'boolean') {
        derivationInvalid('the derivation trace field `finished` must be a boolean', { field: 'finished' });
    }
    const reason = raw.reason;
    if (reason !== 'finished' && reason !== 'step-limit' && reason !== 'not-applicable') {
        derivationInvalid('the derivation trace field `reason` is not a recognized stop reason', {
            field: 'reason',
            value: String(reason),
        });
    }
    if (finished !== (reason === 'finished')) {
        derivationInvalid('the derivation trace `finished` flag must agree with `reason`', {
            field: 'reason',
            value: reason,
        });
    }
    if (!Array.isArray(raw.steps) || raw.steps.length === 0) {
        derivationInvalid('a derivation trace must contain at least one step', { field: 'steps' });
    }
    const expectedRule = `${system}/step@1`;
    const steps: DerivationStep[] = [];
    let previous = start;
    for (let offset = 0; offset < raw.steps.length; offset += 1) {
        const rawStep: unknown = raw.steps[offset];
        const where = `steps[${offset}]`;
        if (typeof rawStep !== 'object' || rawStep === null || Array.isArray(rawStep)) {
            derivationInvalid(`${where} must be an object`, { field: where });
        }
        const step = rawStep as Record<string, unknown>;
        if (typeof step.index !== 'number' || !Number.isSafeInteger(step.index) || step.index !== offset + 1) {
            derivationInvalid(`${where}.index must be the next contiguous one-based step number ${offset + 1}`, {
                field: `${where}.index`,
                value: String(step.index),
            });
        }
        if (typeof step.from !== 'string' || step.from.length === 0) {
            derivationInvalid(`${where}.from must be a non-empty string`, { field: `${where}.from` });
        }
        if (step.from !== previous) {
            derivationInvalid(`${where}.from must continue the previous term`, {
                field: `${where}.from`,
                expected: previous,
                value: step.from,
            });
        }
        if (typeof step.result !== 'string' || step.result.length === 0) {
            derivationInvalid(`${where}.result must be a non-empty string`, { field: `${where}.result` });
        }
        if (step.text !== step.result) {
            derivationInvalid(`${where}.text must equal steps[${offset}].result`, {
                field: `${where}.text`,
                expected: step.result,
                value: String(step.text),
            });
        }
        if (step.rule !== expectedRule) {
            derivationInvalid(`${where}.rule must cite \`${expectedRule}\``, {
                field: `${where}.rule`,
                expected: expectedRule,
                value: String(step.rule),
            });
        }
        if (step.status !== 'expanded') {
            derivationInvalid(`${where}.status must be expanded; stop information belongs in the trace reason`, {
                field: `${where}.status`,
                value: String(step.status),
            });
        }
        if (step.ordinalBefore !== undefined && typeof step.ordinalBefore !== 'string') {
            derivationInvalid(`${where}.ordinalBefore must be a string when present`, {
                field: `${where}.ordinalBefore`,
            });
        }
        if (step.ordinalAfter !== undefined && typeof step.ordinalAfter !== 'string') {
            derivationInvalid(`${where}.ordinalAfter must be a string when present`, {
                field: `${where}.ordinalAfter`,
            });
        }
        const result = step.result;
        steps.push({
            index: step.index,
            text: result,
            from: step.from,
            result,
            rule: expectedRule,
            status: 'expanded',
            ...(step.ordinalBefore === undefined ? {} : { ordinalBefore: step.ordinalBefore }),
            ...(step.ordinalAfter === undefined ? {} : { ordinalAfter: step.ordinalAfter }),
        });
        previous = result;
    }
    return { system, ruleset: expectedRuleset, start, steps, finished, reason };
}

/** Wraps one derivation trace in the versioned saved-record envelope. */
export function toDerivationTraceRecord(trace: DerivationTrace): DerivationTraceRecord {
    const validated = validateDerivationTrace(trace);
    return { schema: 1, ...validated };
}

/** Parses and strictly validates a saved derivation trace record. */
export function parseDerivationTraceRecord(value: unknown): DerivationTraceRecord {
    if (typeof value !== 'object' || value === null || Array.isArray(value)) {
        derivationInvalid('a derivation record must be a JSON object');
    }
    if ((value as Record<string, unknown>).schema !== 1) {
        derivationInvalid('a derivation record must have schema 1', {
            field: 'schema',
            value: String((value as Record<string, unknown>).schema),
        });
    }
    const validated = validateDerivationTrace(value);
    return { schema: 1, ...validated };
}

function expansionInvalid(message: string, params?: Readonly<Record<string, unknown>>): never {
    throw new GoogologyError('diagram/invalid-option', message, params === undefined ? undefined : { params });
}

/** Parses and strictly validates a saved continuous expansion trace record. */
export function parseExpansionTraceRecord(value: unknown): ExpansionTraceRecord {
    if (typeof value !== 'object' || value === null || Array.isArray(value)) {
        expansionInvalid('an expansion record must be a JSON object');
    }
    const raw = value as Record<string, unknown>;
    if (raw.schema !== 1) {
        expansionInvalid('an expansion record must have schema 1', { field: 'schema', value: String(raw.schema) });
    }
    const system = normalizeSystemId(raw.system);
    if (system === undefined) {
        expansionInvalid('an expansion record needs a registered `system`', { field: 'system', value: String(raw.system) });
    }
    if (system === 'nat' || system === 'goodstein') {
        expansionInvalid(`the \`${system}\` system has no fundamental-sequence record`, {
            field: 'system',
            value: system,
        });
    }
    const expectedRuleset = `${system}@${installedVersion(system)}`;
    if (raw.ruleset !== expectedRuleset) {
        expansionInvalid(`a ${system} expansion record must pin ruleset \`${expectedRuleset}\``, {
            field: 'ruleset',
            value: String(raw.ruleset),
        });
    }
    if (typeof raw.source !== 'string' || raw.source.length === 0) {
        expansionInvalid('an expansion trace needs a non-empty `source`', { field: 'source' });
    }
    const source = raw.source;
    if (!Array.isArray(raw.steps) || raw.steps.length === 0) {
        expansionInvalid('an expansion trace must contain at least one step', { field: 'steps' });
    }
    const steps: ExpansionStepRecord[] = [];
    let previous = source;
    let observationIndex: string | undefined;
    for (let offset = 0; offset < raw.steps.length; offset += 1) {
        const rawStep: unknown = raw.steps[offset];
        const where = `steps[${offset}]`;
        if (typeof rawStep !== 'object' || rawStep === null || Array.isArray(rawStep)) {
            expansionInvalid(`${where} must be an object`, { field: where });
        }
        const step = rawStep as Record<string, unknown>;
        if (typeof step.index !== 'string' || !/^(0|[1-9]\d*)$/.test(step.index)) {
            expansionInvalid(`${where}.index must be a canonical non-negative u64 decimal string`, {
                field: `${where}.index`,
                value: String(step.index),
            });
        }
        let parsedIndex: bigint;
        try {
            parsedIndex = BigInt(step.index);
        } catch {
            expansionInvalid(`${where}.index must be a non-negative u64 decimal string`, {
                field: `${where}.index`,
                value: step.index,
            });
        }
        if (parsedIndex > 0xffff_ffff_ffff_ffffn) {
            expansionInvalid(`${where}.index must fit in an unsigned 64-bit observation index`, {
                field: `${where}.index`,
                value: step.index,
            });
        }
        if (observationIndex === undefined) {
            observationIndex = step.index;
        } else if (step.index !== observationIndex) {
            expansionInvalid(`${where}.index must keep the trace observation index ${observationIndex}`, {
                field: `${where}.index`,
                expected: observationIndex,
                value: step.index,
            });
        }
        if (typeof step.from !== 'string' || step.from.length === 0) {
            expansionInvalid(`${where}.from must be a non-empty string`, { field: `${where}.from` });
        }
        if (step.from !== previous) {
            expansionInvalid(`${where}.from must continue the previous recorded term`, {
                field: `${where}.from`,
                expected: previous,
                value: step.from,
            });
        }
        const status = step.status;
        if (status === 'expanded') {
            if (typeof step.result !== 'string' || step.result.length === 0) {
                expansionInvalid(`${where}.result must be a non-empty string for an expanded step`, {
                    field: `${where}.result`,
                });
            }
            if (typeof step.rule !== 'string' || step.rule.length === 0) {
                expansionInvalid(`${where}.rule must cite a registered fundamental-sequence rule`, {
                    field: `${where}.rule`,
                    value: String(step.rule),
                });
            }
            const registered = service
                .rules()
                .some(
                    (rule) =>
                        rule.id === step.rule &&
                        rule.system === system &&
                        rule.id.startsWith(`${system}/fundamental-sequence@`),
                );
            if (!registered) {
                expansionInvalid(`${where}.rule must cite a registered ${system} fundamental-sequence rule`, {
                    field: `${where}.rule`,
                    value: step.rule,
                });
            }
            steps.push({
                index: step.index,
                from: step.from,
                result: step.result,
                rule: step.rule,
                status,
            });
            previous = step.result;
        } else if (status === 'not-applicable' || status === 'budget-exhausted' || status === 'cancelled' || status === 'resource-limit') {
            if (offset + 1 !== raw.steps.length) {
                expansionInvalid(`${where}.status must be the last step of an expansion trace`, {
                    field: `${where}.status`,
                    value: status,
                });
            }
            if (step.result !== undefined) {
                expansionInvalid(`${where}.result must be absent on a stop record`, { field: `${where}.result` });
            }
            if (step.rule !== undefined) {
                expansionInvalid(`${where}.rule must be absent on a stop record`, { field: `${where}.rule` });
            }
            steps.push({ index: step.index, from: step.from, status });
        } else {
            expansionInvalid(
                `${where}.status must be expanded, not-applicable, budget-exhausted, cancelled or resource-limit`,
                { field: `${where}.status`, value: String(status) },
            );
        }
    }
    return { schema: 1, system, ruleset: expectedRuleset, source, steps };
}

/** Wraps one continuous expansion trace in the versioned saved-record envelope. */
export function toExpansionTraceRecord(trace: ExpansionTrace): ExpansionTraceRecord {
    if (typeof trace !== 'object' || trace === null || !Array.isArray(trace.steps)) {
        expansionInvalid('`toExpansionTraceRecord` expects a recorded expansion trace');
    }
    const steps = trace.steps.map((step, offset): ExpansionStepRecord => {
        if (typeof step.index !== 'bigint' || step.index < 0n || step.index > 0xffff_ffff_ffff_ffffn) {
            expansionInvalid(`steps[${offset}].index must be a non-negative u64 bigint`, {
                field: `steps[${offset}].index`,
                value: String(step.index),
            });
        }
        return {
            index: step.index.toString(),
            from: step.from,
            status: step.status,
            ...(step.result === undefined ? {} : { result: step.result }),
            ...(step.rule === undefined ? {} : { rule: step.rule }),
        };
    });
    return parseExpansionTraceRecord({
        schema: 1,
        system: trace.system,
        ruleset: trace.ruleset,
        source: trace.source,
        steps,
    });
}

const SAMPLING_STOP_CODES: ReadonlySet<string> = new Set([
    'budget/exhausted',
    'rule/not-applicable',
    'operation/aborted',
    'resource/output-limit',
]);

const SAMPLING_CANDIDATE_RELATIONS: ReadonlySet<string> = new Set(['less', 'equal', 'greater', 'unknown']);

function samplingInvalid(where: string, message: string, params: Readonly<Record<string, unknown>> = {}): never {
    expansionInvalid(message, { field: where, ...params });
}

function samplingObject(raw: unknown, where: string): Record<string, unknown> {
    if (typeof raw !== 'object' || raw === null || Array.isArray(raw)) {
        samplingInvalid(where, `${where} must be a JSON object`);
    }
    return raw as Record<string, unknown>;
}

function samplingString(raw: unknown, where: string): string {
    if (typeof raw !== 'string') {
        samplingInvalid(where, `${where} must be a string`, { value: String(raw) });
    }
    return raw;
}

function samplingNonEmptyString(raw: unknown, where: string): string {
    const value = samplingString(raw, where);
    if (value.length === 0) {
        samplingInvalid(where, `${where} must be a non-empty string`);
    }
    return value;
}

function samplingStringArray(raw: unknown, where: string): readonly string[] {
    if (!Array.isArray(raw) || raw.some((item) => typeof item !== 'string')) {
        samplingInvalid(where, `${where} must be an array of strings`);
    }
    return [...(raw as string[])];
}

function samplingOptionalString(raw: unknown, where: string): string | undefined {
    return raw === undefined ? undefined : samplingString(raw, where);
}

function samplingOptionalStringArray(raw: unknown, where: string): readonly string[] | undefined {
    return raw === undefined ? undefined : samplingStringArray(raw, where);
}

function samplingNonNegativeInteger(raw: unknown, where: string): number {
    if (typeof raw !== 'number' || !Number.isSafeInteger(raw) || raw < 0) {
        samplingInvalid(where, `${where} must be a non-negative safe integer`);
    }
    return raw;
}

function samplingOptionalNonNegativeInteger(raw: unknown, where: string): number | undefined {
    return raw === undefined ? undefined : samplingNonNegativeInteger(raw, where);
}

function samplingCanonicalU64(raw: unknown, where: string): string {
    if (typeof raw !== 'string' || !/^(0|[1-9]\d*)$/.test(raw)) {
        samplingInvalid(where, `${where} must be a canonical non-negative u64 decimal string`, {
            value: String(raw),
        });
    }
    const parsed = BigInt(raw);
    if (parsed > 0xffff_ffff_ffff_ffffn) {
        samplingInvalid(where, `${where} must fit in an unsigned 64-bit integer`, { value: raw });
    }
    return raw;
}

function samplingEncodeU64(value: bigint, where: string): string {
    if (typeof value !== 'bigint' || value < 0n || value > 0xffff_ffff_ffff_ffffn) {
        samplingInvalid(where, `${where} must be a non-negative u64 bigint`, { value: String(value) });
    }
    return value.toString();
}

function samplingRuleRegistered(system: SystemId, rule: string): boolean {
    return service
        .rules()
        .some(
            (registered) =>
                registered.id === rule &&
                registered.system === system &&
                registered.id.startsWith(`${system}/fundamental-sequence@`),
        );
}

function parseSamplingAscended(raw: unknown, where: string): readonly AscendedCell[] {
    if (!Array.isArray(raw)) {
        samplingInvalid(where, `${where} must be an array of ascended cells`);
    }
    return raw.map((item, offset) => {
        const cellWhere = `${where}[${offset}]`;
        const cell = samplingObject(item, cellWhere);
        return {
            column: samplingNonNegativeInteger(cell.column, `${cellWhere}.column`),
            row: samplingNonNegativeInteger(cell.row, `${cellWhere}.row`),
        };
    });
}

function parseSamplingCandidates(raw: unknown, where: string): readonly BlockCandidate[] {
    if (!Array.isArray(raw)) {
        samplingInvalid(where, `${where} must be an array of candidates`);
    }
    return raw.map((item, offset) => {
        const candidateWhere = `${where}[${offset}]`;
        const candidate = samplingObject(item, candidateWhere);
        if (typeof candidate.accepted !== 'boolean') {
            samplingInvalid(`${candidateWhere}.accepted`, `${candidateWhere}.accepted must be a boolean`);
        }
        let relation: CandidateRelation | undefined;
        if (candidate.relation !== undefined) {
            if (typeof candidate.relation !== 'string' || !SAMPLING_CANDIDATE_RELATIONS.has(candidate.relation)) {
                samplingInvalid(`${candidateWhere}.relation`, `${candidateWhere}.relation must be less, equal, greater or unknown`, {
                    value: String(candidate.relation),
                });
            }
            relation = candidate.relation as CandidateRelation;
        }
        return {
            column: samplingNonNegativeInteger(candidate.column, `${candidateWhere}.column`),
            value: samplingNonEmptyString(candidate.value, `${candidateWhere}.value`),
            accepted: candidate.accepted,
            ...(relation === undefined ? {} : { relation }),
        };
    });
}

function parseBmsRecord(raw: unknown, where: string, term: string): BmsExpansionRecord {
    const record = samplingObject(raw, where);
    const result = samplingNonEmptyString(record.result, `${where}.result`);
    if (result !== term) {
        samplingInvalid(`${where}.result`, `${where}.result must match the sampling entry term`, {
            expected: term,
            value: result,
        });
    }
    const activeRow = samplingOptionalNonNegativeInteger(record.activeRow, `${where}.activeRow`);
    const delta = samplingOptionalStringArray(record.delta, `${where}.delta`);
    const ascended = record.ascended === undefined ? undefined : parseSamplingAscended(record.ascended, `${where}.ascended`);
    return {
        root: samplingNonNegativeInteger(record.root, `${where}.root`),
        good: samplingStringArray(record.good, `${where}.good`),
        bad: samplingStringArray(record.bad, `${where}.bad`),
        copies: samplingCanonicalU64(record.copies, `${where}.copies`),
        added: samplingStringArray(record.added, `${where}.added`),
        result,
        ...(activeRow === undefined ? {} : { activeRow }),
        ...(delta === undefined ? {} : { delta }),
        ...(ascended === undefined ? {} : { ascended }),
    };
}

function parseYRecord(raw: unknown, where: string, term: string): YExpansionRecord {
    const record = samplingObject(raw, where);
    const result = samplingNonEmptyString(record.result, `${where}.result`);
    if (result !== term) {
        samplingInvalid(`${where}.result`, `${where}.result must match the sampling entry term`, {
            expected: term,
            value: result,
        });
    }
    const removed = samplingOptionalString(record.removed, `${where}.removed`);
    const candidates =
        record.candidates === undefined ? undefined : parseSamplingCandidates(record.candidates, `${where}.candidates`);
    return {
        root: samplingNonNegativeInteger(record.root, `${where}.root`),
        activeRow: samplingNonNegativeInteger(record.activeRow, `${where}.activeRow`),
        width: samplingNonNegativeInteger(record.width, `${where}.width`),
        good: samplingStringArray(record.good, `${where}.good`),
        bad: samplingStringArray(record.bad, `${where}.bad`),
        copies: samplingCanonicalU64(record.copies, `${where}.copies`),
        head: samplingNonEmptyString(record.head, `${where}.head`),
        added: samplingStringArray(record.added, `${where}.added`),
        result,
        ...(removed === undefined ? {} : { removed }),
        ...(candidates === undefined ? {} : { candidates }),
    };
}

function parseBlockRecord(raw: unknown, where: string, term: string, system: SystemId): BlockExpansionRecord {
    const record = samplingObject(raw, where);
    const result = samplingNonEmptyString(record.result, `${where}.result`);
    if (result !== term) {
        samplingInvalid(`${where}.result`, `${where}.result must match the sampling entry term`, {
            expected: term,
            value: result,
        });
    }
    let rule: string | undefined;
    if (record.rule !== undefined) {
        rule = samplingNonEmptyString(record.rule, `${where}.rule`);
        if (!samplingRuleRegistered(system, rule)) {
            samplingInvalid(`${where}.rule`, `${where}.rule must cite a registered ${system} fundamental-sequence rule`, {
                value: rule,
            });
        }
    }
    const root = samplingOptionalNonNegativeInteger(record.root, `${where}.root`);
    const activeRow = samplingOptionalNonNegativeInteger(record.activeRow, `${where}.activeRow`);
    const width = samplingOptionalNonNegativeInteger(record.width, `${where}.width`);
    const head = samplingOptionalString(record.head, `${where}.head`);
    const removed = samplingOptionalString(record.removed, `${where}.removed`);
    return {
        ...(rule === undefined ? {} : { rule }),
        ...(root === undefined ? {} : { root }),
        ...(activeRow === undefined ? {} : { activeRow }),
        ...(width === undefined ? {} : { width }),
        good: samplingStringArray(record.good, `${where}.good`),
        bad: samplingStringArray(record.bad, `${where}.bad`),
        copies: samplingCanonicalU64(record.copies, `${where}.copies`),
        ...(head === undefined ? {} : { head }),
        ...(removed === undefined ? {} : { removed }),
        added: samplingStringArray(record.added, `${where}.added`),
        delta: samplingStringArray(record.delta, `${where}.delta`),
        ascended: parseSamplingAscended(record.ascended, `${where}.ascended`),
        result,
        candidates: parseSamplingCandidates(record.candidates, `${where}.candidates`),
    };
}

function parseSamplingStop(raw: unknown, where: string): SamplingStopRecord | undefined {
    if (raw === undefined) {
        return undefined;
    }
    const stop = samplingObject(raw, where);
    if (typeof stop.code !== 'string' || !SAMPLING_STOP_CODES.has(stop.code)) {
        samplingInvalid(`${where}.code`, `${where}.code must be budget/exhausted, rule/not-applicable, operation/aborted or resource/output-limit`, {
            value: String(stop.code),
        });
    }
    const message = samplingNonEmptyString(stop.message, `${where}.message`);
    const atIndex = stop.atIndex === undefined ? undefined : samplingCanonicalU64(stop.atIndex, `${where}.atIndex`);
    return {
        code: stop.code,
        message,
        ...(atIndex === undefined ? {} : { atIndex }),
    };
}

/** Number of entries in one BM4 column; one-row primitive matrices count as one row. */
function bmsRows(text: string): number {
    const column = /\(([^()]*)\)/.exec(text);
    if (column === null || column[1].trim().length === 0) {
        return 0;
    }
    return column[1].split(',').length;
}

/** Check the saved word boundaries without executing the requested operation. */
function validateYBlock(
    record: StoredSplit,
    system: SystemId,
    source: string,
    index: string,
    where: string,
): void {
    const copies = BigInt(record.copies);
    const input = source.split(',');
    const last = input.pop();
    const output = record.result === '0' ? [] : record.result.split(',');
    const width = record.width;
    if (width === undefined || (width === 0 ? copies !== 0n : copies !== BigInt(index))) {
        samplingInvalid(where, `${where}.copies or width contradicts the selected index`);
    }
    if (BigInt(output.length - input.length) !== copies * BigInt(width) || input.some((x, i) => output[i] !== x)) {
        samplingInvalid(where, `${where}.result contradicts the retained prefix or copy count`);
    }
    if (system === '0-y' && copies > 0n) {
        // This split describes the final tape, including earlier rounds in good.
        if (record.head === undefined || record.removed === undefined || record.root !== record.good.length - 1 ||
            width !== record.bad.length + 1 || width !== record.added.length + 1) {
            samplingInvalid(where, `${where} has an inconsistent last-round 0-y split`);
        }
        const tape = [...record.good, ...record.bad, record.head, ...record.added];
        const digit = (token: string) => token === '()' ? '1' : /^\(([1-9][0-9]*)(?:,[1-9][0-9]*)*\)$/.exec(token)?.[1];
        if (digit(record.removed) === undefined || tape.length !== output.length || tape.some((token, i) => digit(token) !== output[i])) {
            samplingInvalid(where, `${where} has an invalid pending tail or tape inconsistent with the result`);
        }
    } else if (record.head !== undefined || record.removed !== last || width !== record.bad.length ||
        (width > 0 && record.root !== record.good.length) || (width === 0 && record.root !== undefined) ||
        [...record.good, ...record.bad].join(',') !== input.join(',') || record.added.join(',') !== output.slice(input.length).join(',')) {
        samplingInvalid(where, `${where} contradicts the original word or its added columns`);
    }
}

type StoredSplit = Pick<BlockExpansionRecord, 'good' | 'bad' | 'added' | 'width' | 'head' | 'root' | 'activeRow' | 'removed' | 'result'> & {
    readonly copies: string | bigint;
};

// A saved output may suppress all-zero bottom rows. Compare the recorded
// columns at their original height without re-running the expansion.
function matchesBmsOutput(columns: readonly string[], result: string, height: number): boolean {
    const visible = result.match(/\([^()]*\)/g) ?? [];
    if (visible.join('') !== result || visible.length !== columns.length) return false;
    const rows = bmsRows(result);
    if (rows > height || height > 16) return false;
    const padding = Array<string>(height - rows).fill('0');
    let lastNonzero = rows === 0;
    for (const [i, token] of visible.entries()) {
        const values = token === '()' ? [] : token.slice(1, -1).split(',');
        if (values.length !== rows || '(' + [...values, ...padding].join(',') + ')' !== columns[i]) return false;
        if (values[rows - 1] !== '0') lastNonzero = true;
    }
    return lastNonzero;
}

/** Structural checks shared by run records and saved samples. */
export function validateBlockRecord(
    record: StoredSplit,
    system: SystemId,
    source: string,
    index: string,
    rule: string,
    where: string,
): void {
    if (!samplingRuleRegistered(system, rule)) samplingInvalid(where, where + ' carries an unrelated rule');
    if (system === '0-y' || system === '1-y' || system === 'w-y') {
        validateYBlock(record, system, source, index, where);
        return;
    }
    if (system !== 'prss' && system !== 'pss' && system !== 'bms') {
        samplingInvalid(where, where + ' cannot carry a block');
    }
    if ((record.root !== undefined && record.root > record.good.length) ||
        (record.bad.length > 0 && record.root !== record.good.length)) {
        samplingInvalid(where + '.root', where + ' root disagrees with its retained prefix');
    }
    const height = bmsRows(source);
    if (system === 'bms' && rule !== 'bms/fundamental-sequence@' + (height >= 2 ? '2' : '1')) {
        samplingInvalid(where + '.rule', where + ' rule disagrees with the input matrix height');
    }
    if (system === 'bms' && record.activeRow !== undefined && record.activeRow >= height) {
        samplingInvalid(where + '.activeRow', where + ' activeRow points outside the input matrix');
    }
    const copies = BigInt(record.copies);
    if (copies !== (record.bad.length ? BigInt(index) + 1n : 0n) || BigInt(record.added.length) !== BigInt(record.bad.length) * copies) {
        samplingInvalid(where + '.copies', where + ' copies disagree with the selected index or added columns');
    }
    const original = system === 'prss' ? source.split(',') : source.match(/\([^()]*\)/g) ?? [];
    const removed = original.pop();
    const prefix = [...record.good, ...record.bad];
    if ((record.removed !== undefined && record.removed !== removed) || prefix.length !== original.length ||
        prefix.some((column, i) => column !== original[i])) {
        samplingInvalid(where, where + ' contradicts its source columns');
    }
    const columns = [...record.good, ...record.added];
    const valid = system === 'bms' ? matchesBmsOutput(columns, record.result, height)
        : record.result === (columns.join(system === 'prss' ? ',' : '') || '0');
    if (!valid) samplingInvalid(where + '.result', where + ' result contradicts its good and added columns');
}

/** Parses and strictly validates a saved fundamental-sequence sampling record. */
export function parseSamplingRecord(value: unknown): SamplingRecord {
    if (typeof value !== 'object' || value === null || Array.isArray(value)) {
        samplingInvalid('sampling', 'a sampling record must be a JSON object');
    }
    const raw = value as Record<string, unknown>;
    if (raw.schema !== 1) {
        samplingInvalid('schema', 'a sampling record must have schema 1', { value: String(raw.schema) });
    }
    const system = normalizeSystemId(raw.system);
    if (system === undefined) {
        samplingInvalid('system', 'a sampling record needs a registered `system`', { value: String(raw.system) });
    }
    if (system === 'nat' || system === 'goodstein') {
        samplingInvalid(`system`, `the \`${system}\` system has no fundamental-sequence sampling record`, {
            value: system,
        });
    }
    const expectedRuleset = `${system}@${installedVersion(system)}`;
    if (raw.ruleset !== expectedRuleset) {
        samplingInvalid('ruleset', `a ${system} sampling record must pin ruleset \`${expectedRuleset}\``, {
            value: String(raw.ruleset),
        });
    }
    const source = samplingNonEmptyString(raw.source, 'source');
    if (typeof raw.truncated !== 'boolean') {
        samplingInvalid('truncated', 'a sampling record must carry a boolean `truncated`');
    }
    if (!Array.isArray(raw.entries)) {
        samplingInvalid('entries', 'a sampling record must contain an `entries` array');
    }
    const stop = parseSamplingStop(raw.stop, 'stop');
    if (raw.entries.length === 0 && stop === undefined) {
        samplingInvalid('entries', 'a sampling record needs at least one entry or a recorded stop');
    }
    let firstRule: string | undefined;
    const entries: SamplingEntryRecord[] = raw.entries.map((item, offset) => {
        const where = `entries[${offset}]`;
        const entry = samplingObject(item, where);
        const index = samplingCanonicalU64(entry.index, `${where}.index`);
        const term = samplingNonEmptyString(entry.term, `${where}.term`);
        const rule = samplingNonEmptyString(entry.rule, `${where}.rule`);
        if (!samplingRuleRegistered(system, rule)) {
            samplingInvalid(`${where}.rule`, `${where}.rule must cite a registered ${system} fundamental-sequence rule`, {
                value: rule,
            });
        }
        if (system === 'bms') {
            const expectedRule = `bms/fundamental-sequence@${bmsRows(source) >= 2 ? 2 : 1}`;
            if (rule !== expectedRule) {
                samplingInvalid(`${where}.rule`, `${where}.rule must match the ${bmsRows(source)}-row input matrix height`, {
                    expected: expectedRule,
                    value: rule,
                });
            }
        }
        firstRule ??= rule;
        if (rule !== firstRule) {
            samplingInvalid(where + '.rule', 'one sampling record fixes one rule setting; got ' + firstRule + ', ' + rule, {
                expected: firstRule,
                value: rule,
            });
        }
        const bms = entry.bms === undefined ? undefined : parseBmsRecord(entry.bms, `${where}.bms`, term);
        const y = entry.y === undefined ? undefined : parseYRecord(entry.y, `${where}.y`, term);
        const block = entry.block === undefined ? undefined : parseBlockRecord(entry.block, `${where}.block`, term, system);
        if (block !== undefined) {
            validateBlockRecord(block, system, source, index, rule, where + '.block');
        }
        if (bms !== undefined) {
            if (system !== 'bms') samplingInvalid(where, 'a BMS snapshot requires the bms system');
            validateBlockRecord(bms, system, source, index, rule, where + '.bms');
        }
        if (y !== undefined) {
            if (system !== '0-y') samplingInvalid(where, 'a Y tape requires the 0-y system');
            validateYBlock(y, system, source, index, where + '.y');
            if (block && (block.removed !== y.removed || block.activeRow !== y.activeRow || block.head !== y.head ||
                (['good', 'bad', 'added', 'candidates'] as const).some(
                    (key) => JSON.stringify(block[key]) !== JSON.stringify(y[key] ?? []),
                ))) {
                samplingInvalid(where, where + ' carries conflicting y and block records');
            }
        }
        return {
            index,
            term,
            rule,
            ...(bms === undefined ? {} : { bms }),
            ...(y === undefined ? {} : { y }),
            ...(block === undefined ? {} : { block }),
        };
    });
    for (const [offset, entry] of entries.entries()) {
        if (entry.block?.rule !== undefined && entry.block.rule !== entry.rule) {
            samplingInvalid('entries[' + offset + '].block.rule', 'the block rule contradicts its sampling entry');
        }
    }
    return {
        schema: 1,
        system,
        ruleset: expectedRuleset,
        source,
        entries,
        truncated: raw.truncated,
        ...(stop === undefined ? {} : { stop }),
    };
}

function toBmsRecord(snapshot: BmsExpansion, where: string): BmsExpansionRecord {
    return {
        root: snapshot.root,
        good: [...snapshot.good],
        bad: [...snapshot.bad],
        copies: samplingEncodeU64(snapshot.copies, `${where}.copies`),
        added: [...snapshot.added],
        result: snapshot.result,
        ...(snapshot.activeRow === undefined ? {} : { activeRow: snapshot.activeRow }),
        ...(snapshot.delta === undefined ? {} : { delta: [...snapshot.delta] }),
        ...(snapshot.ascended === undefined
            ? {}
            : { ascended: snapshot.ascended.map((cell) => ({ column: cell.column, row: cell.row })) }),
    };
}

function toYRecord(snapshot: YExpansion, where: string): YExpansionRecord {
    return {
        root: snapshot.root,
        activeRow: snapshot.activeRow,
        width: snapshot.width,
        good: [...snapshot.good],
        bad: [...snapshot.bad],
        copies: samplingEncodeU64(snapshot.copies, `${where}.copies`),
        head: snapshot.head,
        added: [...snapshot.added],
        result: snapshot.result,
        ...(snapshot.removed === undefined ? {} : { removed: snapshot.removed }),
        ...(snapshot.candidates === undefined ? {} : { candidates: snapshot.candidates.map((candidate) => ({ ...candidate })) }),
    };
}

function toBlockRecord(snapshot: BlockExpansion, where: string): BlockExpansionRecord {
    return {
        ...(snapshot.rule === undefined ? {} : { rule: snapshot.rule }),
        ...(snapshot.root === undefined ? {} : { root: snapshot.root }),
        ...(snapshot.activeRow === undefined ? {} : { activeRow: snapshot.activeRow }),
        ...(snapshot.width === undefined ? {} : { width: snapshot.width }),
        good: [...snapshot.good],
        bad: [...snapshot.bad],
        copies: samplingEncodeU64(snapshot.copies, `${where}.copies`),
        ...(snapshot.head === undefined ? {} : { head: snapshot.head }),
        ...(snapshot.removed === undefined ? {} : { removed: snapshot.removed }),
        added: [...snapshot.added],
        delta: [...snapshot.delta],
        ascended: snapshot.ascended.map((cell) => ({ column: cell.column, row: cell.row })),
        result: snapshot.result,
        candidates: snapshot.candidates.map((candidate) => ({ ...candidate })),
    };
}

/** Wraps one recorded sampling result in the versioned JSON record envelope. */
export function toSamplingRecord(sampling: Sampling<OrdinalTerm>): SamplingRecord {
    if (
        typeof sampling !== 'object' ||
        sampling === null ||
        typeof sampling.ruleset !== 'string' ||
        typeof sampling.truncated !== 'boolean' ||
        typeof sampling.source !== 'object' ||
        sampling.source === null ||
        typeof sampling.source.text !== 'string' ||
        typeof sampling.source.system !== 'string' ||
        !Array.isArray(sampling.entries)
    ) {
        samplingInvalid('sampling', '`toSamplingRecord` expects a recorded sampling result');
    }
    const entries = sampling.entries.map((entry, offset): SamplingEntryRecord => {
        const where = `entries[${offset}]`;
        if (typeof entry !== 'object' || entry === null || typeof entry.term !== 'object' || entry.term === null) {
            samplingInvalid(where, `${where} must be a recorded sample entry`);
        }
        if (typeof entry.rule !== 'string' || entry.rule.length === 0) {
            samplingInvalid(`${where}.rule`, `${where}.rule must cite a registered fundamental-sequence rule`);
        }
        const entryRecord: SamplingEntryRecord = {
            index: samplingEncodeU64(entry.index, `${where}.index`),
            term: samplingNonEmptyString(entry.term.text, `${where}.term`),
            rule: entry.rule,
            ...(entry.bms === undefined ? {} : { bms: toBmsRecord(entry.bms, `${where}.bms`) }),
            ...(entry.y === undefined ? {} : { y: toYRecord(entry.y, `${where}.y`) }),
            ...(entry.block === undefined ? {} : { block: toBlockRecord(entry.block, `${where}.block`) }),
        };
        return entryRecord;
    });
    const stop: SamplingStopRecord | undefined =
        sampling.stop === undefined
            ? undefined
            : {
                  code: sampling.stop.code,
                  message: sampling.stop.message,
                  ...(sampling.stop.atIndex === undefined
                      ? {}
                      : { atIndex: samplingEncodeU64(sampling.stop.atIndex, 'stop.atIndex') }),
              };
    return parseSamplingRecord({
        schema: 1,
        system: sampling.source.system,
        ruleset: sampling.ruleset,
        source: sampling.source.text,
        entries,
        truncated: sampling.truncated,
        ...(stop === undefined ? {} : { stop }),
    });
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

function texOf(system: SystemId, text: string): string {
    return service.tex(system, text);
}

function alignedTex(lines: readonly string[]): string {
    return `\\begin{aligned}\n${lines.join(' \\\\\n')}\n\\end{aligned}`;
}

/** BM4 split as it appears inside a drive event: `copies` stays a decimal string. */
type WireBmsEvent =
    & Omit<WireBmsExpansion, 'copies'>
    & { readonly copies: bigint | string }
    & {
        readonly parent?: number
        readonly root?: number
        readonly active_row?: string | number | null
        readonly activeRow?: number | null
        readonly delta?: readonly string[] | null
        readonly ascended?: readonly (readonly boolean[])[] | readonly AscendedCell[] | null
    };

/** Drive events carry the ascension flag matrix; reports carry its flattened cell list. */
function normalizeAscended(raw: WireBmsEvent['ascended'], root: number): readonly AscendedCell[] {
    if (raw === undefined || raw === null) {
        return [];
    }
    const cells: AscendedCell[] = [];
    for (const [offset, entry] of raw.entries()) {
        if (Array.isArray(entry)) {
            entry.forEach((flag, row) => {
                if (flag === true) {
                    cells.push({ column: root + offset, row });
                }
            });
        } else if (typeof entry === 'object' && entry !== null) {
            const cell = entry as AscendedCell;
            cells.push({ column: cell.column, row: cell.row });
        }
    }
    return cells;
}

function mapBms(value: WireBmsEvent | undefined): BmsExpansion | undefined {
    if (value === undefined) {
        return undefined;
    }
    const root = value.root ?? value.parent;
    if (root === undefined) {
        throw new GoogologyError('input/out-of-domain', 'the BMS expansion record has no root or parent column');
    }
    const active = value.activeRow ?? value.active_row;
    const activeRow = active === undefined || active === null ? undefined : Number(active);
    if (activeRow !== undefined && !Number.isSafeInteger(activeRow)) {
        throw new GoogologyError('input/out-of-domain', 'the BMS active row must be an integer');
    }
    return {
        root,
        good: [...value.good],
        bad: [...value.bad],
        copies: typeof value.copies === 'bigint' ? value.copies : BigInt(value.copies),
        added: [...value.added],
        result: value.result,
        ...(activeRow === undefined ? {} : { activeRow }),
        ...(value.delta === undefined || value.delta === null ? {} : { delta: [...value.delta] }),
        ascended: normalizeAscended(value.ascended, root),
    };
}

/** 0-Y block split as it appears inside a drive event; counters may be numbers or decimal strings. */
type WireYEvent = {
    readonly root: number | string;
    readonly active_row?: number | string;
    readonly activeRow?: number | string;
    readonly width: number | string;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    readonly copies: number | string | bigint;
    readonly head: string;
    readonly added: readonly string[];
    readonly result: string;
    readonly removed?: string;
    readonly candidates?: readonly BlockCandidate[];
    readonly delta?: readonly string[];
    readonly ascended?: readonly AscendedCell[];
};

type WireBlockEvent = {
    readonly rule?: string;
    readonly root?: number | string;
    readonly parent?: number | string;
    readonly activeRow?: number | string;
    readonly active_row?: number | string;
    readonly row?: number | string;
    readonly width?: number | string;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    readonly copies: number | string | bigint;
    readonly head?: string;
    readonly removed?: string;
    readonly added: readonly string[];
    readonly delta?: readonly string[];
    readonly ascended?: readonly AscendedCell[];
    readonly result: string;
    readonly candidates?: readonly BlockCandidate[];
};

function mapBlock(value: WireBlockEvent | undefined): BlockExpansion | undefined {
    if (value === undefined) {
        return undefined;
    }
    const root = value.root ?? value.parent;
    const active = value.activeRow ?? value.active_row ?? value.row;
    const copies = typeof value.copies === 'bigint' ? value.copies : BigInt(value.copies);
    return {
        ...(value.rule === undefined ? {} : { rule: value.rule }),
        root: root === undefined ? undefined : Number(root),
        activeRow: active === undefined ? undefined : Number(active),
        width: value.width === undefined ? undefined : Number(value.width),
        good: [...value.good],
        bad: [...value.bad],
        copies,
        head: value.head,
        removed: value.removed,
        added: [...value.added],
        delta: [...(value.delta ?? [])],
        ascended: normalizeAscended(
            value.ascended as unknown as WireBmsEvent['ascended'],
            root === undefined ? 0 : Number(root),
        ),
        result: value.result,
        candidates: [...(value.candidates ?? [])],
    };
}

function mapY(value: WireYEvent | undefined): YExpansion | undefined {
    if (value === undefined) {
        return undefined;
    }
    const active = value.activeRow ?? value.active_row;
    return {
        root: Number(value.root),
        activeRow: Number(active),
        width: Number(value.width),
        good: [...value.good],
        bad: [...value.bad],
        copies: typeof value.copies === 'bigint' ? value.copies : BigInt(value.copies),
        head: value.head,
        added: [...value.added],
        result: value.result,
        removed: value.removed,
        candidates: [...(value.candidates ?? [])],
    };
}

/** Narrow a typed wire budget snapshot to the public number range. */
function numericBudget(budget: WireBudgetReport): BudgetReport {
    return { limit: Number(budget.limit), used: Number(budget.used), remaining: Number(budget.remaining) };
}

function driveError(report: WireDriveReport, system: SystemId): GoogologyError {
    const offset = report.offset ?? report.advanced;
    const code: GoogologyErrorCode =
        report.status === 'budget-exhausted'
            ? 'budget/exhausted'
            : report.status === 'cancelled'
              ? 'operation/aborted'
              : report.status === 'resource-limit'
                ? 'resource/output-limit'
                : ((report.reason?.code as GoogologyErrorCode | undefined) ?? 'rule/not-applicable');
    return new GoogologyError(code, report.reason?.message ?? `the ${report.op} request stopped at offset ${offset}`, {
        recoverable: true,
        params: { system, status: report.status, offset, reason: report.reason?.code },
    });
}

function driveStop(report: WireDriveReport): SampleStop {
    return {
        code:
            report.status === 'budget-exhausted'
                ? 'budget/exhausted'
                : report.status === 'cancelled'
                  ? 'operation/aborted'
                  : report.status === 'resource-limit'
                    ? 'resource/output-limit'
                    : (report.reason?.code ?? 'rule/not-applicable'),
        message: report.reason?.message ?? 'the request stopped before this position',
        atIndex: BigInt(report.offset ?? report.advanced),
    };
}

class SequenceImpl<T extends OrdinalTerm> implements FundamentalSequence<T> {
    readonly ruleset: string;
    private readonly budget: number;
    private readonly legBasedAscension: boolean;
    private readonly signal: AbortSignal | undefined;

    constructor(
        readonly source: T,
        private readonly make: (ruleset: string, text: string) => T,
        options: FundamentalSequenceOptions,
    ) {
        this.ruleset = source.ruleset;
        this.budget = checkBudget(options.budget ?? DEFAULT_BUDGET, 'budget');
        this.legBasedAscension = options.legBasedAscension ?? false;
        if (this.legBasedAscension && source.system !== 'w-y') {
            throw new GoogologyError('input/out-of-domain', '`legBasedAscension` is only defined for the w-y system', {
                params: { option: 'legBasedAscension', system: source.system },
            });
        }
        this.signal = options.signal;
    }

    private requestBudget(budget: number | undefined, signal: AbortSignal | undefined): number {
        throwIfAborted(signal ?? this.signal);
        return checkBudget(budget ?? this.budget, 'budget');
    }

    private sampleIndices(count: number): readonly bigint[] {
        return Array.from({ length: count }, (_, offset) => BigInt(offset));
    }

    at(index: bigint, options: FundamentalAtOptions = {}): T {
        checkIndex(index);
        const budget = this.requestBudget(options.budget, options.signal);
        const report = service.drive(this.source.system, this.source.text, {
            op: 'fs',
            mode: 'sample',
            indices: [index],
            budget,
            legBasedAscension: this.legBasedAscension,
        });
        if (report.status === 'completed' && report.steps.length === 1) {
            return this.make(this.ruleset, report.steps[0].to);
        }
        throw driveError(report, this.source.system);
    }

    take(count: number, options: SequenceTakeOptions = {}): readonly T[] {
        checkCount(count, 'count');
        const budget = this.requestBudget(options.budget, options.signal);
        if (count === 0) {
            return [];
        }
        const report = service.drive(this.source.system, this.source.text, {
            op: 'fs',
            mode: 'sample',
            indices: this.sampleIndices(count),
            budget,
            legBasedAscension: this.legBasedAscension,
        });
        if (report.status !== 'completed' || report.steps.length !== count) {
            throw driveError(report, this.source.system);
        }
        return report.steps.map((step) => this.make(this.ruleset, step.to));
    }

    sample(options: SamplingOptions = {}): Sampling<T> {
        if (options.indices !== undefined && options.take !== undefined) {
            throw new GoogologyError('input/out-of-domain', '`indices` and `take` cannot be combined', {
                params: { option: 'indices' },
            });
        }
        const requested =
            options.indices !== undefined
                ? options.indices.map(checkIndex)
                : this.sampleIndices(checkCount(options.take ?? 4, 'take'));
        const budget = this.requestBudget(options.budget, options.signal);
        const legBasedAscension = options.legBasedAscension ?? this.legBasedAscension;
        if (legBasedAscension && this.source.system !== 'w-y') {
            throw new GoogologyError('input/out-of-domain', '`legBasedAscension` is only defined for the w-y system', {
                params: { option: 'legBasedAscension', system: this.source.system },
            });
        }
        const report =
            requested.length === 0
                ? undefined
                : service.drive(this.source.system, this.source.text, {
                      op: 'fs',
                      mode: 'sample',
                      indices: requested,
                      budget,
                      legBasedAscension,
                  });
        const entries: SampleEntry<T>[] = (report?.steps ?? []).map((step, position) => {
            const eventBlock = mapBlock((step.event?.block ?? step.event?.bms ?? step.event?.y) as WireBlockEvent | undefined);
            return {
                index: requested[position] ?? BigInt(step.offset),
                term: this.make(this.ruleset, step.to),
                ruleset: this.ruleset,
                rule: step.rule,
                bms: mapBms(step.event?.bms as WireBmsEvent | undefined),
                y: mapY(step.event?.y as WireYEvent | undefined),
                block: eventBlock === undefined || eventBlock.rule !== undefined ? eventBlock : { ...eventBlock, rule: step.rule },
            };
        });
        const stop = report !== undefined && report.status !== 'completed' ? driveStop(report) : undefined;
        return new SamplingImpl(this.source, this.ruleset, entries, entries.length < requested.length, stop);
    }

    *[Symbol.iterator](): Iterator<T> {
        for (let index = 0n; ; index += 1n) {
            yield this.at(index);
        }
    }

    reduction(options: ReductionOptions = {}): ExpansionTrace {
        return reduce(
            this.source,
            options,
            (ruleset, text) => this.make(ruleset, text),
            this.budget,
            this.signal,
            this.legBasedAscension,
        );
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
            const label =
                this.stop.code === 'budget/exhausted'
                    ? 'budget exhausted'
                    : this.stop.code === 'operation/aborted'
                      ? 'cancelled'
                      : this.stop.code === 'resource/output-limit'
                        ? 'resource limit'
                        : 'not applicable';
            lines.push(`${source}[${index}] &= \\text{${label}}`);
        }
        return alignedTex(lines);
    }
}

function reduce<T extends OrdinalTerm>(
    source: T,
    options: ReductionOptions,
    make: (ruleset: string, text: string) => T = (ruleset, text) => makeTerm(source.system, ruleset, text) as T,
    inheritedBudget: number = DEFAULT_BUDGET,
    inheritedSignal: AbortSignal | undefined = undefined,
    inheritedLegBasedAscension: boolean = false,
): ExpansionTrace {
    throwIfAborted(options.signal ?? inheritedSignal);
    const take = checkCount(options.take ?? 4, 'take');
    const index = checkIndex(options.index ?? 0n);
    const budget = checkBudget(options.budget ?? inheritedBudget, 'budget');
    const legBasedAscension = options.legBasedAscension ?? inheritedLegBasedAscension;
    if (legBasedAscension && source.system !== 'w-y') {
        throw new GoogologyError('input/out-of-domain', '`legBasedAscension` is only defined for the w-y system', {
            params: { option: 'legBasedAscension', system: source.system },
        });
    }
    if (take === 0) {
        return new ExpansionTrace(source.system, source.ruleset, source.text, []);
    }
    const report = service.drive(source.system, source.text, {
        op: 'fs',
        mode: 'run',
        index,
        count: take,
        budget,
        legBasedAscension,
    });
    const steps: ExpansionStep[] = report.steps.map((step) => ({
        index,
        from: step.from,
        result: step.to,
        rule: step.rule,
        status: 'expanded',
    }));
    if (report.status !== 'completed') {
        steps.push({
            index,
            from: report.current,
            status:
                report.status === 'budget-exhausted'
                    ? 'budget-exhausted'
                    : report.status === 'cancelled'
                      ? 'cancelled'
                      : report.status === 'resource-limit'
                        ? 'resource-limit'
                        : 'not-applicable',
        });
    }
    if (steps.length > 0 && steps[0]!.from !== source.text) {
        steps[0] = { ...steps[0]!, from: source.text };
    }
    return new ExpansionTrace(source.system, source.ruleset, source.text, steps);
}
