/**
 * Per-system author surface and the generic cross-system comparison.
 *
 * Importing `cnf`, `bms` or `nat` selects a notation system. Same-system
 * operations return narrowed terms and orders; `compare` is the only generic
 * entry and decides only where a registered rule applies.
 */

import { GoogologyError, throwIfAborted } from './errors.js';
import * as service from './service.js';
import {
    BmsTerm,
    BocfTerm,
    CnfTerm,
    GoodsteinTerm,
    HydraTerm,
    MocfTerm,
    NatTerm,
    OmegaYTerm,
    OneYTerm,
    PssTerm,
    PrssTerm,
    VeblenTerm,
    ZeroYTerm,
    isTerm,
    makeTerm,
    compareTerms,
} from './terms.js';
import type { AnyTerm, DerivationOptions, DerivationTrace } from './terms.js';
import type {
    BridgeInfo,
    CompareOptions,
    CompareResult,
    GrowthOptions,
    GrowthResult,
    Hierarchy,
    Order,
    ParseAttempt,
    ParseOptions,
    RuleInfo,
    SystemId,
    SystemInfo,
} from './types.js';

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

/** Whether `value` is a registered system id. */
export function isSystemId(value: string): value is SystemId {
    return (SYSTEM_IDS as readonly string[]).includes(value);
}

let registryCache: readonly SystemInfo[] | undefined;

/** Lists installed systems, their rule versions and supported operations. */
export function systems(): readonly SystemInfo[] {
    if (registryCache === undefined) {
        registryCache = service.systems().map((system) => ({
            id: system.id as SystemId,
            version: system.version,
            domain: system.domain,
            comparisonKinds: system.comparison_kinds as readonly import('./types.js').ComparisonKind[],
            operations: system.operations,
            fundamentalSequence: system.fundamental_sequence,
            ordinalValue: system.ordinal_value as SystemInfo['ordinalValue'],
            rules: system.rules,
        }));
    }
    return registryCache;
}

/** Lists every registered rule. */
export function rules(): readonly RuleInfo[] {
    return service.rules();
}

/** Lists every registered cross-system bridge. */
export function bridges(): readonly BridgeInfo[] {
    return service.bridges();
}

/** Version of the installed native core. */
export function version(): string {
    return service.version();
}

function systemInfo(system: SystemId): SystemInfo {
    const info = systems().find((candidate) => candidate.id === system);
    if (info === undefined) {
        throw new GoogologyError('system/unknown', `unknown system \`${String(system)}\`; use a registered system id`, {
            params: { system },
        });
    }
    return info;
}

function parseWith(system: SystemId, text: string, options: ParseOptions = {}): AnyTerm {
    const report = service.parse(system, text);
    if (report.system !== system) {
        throw new GoogologyError('internal', `the native core parsed \`${system}\` as \`${report.system}\``);
    }
    if (options.version !== undefined && options.version !== report.version) {
        throw new GoogologyError(
            'rule/unavailable',
            `this build provides \`${system}@${report.version}\`, not the requested \`${system}@${options.version}\``,
            { params: { system, expected: options.version, actual: report.version } },
        );
    }
    return makeTerm(system, `${system}@${report.version}`, report.normalized);
}

/** Parses into the concrete term class, or reports an internal mismatch. */
export function parseTerm(text: string, system: SystemId, options: ParseOptions = {}): AnyTerm {
    return parseWith(system, text, options);
}

function attempt<T>(work: () => T): ParseAttempt<T> {
    try {
        return { ok: true, value: work() };
    } catch (error) {
        if (error instanceof GoogologyError) {
            return { ok: false, error };
        }
        throw error;
    }
}

function assertTermOf(system: SystemId, term: AnyTerm): AnyTerm {
    if (!isTerm(term) || term.system !== system) {
        throw new GoogologyError('input/out-of-domain', `expected a term produced by \`${system}.parse\``, {
            params: { expected: system, actual: isTerm(term) ? term.system : typeof term },
        });
    }
    return term;
}

function assertInstalled(term: AnyTerm): void {
    const expected = `${term.system}@${systemInfo(term.system).version}`;
    if (term.ruleset !== expected) {
        throw new GoogologyError(
            'rule/unavailable',
            `the term was parsed under \`${term.ruleset}\`, but this build provides \`${expected}\`; re-parse the text`,
            { params: { expected, actual: term.ruleset } },
        );
    }
}

function compareSame(system: SystemId, left: AnyTerm, right: AnyTerm): Order {
    const report = compareTerms(left, right);
    if (report.status !== 'decided') {
        throw new GoogologyError('rule/unavailable', report.reason.message, {
            params: { system, reason: report.reason.code },
        });
    }
    return report.order;
}

/** Finite-integer surface. */
export const nat = {
    /** Parses a finite integer. */
    parse(text: string, options?: ParseOptions): NatTerm {
        return assertTermOf('nat', parseWith('nat', text, options)) as NatTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<NatTerm> {
        return attempt(() => nat.parse(text, options));
    },
    /** Compares two finite integers by size. */
    compare(left: NatTerm, right: NatTerm): Order {
        return compareSame('nat', assertTermOf('nat', left), assertTermOf('nat', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('nat').version;
    },
} as const;

/** Cantor-normal-form surface. */
export const cnf = {
    /** Parses a CNF term below epsilon-zero. */
    parse(text: string, options?: ParseOptions): CnfTerm {
        return assertTermOf('cnf', parseWith('cnf', text, options)) as CnfTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<CnfTerm> {
        return attempt(() => cnf.parse(text, options));
    },
    /** Compares two CNF terms by ordinal order. */
    compare(left: CnfTerm, right: CnfTerm): Order {
        return compareSame('cnf', assertTermOf('cnf', left), assertTermOf('cnf', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('cnf').version;
    },
} as const;

/** BM4 height-one surface. */
export const bms = {
    /** Parses a BM4 height-one standard form. */
    parse(text: string, options?: ParseOptions): BmsTerm {
        return assertTermOf('bms', parseWith('bms', text, options)) as BmsTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<BmsTerm> {
        return attempt(() => bms.parse(text, options));
    },
    /** Compares two BM4 height-one terms by ordinal order. */
    compare(left: BmsTerm, right: BmsTerm): Order {
        return compareSame('bms', assertTermOf('bms', left), assertTermOf('bms', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('bms').version;
    },
} as const;

/** Binary Veblen normal-form surface. */
export const veblen = {
    /** Parses a binary Veblen normal-form term below the small Veblen ordinal. */
    parse(text: string, options?: ParseOptions): VeblenTerm {
        return assertTermOf('veblen', parseWith('veblen', text, options)) as VeblenTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<VeblenTerm> {
        return attempt(() => veblen.parse(text, options));
    },
    /** Compares two Veblen terms by ordinal order. */
    compare(left: VeblenTerm, right: VeblenTerm): Order {
        return compareSame('veblen', assertTermOf('veblen', left), assertTermOf('veblen', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('veblen').version;
    },
} as const;

/**
 * Buchholz ψ normal-form surface with ν ≤ ω.
 *
 * Standard-form terms only. Expansion and cross-system conversion are not
 * registered for this fragment, so this surface stays parse, compare and rank.
 */
export const bocf = {
    /** Parses a standard Buchholz ψ term with ν ≤ ω. */
    parse(text: string, options?: ParseOptions): BocfTerm {
        return assertTermOf('bocf', parseWith('bocf', text, options)) as BocfTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<BocfTerm> {
        return attempt(() => bocf.parse(text, options));
    },
    /** Compares two standard Buchholz terms by ordinal order. */
    compare(left: BocfTerm, right: BocfTerm): Order {
        return compareSame('bocf', assertTermOf('bocf', left), assertTermOf('bocf', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('bocf').version;
    },
} as const;

/**
 * Madore ψ normal form surface below ε_{Ω+1}.
 *
 * Standard-form terms only. The source rules 1–8, 10 and 11 expand terms of
 * cofinality ω; terms of cofinality Ω report `rule/not-applicable`.
 */
export const mocf = {
    /** Parses a standard Madore ψ term. */
    parse(text: string, options?: ParseOptions): MocfTerm {
        return assertTermOf('mocf', parseWith('mocf', text, options)) as MocfTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<MocfTerm> {
        return attempt(() => mocf.parse(text, options));
    },
    /** Compares two standard Madore terms by ordinal order. */
    compare(left: MocfTerm, right: MocfTerm): Order {
        return compareSame('mocf', assertTermOf('mocf', left), assertTermOf('mocf', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('mocf').version;
    },
} as const;

/**
 * Kirby–Paris hydra surface below ε₀.
 *
 * A parsed term keeps the written tree so chop steps act on the literal shape.
 * Comparison, ranking and fundamental sequences read the canonical tree of the
 * same ordinal.
 */
export const hydra = {
    /** Parses a Kirby–Paris hydra and preserves the written tree. */
    parse(text: string, options: ParseOptions = {}): HydraTerm {
        const report = service.parseTree('hydra', text);
        if (report.system !== 'hydra') {
            throw new GoogologyError('internal', `the native core parsed a hydra as \`${report.system}\``);
        }
        if (options.version !== undefined && options.version !== report.version) {
            throw new GoogologyError(
                'rule/unavailable',
                `this build provides \`hydra@${report.version}\`, not the requested \`hydra@${options.version}\``,
                { params: { system: 'hydra', expected: options.version, actual: report.version } },
            );
        }
        return new HydraTerm(`hydra@${report.version}`, report.normalized);
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<HydraTerm> {
        return attempt(() => hydra.parse(text, options));
    },
    /** Compares two hydras by ordinal value. */
    compare(left: HydraTerm, right: HydraTerm): Order {
        return compareSame('hydra', assertTermOf('hydra', left), assertTermOf('hydra', right));
    },
    /** Chops one head of a hydra; `null` once only the bare root remains. */
    step(term: HydraTerm, copies = 1n): HydraTerm | null {
        assertTermOf('hydra', term);
        return term.step(copies);
    },
    /** Runs the hydra battle for at most `maxSteps` steps. */
    battle(term: HydraTerm, options: DerivationOptions = {}): DerivationTrace {
        assertTermOf('hydra', term);
        return term.battle(options);
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('hydra').version;
    },
} as const;

/**
 * Goodstein hereditary base surface below ε₀.
 *
 * A term pairs a base with a hereditary exponent expression. Comparison uses
 * the exact ordinal rank; `step` runs one Goodstein step and returns the next
 * term, or `null` when the representation already denotes zero.
 */
export const goodstein = {
    /** Parses a hereditary base representation. */
    parse(text: string, options?: ParseOptions): GoodsteinTerm {
        return assertTermOf('goodstein', parseWith('goodstein', text, options)) as GoodsteinTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<GoodsteinTerm> {
        return attempt(() => goodstein.parse(text, options));
    },
    /** Compares two hereditary representations by ordinal rank. */
    compare(left: GoodsteinTerm, right: GoodsteinTerm): Order {
        return compareSame('goodstein', assertTermOf('goodstein', left), assertTermOf('goodstein', right));
    },
    /** Runs one Goodstein step; `null` once the term denotes zero. */
    step(term: GoodsteinTerm): GoodsteinTerm | null {
        assertTermOf('goodstein', term);
        return term.step();
    },
    /** Runs the Goodstein sequence for at most `maxSteps` steps. */
    sequence(term: GoodsteinTerm, options: DerivationOptions = {}): DerivationTrace {
        assertTermOf('goodstein', term);
        return term.sequence(options);
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('goodstein').version;
    },
} as const;

/**
 * Reduced two-row pair sequence surface (PSS).
 *
 * Terms are columns of two entries satisfying the reduced-form conditions of
 * the cited formalization. Comparison is lexicographic; expansion follows the
 * parent rule and reports `not-applicable` for zero-like terms. No ordinal
 * value is registered, so rank stays undecided.
 */
export const pss = {
    /** Parses a reduced pair sequence. */
    parse(text: string, options?: ParseOptions): PssTerm {
        return assertTermOf('pss', parseWith('pss', text, options)) as PssTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<PssTerm> {
        return attempt(() => pss.parse(text, options));
    },
    /** Compares two pair sequences by the declared lexicographic order. */
    compare(left: PssTerm, right: PssTerm): Order {
        return compareSame('pss', assertTermOf('pss', left), assertTermOf('pss', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('pss').version;
    },
} as const;

/**
 * Primitive Sequence System surface (PrSS).
 *
 * Exact separate system on the standard primitive-sequence domain; its own
 * rule ids and records, lexicographic notation order, nearest-parent verbatim
 * copying with `index + 1` copies, and no registered rank or bridge.
 */
export const prss = {
    /** Parses a standard primitive sequence. */
    parse(text: string, options?: ParseOptions): PrssTerm {
        return assertTermOf('prss', parseWith('prss', text, options)) as PrssTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<PrssTerm> {
        return attempt(() => prss.parse(text, options));
    },
    /** Compares two primitive sequences by the declared lexicographic order. */
    compare(left: PrssTerm, right: PrssTerm): Order {
        return compareSame('prss', assertTermOf('prss', left), assertTermOf('prss', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('prss').version;
    },
} as const;

/**
 * 0-Y numeric word surface.
 *
 * A word is a leading 1 followed by positive integers. Comparison is the
 * lexicographic order of the written word; expansion rebuilds the BM4 tape,
 * copies the block selected by the last active row and reads the word back.
 * The standard generated domain of the cited formalization is a subset of the
 * accepted words, membership is not decided here, and no ordinal value (and
 * therefore no rank) is registered.
 */
export const zeroY = {
    /** Parses a 0-Y numeric word. */
    parse(text: string, options?: ParseOptions): ZeroYTerm {
        return assertTermOf('0-y', parseWith('0-y', text, options)) as ZeroYTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<ZeroYTerm> {
        return attempt(() => zeroY.parse(text, options));
    },
    /** Compares two words by the declared lexicographic order. */
    compare(left: ZeroYTerm, right: ZeroYTerm): Order {
        return compareSame('0-y', assertTermOf('0-y', left), assertTermOf('0-y', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('0-y').version;
    },
} as const;

/** 1-Y numeric word surface (official whYmountain expansion, notation order only). */
export const oneY = {
    /** Parses a 1-Y numeric word. */
    parse(text: string, options?: ParseOptions): OneYTerm {
        return assertTermOf('1-y', parseWith('1-y', text, options)) as OneYTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<OneYTerm> {
        return attempt(() => oneY.parse(text, options));
    },
    /** Compares two words by the declared lexicographic order. */
    compare(left: OneYTerm, right: OneYTerm): Order {
        return compareSame('1-y', assertTermOf('1-y', left), assertTermOf('1-y', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('1-y').version;
    },
} as const;

/** ω-Y numeric word surface (official StudyAndExpandSequence default setting, notation order only). */
export const omegaY = {
    /** Parses an ω-Y numeric word. */
    parse(text: string, options?: ParseOptions): OmegaYTerm {
        return assertTermOf('w-y', parseWith('w-y', text, options)) as OmegaYTerm;
    },
    /** Parses user input without throwing for invalid text. */
    tryParse(text: string, options?: ParseOptions): ParseAttempt<OmegaYTerm> {
        return attempt(() => omegaY.parse(text, options));
    },
    /** Compares two words by the declared lexicographic order. */
    compare(left: OmegaYTerm, right: OmegaYTerm): Order {
        return compareSame('w-y', assertTermOf('w-y', left), assertTermOf('w-y', right));
    },
    /** Installed rule version. */
    version(): string {
        return systemInfo('w-y').version;
    },
} as const;

/**
 * Compares two terms across systems.
 *
 * A decided order is returned only when a registered rule applies. Otherwise
 * the result is `undetermined`; no bridge or growth rule is guessed.
 */
export function compare(left: AnyTerm, right: AnyTerm, options: CompareOptions = {}): CompareResult {
    return compareTerms(left, right, options);
}

function growthRequest(options: GrowthOptions): { readonly budget: number; readonly steps: number | undefined } {
    const budget = options.budget ?? 8192;
    if (!Number.isSafeInteger(budget) || budget < 0) {
        throw new GoogologyError('input/out-of-domain', '`budget` must be a non-negative safe integer', {
            params: { budget: options.budget },
        });
    }
    if (options.steps !== undefined && (!Number.isSafeInteger(options.steps) || options.steps < 0)) {
        throw new GoogologyError('input/out-of-domain', '`steps` must be a non-negative safe integer', {
            params: { steps: options.steps },
        });
    }
    throwIfAborted(options.signal);
    return { budget, steps: options.steps };
}

function mapGrowth(
    report: import('./types.js').WireGrowthReport,
    index: bigint,
    options: GrowthOptions,
): GrowthResult {
    return {
        status:
            report.status === 'evaluated'
                ? 'evaluated'
                : report.status === 'running'
                  ? 'running'
                  : report.status === 'budget-exhausted'
                    ? 'budget_exhausted'
                    : 'undetermined',
        hierarchy: report.hierarchy as Hierarchy,
        system: report.system as SystemId,
        ordinal: report.ordinal,
        basis: report.basis as import('./types.js').Basis | undefined,
        index,
        value: report.value === undefined ? undefined : BigInt(report.value),
        state: report.state === undefined ? undefined : service.decodeGrowthState(report.state),
        bridge: report.bridge,
        bridges: report.bridges,
        rules: report.rules,
        reasoning: options.details === true ? service.wireReasoning(report.reasoning) : undefined,
        reason: report.reason,
    };
}

/**
 * Evaluates one derivation hierarchy on a parsed term.
 *
 * The term's ordinal value is read in Cantor normal form through registered
 * bridges first; a system without a CNF path reports `undetermined` instead of
 * a guessed value. `index` is the observation index and must fit a u64. A
 * `steps` limit returns `running` with a resumable state.
 */
function growthWith(hierarchy: Hierarchy, term: AnyTerm, index: bigint, options: GrowthOptions = {}): GrowthResult {
    if (!isTerm(term)) {
        throw new GoogologyError('input/out-of-domain', 'expected a term produced by a system `parse`');
    }
    assertInstalled(term);
    if (index < 0n || index > 0xffff_ffff_ffff_ffffn) {
        throw new GoogologyError('input/out-of-domain', '`index` must be a u64 observation index', {
            params: { index },
        });
    }
    const { budget, steps } = growthRequest(options);
    const report = service.growth(term.system, term.text, hierarchy, index, budget, options.basis, steps);
    return mapGrowth(report, index, options);
}

/** Continues one bounded growth evaluation from its recorded state. */
export function resumeGrowth(state: import('./types.js').GrowthState, options: GrowthOptions = {}): GrowthResult {
    const { budget, steps } = growthRequest(options);
    const report = service.resumeGrowth(state, budget, steps);
    return mapGrowth(report, state.index, options);
}

/** Evaluates the fast-growing hierarchy `F_α(n)`. */
export function fgh(term: AnyTerm, index: bigint, options: GrowthOptions = {}): GrowthResult {
    return growthWith('fgh', term, index, options);
}

/** Evaluates the Hardy hierarchy `H_α(n)`. */
export function hardy(term: AnyTerm, index: bigint, options: GrowthOptions = {}): GrowthResult {
    return growthWith('hardy', term, index, options);
}

/** Evaluates the slow-growing hierarchy `G_α(n)`. */
export function sgh(term: AnyTerm, index: bigint, options: GrowthOptions = {}): GrowthResult {
    return growthWith('sgh', term, index, options);
}
