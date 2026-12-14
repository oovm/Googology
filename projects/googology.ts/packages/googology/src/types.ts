/**
 * Public result types and the native wire protocol.
 *
 * Public results are camelCase. Wire fields are snake_case because they are
 * protocol fields of the Rust boundary; `service.ts` maps between the two.
 * Terms and their operations live in `terms.ts`.
 */

/** Registered notation systems. */
export type SystemId = 'nat' | 'cnf' | 'bms' | 'veblen' | 'bocf' | 'mocf' | 'hydra' | 'goodstein' | 'pss' | '0y';

/** The comparison kinds this product keeps separate. */
export type ComparisonKind = 'finite-size' | 'ordinal-order' | 'growth-strength' | 'notation-order';

/** Order between two ordinal terms or two finite integers. */
export type Order = 'less' | 'equal' | 'greater';

/** A rule reference embedded in reports. */
export interface RuleReference {
    readonly id: string;
    readonly version: string;
    readonly domain: string;
    readonly preserves: string;
}

/** A rule in the public registry. */
export interface RuleInfo extends RuleReference {
    readonly system: string;
    readonly description: string;
}

/** A bridge in the public registry. */
export interface BridgeInfo {
    readonly id: string;
    readonly version: string;
    readonly from: string;
    readonly to: string;
    readonly domain: string;
    readonly preserves: string;
    /** Machine-readable preservation claim: `ordinal`, `image` or `none`. */
    readonly relation?: string;
    readonly description: string;
}

/** A bridge reference embedded in reports. */
export interface BridgeReference {
    readonly id: string;
    readonly version: string;
    readonly from: string;
    readonly to: string;
    readonly domain: string;
    readonly preserves: string;
    /** Machine-readable preservation claim: `ordinal`, `image` or `none`. */
    readonly relation?: string;
}

/** One reasoning step. */
export interface ReasoningStep {
    readonly rule: string;
    readonly kind: 'parse' | 'normalize' | 'compare' | 'bridge' | 'convert' | 'expand' | 'evaluate' | 'step' | 'value';
    readonly params: Readonly<Record<string, unknown>>;
}

/** Why a judgement is undetermined or not applicable. */
export interface Reason {
    readonly code: string;
    readonly message: string;
    readonly params?: Readonly<Record<string, unknown>>;
}

/** Budget snapshot of one operation. */
export interface BudgetReport {
    readonly limit: number;
    readonly used: number;
    readonly remaining: number;
}

/**
 * Result of the generic cross-system `compare`.
 *
 * Finite size, ordinal order and growth strength keep their own semantics; an
 * undecidable pair is a normal result, not an error. Only a decided result
 * carries an order, and only an undecided result carries a reason.
 */
export type CompareResult = {
    readonly kind: ComparisonKind;
    readonly comparedIn?: SystemId;
    readonly bridge?: BridgeReference;
    readonly bridges?: readonly BridgeReference[];
    readonly rules: readonly RuleReference[];
    readonly reasoning?: readonly ReasoningStep[];
} & (
    | { readonly status: 'decided'; readonly order: Order }
    | { readonly status: 'undetermined' | 'budget_exhausted'; readonly reason: Reason }
);

/** Hierarchy evaluated by the growth layer. */
export type Hierarchy = 'fgh' | 'hardy' | 'sgh';

/** Ordinal representation whose fundamental sequences feed one evaluation. */
export type Basis = 'native' | 'cnf' | 'veblen' | 'bocf' | 'mocf';

/**
 * Result of one fast-growing or Hardy hierarchy evaluation.
 *
 * The hierarchy consumes the term's Cantor normal form value, so `ordinal` is
 * always CNF even when the input used another system. A bounded evaluation can
 * stop as `running` and return a resumable control state.
 */
export interface GrowthResult {
    readonly status: 'evaluated' | 'undetermined' | 'budget_exhausted' | 'running';
    readonly hierarchy: Hierarchy;
    readonly system: SystemId;
    /** Cantor normal form ordinal that the hierarchy consumed. */
    readonly ordinal?: string;
    /** Representation whose rules actually ran. */
    readonly basis?: Basis;
    readonly index: bigint;
    /** u64 value; present only when `status` is `evaluated`. */
    readonly value?: bigint;
    /** Resumable state, present when `status` is `running` or budget stopped. */
    readonly state?: GrowthState;
    readonly bridge?: BridgeReference;
    readonly bridges?: readonly BridgeReference[];
    readonly rules: readonly RuleReference[];
    readonly reasoning?: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** One frame of a resumable growth evaluation. */
export type GrowthFrame =
    | { readonly kind: 'eval'; readonly system: string; readonly text: string; readonly index: bigint; readonly depth: number }
    | { readonly kind: 'add-one' }
    | {
          readonly kind: 'repeat';
          readonly system: string;
          readonly text: string;
          readonly remaining: bigint;
          readonly next_depth: number;
      };

/** Resumable control state of one growth evaluation. */
export interface GrowthState {
    readonly hierarchy: string;
    readonly system: string;
    readonly input: string;
    readonly index: bigint;
    readonly basis: string;
    readonly value?: bigint;
    readonly stack: readonly GrowthFrame[];
}

/** Options accepted by `fgh`. */
export interface GrowthOptions {
    /** Work budget. Defaults to 8192. */
    readonly budget?: number;
    /** Ordinal basis. Defaults to the established CNF-first order. */
    readonly basis?: Basis;
    /** Frames to run before returning a resumable state. Defaults to no limit. */
    readonly steps?: number;
    /** Include the ordered derivation. Defaults to `false`. */
    readonly details?: boolean;
    readonly signal?: AbortSignal;
}

/** Capability declaration of one system. */
export interface SystemInfo {
    readonly id: SystemId;
    readonly version: string;
    readonly domain: string;
    readonly comparisonKinds: readonly ComparisonKind[];
    readonly operations: readonly string[];
    readonly fundamentalSequence: boolean;
    readonly ordinalValue: 'exact' | 'partial' | 'unavailable';
    readonly rules: readonly RuleReference[];
}

/** Options accepted by `parse`. */
export interface ParseOptions {
    /**
     * Explicit ruleset version to reproduce. The installed build must provide
     * this exact version; the parsed term records the version actually used.
     */
    readonly version?: string;
}

/** The two outcomes of `tryParse`. */
export type ParseAttempt<T> =
    | { readonly ok: true; readonly value: T }
    | { readonly ok: false; readonly error: import('./errors.js').GoogologyError };

/** Options accepted by the generic `compare`. */
export interface CompareOptions {
    /** Comparison kind. Defaults to the kind the two systems can decide. */
    readonly kind?: ComparisonKind;
    /** Include the ordered derivation. Defaults to `false`. */
    readonly details?: boolean;
    /**
     * Work budget. A zero budget reports `budget_exhausted` without running a
     * comparison; every positive budget completes in this build.
     */
    readonly budget?: number;
}

/** Options accepted when a `FundamentalSequence` is created. */
export interface FundamentalSequenceOptions {
    /** Total sampling budget for iteration. Defaults to 8192. */
    readonly budget?: number;
    readonly signal?: AbortSignal;
}

/** Options accepted by one `at` lookup. */
export interface FundamentalAtOptions {
    /** Work budget for this observation. Defaults to the sequence budget. */
    readonly budget?: number;
    /** Include the ordered derivation. Defaults to `false`. */
    readonly details?: boolean;
    readonly signal?: AbortSignal;
}

/** Options accepted by `take`. */
export interface SequenceTakeOptions {
    /** Total sampling budget across the returned samples. */
    readonly budget?: number;
    readonly signal?: AbortSignal;
}

/** Options accepted by `reduction`. */
export interface ReductionOptions {
    /** Number of steps to record. Defaults to 4. */
    readonly take?: number;
    /** Observation index used on every step. Defaults to `0n`. */
    readonly index?: bigint;
    /** Total work budget across the recorded steps. */
    readonly budget?: number;
    readonly signal?: AbortSignal;
}

/** Figure families implemented by the current build. */
export type DiagramKind = 'mountain' | 'expansion';

/** How an expansion figure reads its edges. */
export type ExpansionMode = 'fundamental-sequence' | 'continuous';

/** Inclusive range of observations actually drawn. */
export interface DiagramRange {
    readonly from: number;
    readonly to: number;
    readonly count: number;
}

/** Why a figure stopped before the requested range. */
export interface DiagramStop {
    readonly code: string;
    readonly message: string;
    readonly atIndex?: number;
}

/** One expansion record behind an edge in a figure summary. */
export interface DiagramStep {
    readonly index: number;
    readonly from: string;
    readonly result?: string;
    readonly rule?: string;
    readonly status: 'expanded' | 'not-applicable' | 'budget-exhausted';
}

/** Machine-readable description of one rendered figure. */
export interface DiagramSummary {
    readonly kind: DiagramKind;
    readonly mode?: ExpansionMode;
    readonly system: SystemId;
    readonly ruleset: string;
    readonly input: string;
    readonly normalized: string;
    readonly nodes: number;
    readonly edges: number;
    readonly drawn: DiagramRange;
    readonly truncated: boolean;
    readonly stop?: DiagramStop;
    readonly rules: readonly RuleReference[];
    /** Column entries, indexed by column, for a mountain figure. */
    readonly levels?: readonly number[];
    /** Parent references, indexed by column, for a mountain figure. */
    readonly parents?: readonly (number | null)[];
    /** Expansion records, for an expansion figure. */
    readonly steps?: readonly DiagramStep[];
}

/** Rendered figure and its machine-readable summary. */
export interface DiagramResult {
    readonly svg: string;
    readonly summary: DiagramSummary;
}

/** A figure that already holds its rendered SVG and summary. */
export interface Figure extends DiagramResult {
    /** Returns the SVG rendered when the figure was created. */
    toSvg(): string;
}

/* -------------------------------------------------------------------------- */
/* Native wire protocol. Snake_case field names are part of the boundary.      */
/* -------------------------------------------------------------------------- */

/** Wire operand report. */
export interface WireOperandReport {
    readonly system: string;
    readonly input: string;
    readonly normalized: string;
}

/** Wire parse report. */
export interface WireParseReport {
    readonly system: string;
    readonly version: string;
    readonly input: string;
    readonly normalized: string;
    readonly rules: readonly RuleReference[];
}

/** Wire comparison report. */
export interface WireCompareReport {
    readonly status: 'decided' | 'undecided';
    readonly kind: ComparisonKind;
    readonly left: WireOperandReport;
    readonly right: WireOperandReport;
    readonly relation?: 'lt' | 'eq' | 'gt';
    readonly compared_in?: string;
    readonly converted_left?: string;
    readonly converted_right?: string;
    readonly bridge?: BridgeReference;
    readonly bridges?: readonly BridgeReference[];
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** Wire rank report. */
export interface WireRankReport {
    readonly status: 'exact' | 'interval' | 'undecided';
    readonly kind: ComparisonKind;
    readonly system: string;
    readonly input: string;
    readonly normalized: string;
    readonly value?: string;
    readonly lower?: { readonly value: string; readonly rule: RuleReference };
    readonly upper?: { readonly value: string; readonly rule: RuleReference };
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** Wire BM4 split of one expansion. */
export interface WireBmsExpansion {
    readonly parent: number;
    readonly good: readonly string[];
    readonly bad: readonly string[];
    readonly copies: number;
    readonly added: readonly string[];
    readonly result: string;
}

/** Wire fundamental-sequence report. */
export interface WireFsReport {
    readonly status: 'expanded' | 'not-applicable' | 'budget-exhausted';
    readonly system: string;
    readonly input: string;
    readonly normalized: string;
    /** Decimal string so a full u64 survives JSON. */
    readonly index: string;
    readonly result?: string;
    readonly budget: BudgetReport;
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
    readonly bms?: WireBmsExpansion;
}

/** Wire frame of a resumable growth evaluation. */
export interface WireGrowthFrame {
    readonly kind: 'eval' | 'add-one' | 'repeat';
    readonly system?: string;
    readonly text?: string;
    readonly index?: string;
    readonly depth?: number;
    readonly remaining?: string;
    readonly next_depth?: number;
}

/** Wire control state of a resumable growth evaluation. */
export interface WireGrowthState {
    readonly hierarchy: string;
    readonly system: string;
    readonly input: string;
    readonly index: string;
    readonly basis: string;
    readonly value?: string;
    readonly stack: readonly WireGrowthFrame[];
}

/** Wire growth-layer report. */
export interface WireGrowthReport {
    readonly status: 'evaluated' | 'undecided' | 'budget-exhausted' | 'running';
    readonly hierarchy: string;
    readonly system: string;
    readonly input: string;
    readonly normalized: string;
    readonly ordinal?: string;
    readonly basis: string;
    /** Decimal string so a full u64 survives JSON. */
    readonly index: string;
    readonly value?: string;
    readonly state?: WireGrowthState;
    readonly bridge?: BridgeReference;
    readonly bridges?: readonly BridgeReference[];
    readonly steps?: readonly WireConvertEdge[];
    readonly budget: BudgetReport;
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** Wire deterministic derivation step report. */
export interface WireStepReport {
    readonly status: 'stepped' | 'finished' | 'not-applicable';
    readonly system: string;
    readonly input: string;
    readonly normalized: string;
    readonly result?: string;
    readonly ordinal_before?: string;
    readonly ordinal_after?: string;
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** One executed bridge edge with the terms it actually saw. */
export interface WireConvertEdge {
    readonly bridge: BridgeReference;
    readonly from: string;
    readonly to: string;
    readonly input: string;
    readonly output: string;
}

/** Wire conversion report. */
export interface WireConvertReport {
    readonly status: 'converted' | 'undecided';
    readonly from: WireOperandReport;
    readonly to_system: string;
    readonly result?: WireOperandReport;
    readonly relation?: 'ordinal' | 'image';
    readonly steps?: readonly WireConvertEdge[];
    readonly bridge?: BridgeReference;
    readonly bridges?: readonly BridgeReference[];
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** One committed step of a driven request. */
export interface WireDriveEdge {
    readonly offset: number;
    readonly input: string;
    readonly from: string;
    readonly to: string;
    readonly rule: string;
    readonly event?: Readonly<Record<string, unknown>>;
}

/** Wire report of one unified driven request. */
export interface WireDriveReport {
    readonly status: string;
    readonly op: string;
    readonly system: string;
    readonly version: string;
    readonly source: string;
    readonly current: string;
    readonly advanced: number;
    readonly offset?: number;
    readonly steps: readonly WireDriveEdge[];
    readonly rules: readonly RuleReference[];
    readonly budget: BudgetReport;
    readonly reason?: Reason;
}

/** Wire diagram stop record. */
export interface WireDiagramStop {
    readonly code: string;
    readonly message: string;
    readonly at_index?: number;
}

/** Wire expansion record. */
export interface WireDiagramStep {
    readonly index: number;
    readonly from: string;
    readonly result?: string;
    readonly rule?: string;
    readonly status: 'expanded' | 'not-applicable' | 'budget-exhausted';
}

/** Wire diagram summary. */
export interface WireDiagramSummary {
    readonly kind: 'mountain' | 'expansion';
    readonly mode?: 'fundamental-sequence' | 'continuous';
    readonly system: string;
    readonly ruleset: string;
    readonly input: string;
    readonly normalized: string;
    readonly nodes: number;
    readonly edges: number;
    readonly drawn: DiagramRange;
    readonly truncated: boolean;
    readonly stop?: WireDiagramStop;
    readonly rules: readonly RuleReference[];
    readonly levels?: readonly number[];
    readonly parents?: readonly (number | null)[];
    readonly steps?: readonly WireDiagramStep[];
}

/** Wire diagram report. */
export interface WireDiagramReport {
    readonly svg: string;
    readonly summary: WireDiagramSummary;
}

/** Wire system capability declaration. */
export interface WireSystemInfo {
    readonly id: SystemId;
    readonly version: string;
    readonly domain: string;
    readonly comparison_kinds: readonly ComparisonKind[];
    readonly operations: readonly string[];
    readonly fundamental_sequence: boolean;
    readonly ordinal_value: 'exact' | 'partial' | 'unavailable';
    readonly rules: readonly RuleReference[];
}
