/**
 * Public result types and the native wire protocol.
 *
 * Public results are camelCase. Wire fields are snake_case because they are
 * protocol fields of the Rust boundary; `service.ts` maps between the two.
 */

/** Registered notation systems. */
export type SystemId = 'nat' | 'cnf' | 'bms';

/** The three comparison kinds this product keeps separate. */
export type ComparisonKind = 'finite-size' | 'ordinal-order' | 'growth-strength';

/** Order between two ordinal terms or two finite integers. */
export type Order = 'less' | 'equal' | 'greater';

/** Rank scale. `fast-growing` has no registered rule in this build. */
export type RankScale = 'finite-size' | 'ordinal' | 'fast-growing';

/** A parsed, immutable, system-qualified term. */
export interface Term {
    /** Notation system. */
    readonly system: SystemId;
    /** Pinned ruleset, written `${system}@${version}`. */
    readonly ruleset: string;
    /** Normalized text in that system. */
    readonly text: string;
}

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
}

/** One reasoning step. */
export interface ReasoningStep {
    readonly rule: string;
    readonly statement: string;
    readonly detail?: string;
}

/** Why a judgement is undetermined or not applicable. */
export interface Reason {
    readonly code: string;
    readonly message: string;
}

/** Budget snapshot of one operation. */
export interface BudgetReport {
    readonly limit: number;
    readonly used: number;
    readonly remaining: number;
}

/** Comparison result. */
export interface CompareResult {
    readonly status: 'decided' | 'undetermined' | 'budget_exhausted';
    readonly kind: ComparisonKind;
    readonly order?: Order;
    readonly comparedIn?: SystemId;
    readonly bridge?: BridgeReference;
    readonly rules: readonly RuleReference[];
    readonly reasoning?: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** One justified bound. */
export interface RankBound {
    readonly value: string;
    readonly rule: RuleReference;
}

/** Rank result. */
export interface RankResult {
    readonly status: 'exact' | 'interval' | 'undetermined' | 'budget_exhausted';
    readonly scale: RankScale;
    readonly value?: string;
    readonly lower?: RankBound;
    readonly upper?: RankBound;
    readonly rules: readonly RuleReference[];
    readonly reasoning?: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** One fundamental-sequence sample. */
export interface FundamentalResult {
    readonly status: 'decided' | 'undetermined' | 'budget_exhausted';
    readonly index: bigint;
    readonly term?: Term;
    readonly budget: BudgetReport;
    readonly rules: readonly RuleReference[];
    readonly reasoning?: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** One item yielded by {@link Googology.fundamentalSequence}. */
export interface SequenceItem {
    readonly index: bigint;
    readonly term: Term;
}

/** Conversion result. */
export interface ConvertResult {
    readonly status: 'converted' | 'undetermined';
    readonly term?: Term;
    readonly bridge?: BridgeReference;
    readonly rules: readonly RuleReference[];
    readonly reasoning?: readonly ReasoningStep[];
    readonly reason?: Reason;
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

/** One expansion record behind an edge. */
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

/** Options accepted by {@link Googology.diagram}. */
export interface DiagramOptions {
    readonly kind: DiagramKind;
    /** Expansion reading. Defaults to `fundamental-sequence`. */
    readonly mode?: ExpansionMode;
    /** Samples or steps to draw. Defaults to 4. */
    readonly take?: number;
    /** Observation index used by a continuous expansion. Defaults to 0. */
    readonly index?: number;
    /** Work budget for expansion rules. */
    readonly budget?: number;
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
    readonly ordinalValue: 'exact' | 'unavailable';
    readonly rules: readonly RuleReference[];
}

/** Constructor options of {@link Googology}. */
export interface GoogologyOptions {
    /** Systems this instance may use. Defaults to every installed system. */
    readonly systems?: readonly SystemId[];
    /** Pinned rule versions, for example `{ cnf: '1' }`. */
    readonly rulesets?: Readonly<Partial<Record<SystemId, string>>>;
    /** Default calculation budget. */
    readonly budget?: number;
}

/** Options accepted by `parse`. */
export interface ParseOptions {
    readonly system: SystemId;
    readonly signal?: AbortSignal;
}

/** Options accepted by `compare`. */
export interface CompareOptions {
    readonly kind?: ComparisonKind;
    /** Include the ordered derivation. Defaults to `false`. */
    readonly details?: boolean;
    readonly signal?: AbortSignal;
}

/** Options accepted by `fundamentalTerm`. */
export interface FundamentalOptions {
    readonly budget?: number;
    /** Include the ordered derivation. Defaults to `false`. */
    readonly details?: boolean;
    readonly signal?: AbortSignal;
}

/** Options accepted by `fundamentalSequence`. */
export interface SequenceOptions {
    /** Maximum number of samples. */
    readonly take?: number;
    /** Total sampling budget across the stream. */
    readonly budget?: number;
    readonly signal?: AbortSignal;
}

/** Options accepted by `rank`. */
export interface RankOptions {
    /** Scale the rank is expressed in. Defaults to `ordinal`. */
    readonly scale?: RankScale;
    /** Pinned scale rule version, when a scale is named explicitly. */
    readonly version?: string;
    /** Include the ordered derivation. Defaults to `false`. */
    readonly details?: boolean;
    readonly signal?: AbortSignal;
}

/** Options accepted by `convert`. */
export interface ConvertOptions {
    readonly to: SystemId;
    /** Include the ordered derivation. Defaults to `false`. */
    readonly details?: boolean;
    readonly signal?: AbortSignal;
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
    readonly bridge?: BridgeReference;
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

/** Wire fundamental-sequence report. */
export interface WireFsReport {
    readonly status: 'expanded' | 'not-applicable' | 'budget-exhausted';
    readonly system: string;
    readonly input: string;
    readonly normalized: string;
    readonly index: number;
    readonly result?: string;
    readonly budget: BudgetReport;
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** Wire conversion report. */
export interface WireConvertReport {
    readonly status: 'converted' | 'undecided';
    readonly from: WireOperandReport;
    readonly to_system: string;
    readonly result?: WireOperandReport;
    readonly bridge?: BridgeReference;
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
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
    readonly ordinal_value: 'exact' | 'unavailable';
    readonly rules: readonly RuleReference[];
}
