/**
 * Wire types shared with the Rust core.
 *
 * Field names are snake_case because they are protocol fields of the native
 * boundary. The TypeScript API keeps the same names so a report can be printed
 * without a translation table.
 */

/** Registered notation systems. */
export type SystemId = 'nat' | 'cnf' | 'bms';

/** The three comparison kinds this product keeps separate. */
export type ComparisonKind = 'finite-size' | 'ordinal-order' | 'growth-strength';

/** A system-qualified operand. */
export interface Operand {
    readonly system: SystemId;
    readonly term: string;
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

/** One operand after parsing. */
export interface OperandReport {
    readonly system: string;
    readonly input: string;
    readonly normalized: string;
}

/** One reasoning step. */
export interface ReasoningStep {
    readonly rule: string;
    readonly statement: string;
    readonly detail?: string;
}

/** Why a judgement is undecided or not applicable. */
export interface Reason {
    readonly code: string;
    readonly message: string;
}

/** Comparison report. */
export interface CompareReport {
    readonly status: 'decided' | 'undecided';
    readonly kind: ComparisonKind;
    readonly left: OperandReport;
    readonly right: OperandReport;
    readonly relation?: 'lt' | 'eq' | 'gt';
    readonly compared_in?: string;
    readonly converted_left?: string;
    readonly converted_right?: string;
    readonly bridge?: BridgeReference;
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** One justified bound. */
export interface Bound {
    readonly value: string;
    readonly rule: RuleReference;
}

/** Rank report. */
export interface RankReport {
    readonly status: 'exact' | 'interval' | 'undecided';
    readonly kind: ComparisonKind;
    readonly system: string;
    readonly input: string;
    readonly normalized: string;
    readonly value?: string;
    readonly lower?: Bound;
    readonly upper?: Bound;
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** Fundamental-sequence observation report. */
export interface FsReport {
    readonly status: 'expanded' | 'not-applicable' | 'budget-exhausted';
    readonly system: string;
    readonly input: string;
    readonly normalized: string;
    readonly index: number;
    readonly result?: string;
    readonly budget: {
        readonly limit: number;
        readonly used: number;
        readonly remaining: number;
    };
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** Conversion report. */
export interface ConvertReport {
    readonly status: 'converted' | 'undecided';
    readonly from: OperandReport;
    readonly to_system: string;
    readonly result?: OperandReport;
    readonly bridge?: BridgeReference;
    readonly rules: readonly RuleReference[];
    readonly reasoning: readonly ReasoningStep[];
    readonly reason?: Reason;
}

/** Capability declaration of one system. */
export interface SystemInfo {
    readonly id: SystemId;
    readonly version: string;
    readonly domain: string;
    readonly comparison_kinds: readonly ComparisonKind[];
    readonly operations: readonly string[];
    readonly fundamental_sequence: boolean;
    readonly ordinal_value: 'exact' | 'unavailable';
    readonly rules: readonly RuleReference[];
}

/** Options for one fundamental-sequence call. */
export interface FsOptions {
    readonly index?: number;
    readonly budget?: number;
}

/** Options for one observation stream. */
export interface ObserveOptions {
    readonly start?: number;
    readonly budget?: number;
}
