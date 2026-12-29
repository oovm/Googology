/**
 * Public result types and the native wire protocol.
 *
 * Public results are camelCase. Wire fields are snake_case because they are
 * protocol fields of the Rust boundary; `service.ts` maps between the two.
 * Terms and their operations live in `terms.ts`.
 */

/** Registered notation systems. */
export type SystemId = 'nat' | 'cnf' | 'bms' | 'veblen' | 'bocf' | 'mocf' | 'hydra' | 'goodstein' | 'pss' | 'prss' | '0-y' | '1-y' | 'w-y';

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
    /** Use the official ω-Y legBasedAscension=true expansion; valid only for `w-y`. */
    readonly legBasedAscension?: boolean;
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
    /** Use the official ω-Y legBasedAscension=true expansion; valid only for `w-y`. */
    readonly legBasedAscension?: boolean;
    /** Total work budget across the recorded steps. */
    readonly budget?: number;
    readonly signal?: AbortSignal;
}

/** Figure families implemented by the current build. */
export type DiagramKind = 'abyss' | 'mountain' | 'expansion' | 'block';

/** How an expansion figure reads its edges. */
export type ExpansionMode = 'fundamental-sequence' | 'continuous' | 'steps';

/** Inclusive range of observations actually drawn. */
export interface DiagramRange {
    readonly from: bigint;
    readonly to: bigint;
    readonly count: number;
}

/** Why a figure stopped before the requested range. */
export interface DiagramStop {
    readonly code: string;
    readonly message: string;
    readonly atIndex?: bigint;
}

/** One expansion record behind an edge in a figure summary. */
export interface DiagramStep {
    readonly index: bigint;
    readonly from: string;
    readonly result?: string;
    readonly rule?: string;
    readonly status: 'expanded' | 'not-applicable' | 'budget-exhausted';
}

/** How a checked block-root candidate compared with the target value. */
export type CandidateRelation = 'less' | 'equal' | 'greater' | 'unknown';

/** One checked candidate during block-root selection. */
export interface BlockCandidate {
    readonly column: number;
    readonly value: string;
    /** `false` marks a skipped candidate that must not become a parent edge. */
    readonly accepted: boolean;
    /**
     * Comparison between the candidate value and the target value.
     * Absent on legacy records, which cannot tell an equal skip from a greater one.
     */
    readonly relation?: CandidateRelation;
}

/** One matrix cell that receives the ascension offset. */
export interface AscendedCell {
    readonly column: number;
    readonly row: number;
}

/** Structural block expansion record, shared by PSS, PrSS and 0-Y figures. */
export interface DiagramBlock {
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
    readonly ascended?: readonly AscendedCell[];
    readonly result: string;
    readonly candidates: readonly BlockCandidate[];
}

/** The readings of one abyss figure; switching keeps every leg and cell address. */
export type AbyssView = 'numbers' | 'matrix' | 'positions';

/** One tracked parent relation in an abyss figure. */
export interface AbyssTrackedLeg {
    readonly depth: number;
    readonly child: number;
    readonly parent: number;
    /** Difference in the numbers view; absent in the matrix view. */
    readonly difference?: string;
}

/** One cell address in an abyss figure. */
export interface AbyssCellRef {
    readonly row: number;
    readonly column: number;
}

/** One cell of the numbers view. */
export interface AbyssValue {
    readonly row: number;
    readonly column: number;
    readonly value: string;
    readonly kind: 'explicit' | 'unit' | 'auxiliary';
}

/** One displayed number in an abyss figure. */
export interface AbyssNumber {
    readonly row: number;
    readonly column: number;
    readonly value: string;
}

/** One parent address in an abyss figure. */
export interface AbyssParent {
    readonly depth: number;
    readonly column: number;
    readonly parent?: number;
}

/** Rule-layer structure shared by both readings of an abyss figure. */
export interface AbyssStructure {
    readonly columns: number;
    readonly depths: number;
    /** Whether the numbers and matrix readings can be switched in place. */
    readonly pairable: boolean;
    /** Canonical BMS matrix; absent for an all-ones word or zero matrix. */
    readonly matrix?: string;
    /** Why the two readings cannot be paired. */
    readonly pairBlock?: string;
    /** Per-cell numeric readings when verified. */
    readonly values?: readonly AbyssValue[];
    /** Per-cell sequence indices. */
    readonly levels: readonly AbyssNumber[];
    /** Parent column addresses by depth and column. */
    readonly parents: readonly AbyssParent[];
}

/** Stable address of one endpoint in a mountain layer or slice. */
export interface AbyssDifferenceEndpoint {
    readonly slice: number;
    readonly leaf: number;
    readonly position: number;
    /** Display column; absent when the endpoint lies outside the shown window. */
    readonly column?: number;
    readonly value: string;
}

/** The two real source endpoints of one difference cell. */
export interface AbyssDifferenceEndpoints {
    readonly minuend: AbyssDifferenceEndpoint;
    readonly subtrahend: AbyssDifferenceEndpoint;
}

/** One cross-layer/cross-slice difference leg in an abyss figure. */
export interface AbyssDifferenceLeg {
    readonly depth: number;
    readonly column: number;
    readonly value: string;
    readonly minuend: AbyssDifferenceEndpoint;
    readonly subtrahend: AbyssDifferenceEndpoint;
}

/** One cell in a sparse original-position row. */
export interface AbyssLaneCell {
    readonly position: number;
    readonly column: number;
    readonly value: string;
    /** Parent column within the same row; absent when there is no parent. */
    readonly parent?: number;
    /** Real source endpoints when this cell is a difference; absent for ordinary cells. */
    readonly difference?: AbyssDifferenceEndpoints;
}

/** One layer/slice row in a sparse-position abyss figure. */
export interface AbyssLaneRow {
    /** Stable layer or DFS slice address, independent of display direction. */
    readonly index: number;
    /** Visible row label, for example ω×2+1 on a w-y contour. */
    readonly label: string;
    readonly kind: 'layer' | 'slice' | 'row';
    readonly cells: readonly AbyssLaneCell[];
}

/** Sparse original-position rows for 1-Y, w-Y, PSS and PrSS abyss figures. */
export interface AbyssLanes {
    readonly columns: number;
    readonly totalRows: number;
    readonly sparse: boolean;
    readonly rows: readonly AbyssLaneRow[];
}

/** Machine-readable abyss figure summary. */
export interface AbyssSummary {
    readonly view: AbyssView;
    readonly structure: AbyssStructure;
    /** Sparse original-position rows; absent for paired 0-Y/BMS figures. */
    readonly lanes?: AbyssLanes;
    readonly cells: readonly AbyssNumber[];
    /** Row slots including the trailing auxiliary all-ones row. */
    readonly rowSlots: number;
    readonly tracked?: number;
    readonly trackedLegs: readonly AbyssTrackedLeg[];
    readonly trackedCells: readonly AbyssCellRef[];
    /** Every difference cell's real source legs; absent when the figure has no differences. */
    readonly differenceLegs?: readonly AbyssDifferenceLeg[];
    readonly drawnNumbers: number;
    readonly matrixCells: number;
    readonly legs: number;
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
    /** Column entries, indexed by column, for a block or expansion figure. */
    readonly levels?: readonly string[];
    /** Parent references, indexed by column, for a block or expansion figure. */
    readonly parents?: readonly (number | null)[];
    /** Expansion records, for an expansion figure. */
    readonly steps?: readonly DiagramStep[];
    /** Row cells indexed by column then row, for a lane figure. */
    readonly cells?: readonly (readonly string[])[];
    /** Parent addresses indexed by column then row. */
    readonly parentRows?: readonly (readonly (number | null)[])[];
    /** Active row marked in a block or multi-row figure. */
    readonly activeRow?: number;
    /** Structured block record, for a block figure. */
    readonly block?: DiagramBlock;
    /** Shared addresses for both abyss and mountain figures. */
    readonly abyss?: AbyssSummary;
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

// The typed chains (`parse`, `compare`, `rank`, `convert`, `tex`, `fs`,
// `growth`, `growth_resume`, `step`, `drive`, `diagram_*`, registries) are
// generated from the Rust `#[object]` / `#[wasm_object]` definitions, so the
// Node addon, the WASM package and TypeScript share one source.
// `pnpm types:wire` rewrites them; `--check` fails on drift.
export type {
    AbyssRequest,
    CompareRequest,
    ConvertRequest,
    ExpansionRequest,
    OperandRequest,
    ParseRequest,
    RankRequest,
    ReductionRequest,
    TexRequest,
    WireAbyssCellRef,
    WireAbyssLaneCell,
    WireAbyssLaneRow,
    WireAbyssLanes,
    WireAbyssNumber,
    WireAbyssParent,
    WireAbyssStructure,
    WireAbyssSummary,
    WireAbyssTrackedLeg,
    WireAbyssValue,
    WireBound,
    WireBridgeInfo,
    WireBlockCandidate,
    WireBlockExpansion,
    WireDiagramCell,
    WireDiagramParent,
    WireBridgeReference,
    WireBmsExpansion,
    WireBudgetReport,
    WireCompareReport,
    WireConvertEdge,
    WireConvertReport,
    WireDiagramRange,
    WireDiagramReport,
    WireDiagramStep,
    WireDiagramStop,
    WireDiagramSummary,
    WireDriveEdge,
    WireDriveReport,
    WireFsReport,
    WireFsRequest,
    WireGrowthFrame,
    WireGrowthReport,
    WireGrowthState,
    WireOperandReport,
    WireParseReport,
    WireRankReport,
    WireReason,
    WireReasoningStep,
    WireRuleInfo,
    WireRuleReference,
    WireStepReport,
    WireSystemInfo,
    WireYExpansion,
} from './wire.generated.js';
