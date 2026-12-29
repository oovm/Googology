/**
 * Orthogonal native operations.
 *
 * One function performs one native operation and returns wire data. Argument
 * shaping, status mapping, display text and exit codes belong to the layers
 * above.
 */

import { GoogologyError, NotImplementedError, errorCodes, type GoogologyErrorCode } from './errors.js';
import { nativeBinding } from './native.js';
import type {
    AbyssView,
    BridgeInfo,
    ComparisonKind,
    GrowthState,
    Hierarchy,
    ReasoningStep,
    RuleInfo,
    SystemId,
    WireCompareReport,
    WireConvertReport,
    WireDiagramReport,
    WireDiagramStep,
    WireDriveReport,
    WireFsReport,
    WireGrowthReport,
    WireGrowthState,
    WireParseReport,
    WireRankReport,
    WireReasoningStep,
    WireStepReport,
    WireSystemInfo,
} from './types.js';

/** A system-qualified term in the native request shape. */
export interface RequestOperand {
    readonly system: SystemId;
    readonly term: string;
}

const knownCodes = new Set<string>(errorCodes);

function binding(feature: string) {
    const native = nativeBinding();
    if (!native) {
        throw new NotImplementedError(feature);
    }
    return native;
}

function invoke<T>(work: () => unknown): T {
    try {
        return work() as T;
    } catch (error) {
        throw translate(error);
    }
}

interface WireDiagnostic {
    readonly code: string;
    readonly params: Readonly<Record<string, unknown>>;
}

function decodeDiagnostic(message: string): WireDiagnostic | undefined {
    if (!message.startsWith('{')) {
        return undefined;
    }
    try {
        const value = JSON.parse(message) as { code?: unknown; params?: unknown };
        if (typeof value.code !== 'string' || !knownCodes.has(value.code)) {
            return undefined;
        }
        const params =
            typeof value.params === 'object' && value.params !== null
                ? (value.params as Readonly<Record<string, unknown>>)
                : {};
        return { code: value.code, params };
    } catch {
        return undefined;
    }
}

function translate(error: unknown): GoogologyError {
    if (error instanceof GoogologyError) {
        return error;
    }
    const message = error instanceof Error ? error.message : String(error);
    // Both bindings throw JS errors with `code` and `detail`, so the structured
    // path no longer parses the message.
    const record = (typeof error === 'object' && error !== null ? error : undefined) as
        | { readonly code?: unknown; readonly detail?: unknown }
        | undefined;
    const code = typeof record?.code === 'string' ? record.code : undefined;
    if (code !== undefined && knownCodes.has(code)) {
        const detail = record?.detail;
        const params =
            typeof detail === 'object' && detail !== null && typeof (detail as { params?: unknown }).params === 'object'
                && (detail as { params?: unknown }).params !== null
                ? ((detail as { params: Readonly<Record<string, unknown>> }).params)
                : {};
        return new GoogologyError(code as GoogologyErrorCode, message, { params });
    }
    const diagnostic = decodeDiagnostic(message);
    if (diagnostic !== undefined) {
        return new GoogologyError(diagnostic.code as GoogologyErrorCode, diagnostic.code, {
            params: diagnostic.params,
        });
    }
    const separator = message.indexOf(': ');
    const prefix = separator > 0 ? message.slice(0, separator) : '';
    if (knownCodes.has(prefix)) {
        return new GoogologyError(prefix as GoogologyErrorCode, message.slice(separator + 2));
    }
    return new GoogologyError('native/error', message, { cause: error });
}

/** Reads the version of the installed addon. */
export function version(): string {
    return invoke<string>(() => binding('version').version());
}

/** Reads the capability matrix. */
export function systems(): WireSystemInfo[] {
    return invoke<WireSystemInfo[]>(() => binding('systems').systems());
}

/** Reads the rule registry. */
export function rules(): RuleInfo[] {
    return invoke<RuleInfo[]>(() => binding('rules').rules());
}

/** Reads the bridge registry. */
export function bridges(): BridgeInfo[] {
    return invoke<BridgeInfo[]>(() => binding('bridges').bridges());
}

/** Parses and normalizes one operand. */
export function parse(system: SystemId, term: string): WireParseReport {
    return invoke<WireParseReport>(() => binding('parse').parse({ operand: { system, term } }));
}

/** Parses a notation that keeps its literal written form. */
export function parseTree(system: SystemId, term: string): WireParseReport {
    return invoke<WireParseReport>(() => binding('parse_tree').parse_tree({ operand: { system, term } }));
}

/** Compares two operands. */
export function compare(left: RequestOperand, right: RequestOperand, kind?: ComparisonKind): WireCompareReport {
    return invoke<WireCompareReport>(() =>
        binding('compare').compare({ left, right, ...(kind === undefined ? {} : { kind }) }),
    );
}

/** Ranks one operand. */
export function rank(system: SystemId, term: string, kind?: ComparisonKind): WireRankReport {
    return invoke<WireRankReport>(() =>
        binding('rank').rank({ system, term, ...(kind === undefined ? {} : { kind }) }),
    );
}

/** Observes one fundamental-sequence step. */
export function fs(
    system: SystemId,
    term: string,
    index: bigint,
    budget: number,
    legBasedAscension?: boolean,
): WireFsReport {
    return invoke<WireFsReport>(() =>
        binding('fs').fs({
            system,
            term,
            index,
            budget: BigInt(budget),
            ...(legBasedAscension === undefined ? {} : { legBasedAscension }),
        }),
    );
}

/** Evaluates a derivation hierarchy on one operand's CNF value. */
export function growth(
    system: SystemId,
    term: string,
    hierarchy: Hierarchy,
    index: bigint,
    budget: number,
    basis?: string,
    steps?: number,
): WireGrowthReport {
    return invoke<WireGrowthReport>(() =>
        binding('growth').growth({
            system,
            term,
            hierarchy,
            index,
            budget: BigInt(budget),
            ...(basis === undefined ? {} : { basis }),
            ...(steps === undefined ? {} : { steps: BigInt(steps) }),
        }),
    );
}

/** Narrows generated reasoning steps to the public union of step kinds. */
export function wireReasoning(steps: readonly WireReasoningStep[]): ReasoningStep[] {
    return steps.map((step) => ({ rule: step.rule, kind: step.kind as ReasoningStep['kind'], params: { ...step.params } }));
}

/** Narrows a generated tag to the public comparison-kind union; Rust owns the tag set. */
export function wireKind(kind: string): ComparisonKind {
    return kind as ComparisonKind;
}

/** Converts a wire growth state into its public bigint form. */
export function decodeGrowthState(wire: WireGrowthState): GrowthState {
    return {
        hierarchy: wire.hierarchy,
        system: wire.system,
        input: wire.input,
        index: wire.index,
        basis: wire.basis,
        value: wire.value,
        stack: wire.stack.map((frame) => {
            if (frame.kind === 'add-one') {
                return { kind: 'add-one' };
            }
            const system = frame.system ?? '';
            const text = frame.text ?? '';
            if (frame.kind === 'repeat') {
                return {
                    kind: 'repeat',
                    system,
                    text,
                    remaining: frame.remaining ?? 0n,
                    next_depth: frame.next_depth ?? 0,
                };
            }
            return { kind: 'eval', system, text, index: frame.index ?? 0n, depth: frame.depth ?? 0 };
        }),
    };
}

/** Converts a public growth state back into its wire form. */
export function encodeGrowthState(state: GrowthState): WireGrowthState {
    // Wire types own mutable arrays; copy them so the public readonly state
    // stays immutable from the caller's point of view.
    return { ...state, stack: state.stack.map((frame) => ({ ...frame })) };
}

/** Continues one growth evaluation from its public state. */
export function resumeGrowth(state: GrowthState, budget: number, steps?: number): WireGrowthReport {
    return invoke<WireGrowthReport>(() =>
        binding('growth_resume').growth_resume({
            state: encodeGrowthState(state),
            budget: BigInt(budget),
            ...(steps === undefined ? {} : { steps: BigInt(steps) }),
        }),
    );
}

/** Performs one deterministic derivation step. */
export function step(system: SystemId, term: string, copies = 1n): WireStepReport {
    return invoke<WireStepReport>(() => binding('step').step({ system, term, copies }));
}

/** Shape of one unified drive request. */
export interface DriveRequest {
    readonly op: 'fs' | 'step' | 'chop';
    readonly mode?: 'sample' | 'run';
    readonly indices?: readonly bigint[];
    readonly copies?: readonly bigint[];
    readonly index?: bigint;
    readonly count?: number;
    readonly budget: number;
    readonly legBasedAscension?: boolean;
}

/** Drives one request through the unified executor. */
export function drive(system: SystemId, term: string, request: DriveRequest): WireDriveReport {
    return invoke<WireDriveReport>(() =>
        binding('drive').drive({
            system,
            term,
            op: request.op,
            budget: BigInt(request.budget),
            ...(request.mode === undefined ? {} : { mode: request.mode }),
            ...(request.indices === undefined ? {} : { indices: [...request.indices] }),
            ...(request.copies === undefined ? {} : { copies: [...request.copies] }),
            ...(request.index === undefined ? {} : { index: request.index }),
            ...(request.count === undefined ? {} : { count: BigInt(request.count) }),
            ...(request.legBasedAscension === undefined ? {} : { legBasedAscension: request.legBasedAscension }),
        }),
    );
}

/** The two directions share one request shape and the same rule layer. */
export function diagramAbyss(
    system: SystemId,
    term: string,
    view?: AbyssView,
    track?: number,
    kind: 'abyss' | 'mountain' = 'abyss',
): WireDiagramReport {
    const method = kind === 'mountain' ? 'diagram_mountain' : 'diagram_abyss';
    return invoke<WireDiagramReport>(() =>
        binding(method)[method]({
            system,
            term,
            ...(view === undefined ? {} : { view }),
            ...(track === undefined ? {} : { track: BigInt(track) }),
        }),
    );
}

/** Renders already-computed fundamental-sequence samples; no expansion runs here. */
export function diagramExpansion(
    system: SystemId,
    samples: readonly string[],
    source?: string,
    stop?: { readonly code: string; readonly message: string; readonly at_index?: bigint },
    indices: readonly bigint[] = [],
    rules: readonly string[] = [],
): WireDiagramReport {
    return invoke<WireDiagramReport>(() =>
        binding('diagram_expansion').diagram_expansion({
            system,
            samples: [...samples],
            indices: [...indices],
            rules: [...rules],
            ...(source === undefined ? {} : { source }),
            ...(stop === undefined ? {} : { stop }),
        }),
    );
}

/** Renders a structured block expansion record; no expansion runs here. */
export function diagramBlock(
    system: SystemId,
    input: string | undefined,
    record: import('./types.js').DiagramBlock,
): WireDiagramReport {
    return invoke<WireDiagramReport>(() =>
        binding('diagram_block').diagram_block({
            system,
            ...(input === undefined ? {} : { input }),
            record: {
                ...(record.rule === undefined ? {} : { rule: record.rule }),
                ...(record.root === undefined ? {} : { root: record.root }),
                ...(record.activeRow === undefined ? {} : { activeRow: record.activeRow }),
                ...(record.width === undefined ? {} : { width: record.width }),
                good: [...record.good],
                bad: [...record.bad],
                copies: record.copies,
                ...(record.head === undefined ? {} : { head: record.head }),
                ...(record.removed === undefined ? {} : { removed: record.removed }),
                added: [...record.added],
                delta: [...record.delta],
                ascended: (record.ascended ?? []).map((cell) => ({ column: cell.column, row: cell.row })),
                result: record.result,
                candidates: record.candidates.map((candidate) => ({
                    column: candidate.column,
                    value: candidate.value,
                    accepted: candidate.accepted,
                    relation: candidate.relation ?? 'unknown',
                })),
            },
        }),
    );
}

/** Renders one parsed term as a TeX fragment. */
export function tex(system: SystemId, term: string): string {
    return invoke<string>(() => binding('tex').tex({ system, term }));
}

/** Renders already-recorded reduction steps; no expansion runs here. */
export function diagramReduction(
    system: SystemId,
    source: string,
    steps: readonly WireDiagramStep[],
): WireDiagramReport {
    return invoke<WireDiagramReport>(() => binding('diagram_reduction').diagram_reduction({ system, source, steps: [...steps] }));
}

/** Converts one operand to a target system. */
export function convert(from: RequestOperand, to: SystemId, require: 'ordinal' | 'image' = 'ordinal'): WireConvertReport {
    return invoke<WireConvertReport>(() => binding('convert').convert({ from, to, require }));
}
