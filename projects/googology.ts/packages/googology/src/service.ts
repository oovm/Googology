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
    BridgeInfo,
    ComparisonKind,
    GrowthState,
    Hierarchy,
    RuleInfo,
    SystemId,
    WireCompareReport,
    WireConvertReport,
    WireDiagramReport,
    WireDiagramStep,
    WireDriveReport,
    WireFsReport,
    WireGrowthFrame,
    WireGrowthReport,
    WireGrowthState,
    WireParseReport,
    WireRankReport,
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

function decode<T>(work: () => string): T {
    try {
        return JSON.parse(work()) as T;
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
    const diagnostic = decodeDiagnostic(message);
    if (diagnostic !== undefined) {
        return new GoogologyError(diagnostic.code as GoogologyErrorCode, diagnostic.code, {
            params: diagnostic.params,
        });
    }
    const separator = message.indexOf(': ');
    const code = separator > 0 ? message.slice(0, separator) : '';
    if (knownCodes.has(code)) {
        return new GoogologyError(code as GoogologyErrorCode, message.slice(separator + 2));
    }
    return new GoogologyError('native/error', message, { cause: error });
}

/** Reads the version of the installed addon. */
export function version(): string {
    return decode<string>(() => binding('version').version());
}

/** Reads the capability matrix. */
export function systems(): WireSystemInfo[] {
    return decode<WireSystemInfo[]>(() => binding('systems').systems());
}

/** Reads the rule registry. */
export function rules(): RuleInfo[] {
    return decode<RuleInfo[]>(() => binding('rules').rules());
}

/** Reads the bridge registry. */
export function bridges(): BridgeInfo[] {
    return decode<BridgeInfo[]>(() => binding('bridges').bridges());
}

/** Parses and normalizes one operand. */
export function parse(system: SystemId, term: string): WireParseReport {
    const request = { operand: { system, term } };
    return decode<WireParseReport>(() => binding('parse').parse(JSON.stringify(request)));
}

/** Parses a notation that keeps its literal written form. */
export function parseTree(system: SystemId, term: string): WireParseReport {
    const request = { operand: { system, term } };
    return decode<WireParseReport>(() => binding('parse_tree').parse_tree(JSON.stringify(request)));
}

/** Compares two operands. */
export function compare(left: RequestOperand, right: RequestOperand, kind?: ComparisonKind): WireCompareReport {
    const request = { left, right, kind: kind ?? null };
    return decode<WireCompareReport>(() => binding('compare').compare(JSON.stringify(request)));
}

/** Ranks one operand. */
export function rank(system: SystemId, term: string, kind?: ComparisonKind): WireRankReport {
    const request = { system, term, kind: kind ?? null };
    return decode<WireRankReport>(() => binding('rank').rank(JSON.stringify(request)));
}

/** Observes one fundamental-sequence step. */
export function fs(system: SystemId, term: string, index: bigint, budget: number): WireFsReport {
    const request = { system, term, index: index.toString(), budget };
    return decode<WireFsReport>(() => binding('fs').fs(JSON.stringify(request)));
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
    const request = {
        system,
        term,
        hierarchy,
        index: index.toString(),
        budget,
        basis: basis ?? null,
        steps: steps ?? null,
    };
    return decode<WireGrowthReport>(() => binding('growth').growth(JSON.stringify(request)));
}

/** Converts a wire growth state into its public bigint form. */
export function decodeGrowthState(wire: WireGrowthState): GrowthState {
    return {
        hierarchy: wire.hierarchy,
        system: wire.system,
        input: wire.input,
        index: BigInt(wire.index),
        basis: wire.basis,
        value: wire.value === undefined ? undefined : BigInt(wire.value),
        stack: wire.stack.map((frame) => decodeGrowthFrame(frame)),
    };
}

function decodeGrowthFrame(frame: WireGrowthFrame): GrowthState['stack'][number] {
    if (frame.kind === 'add-one') {
        return { kind: 'add-one' };
    }
    const system = frame.system ?? '';
    const text = frame.text ?? '';
    if (frame.kind === 'repeat') {
        return { kind: 'repeat', system, text, remaining: BigInt(frame.remaining ?? '0'), next_depth: frame.next_depth ?? 0 };
    }
    return { kind: 'eval', system, text, index: BigInt(frame.index ?? '0'), depth: frame.depth ?? 0 };
}

/** Converts a public growth state back into its wire form. */
export function encodeGrowthState(state: GrowthState): WireGrowthState {
    return {
        hierarchy: state.hierarchy,
        system: state.system,
        input: state.input,
        index: state.index.toString(),
        basis: state.basis,
        value: state.value?.toString(),
        stack: state.stack.map((frame) =>
            frame.kind === 'eval'
                ? { kind: 'eval', system: frame.system, text: frame.text, index: frame.index.toString(), depth: frame.depth }
                : frame.kind === 'repeat'
                  ? {
                        kind: 'repeat',
                        system: frame.system,
                        text: frame.text,
                        remaining: frame.remaining.toString(),
                        next_depth: frame.next_depth,
                    }
                  : { kind: 'add-one' },
        ),
    };
}

/** Continues one growth evaluation from its public state. */
export function resumeGrowth(state: GrowthState, budget: number, steps?: number): WireGrowthReport {
    const request = { state: encodeGrowthState(state), budget, steps: steps ?? null };
    return decode<WireGrowthReport>(() => binding('growth_resume').growth_resume(JSON.stringify(request)));
}

/** Performs one deterministic derivation step. */
export function step(system: SystemId, term: string, copies = 1n): WireStepReport {
    const request = { system, term, copies: copies.toString() };
    return decode<WireStepReport>(() => binding('step').step(JSON.stringify(request)));
}

/** Shape of one unified drive request. */
export interface DriveRequest {
    readonly op: 'fs' | 'step' | 'chop';
    readonly mode?: 'sample' | 'run';
    readonly indices?: readonly bigint[];
    readonly copies?: readonly bigint[];
    readonly count?: number;
    readonly budget: number;
}

/** Drives one request through the unified executor. */
export function drive(system: SystemId, term: string, request: DriveRequest): WireDriveReport {
    const body = {
        system,
        term,
        op: request.op,
        mode: request.mode ?? null,
        indices: request.indices?.map((index) => index.toString()) ?? null,
        copies: request.copies?.map((count) => count.toString()) ?? null,
        count: request.count ?? null,
        budget: request.budget,
    };
    return decode<WireDriveReport>(() => binding('drive').drive(JSON.stringify(body)));
}

/** Renders a mountain figure from a BM4 term and its derived parent references. */
export function diagramMountain(term: string): WireDiagramReport {
    return decode<WireDiagramReport>(() => binding('diagram_mountain').diagram_mountain(JSON.stringify({ term })));
}

/** Renders already-computed fundamental-sequence samples; no expansion runs here. */
export function diagramExpansion(
    system: SystemId,
    samples: readonly string[],
    source?: string,
    stop?: { readonly code: string; readonly message: string; readonly at_index?: number },
): WireDiagramReport {
    const request = { system, source: source ?? null, samples, stop: stop ?? null };
    return decode<WireDiagramReport>(() => binding('diagram_expansion').diagram_expansion(JSON.stringify(request)));
}

/** Renders one parsed term as a TeX fragment. */
export function tex(system: SystemId, term: string): string {
    return decode<string>(() => binding('tex').tex(JSON.stringify({ system, term })));
}

/** Renders already-recorded reduction steps; no expansion runs here. */
export function diagramReduction(
    system: SystemId,
    source: string,
    steps: readonly WireDiagramStep[],
): WireDiagramReport {
    const request = { system, source, steps };
    return decode<WireDiagramReport>(() => binding('diagram_reduction').diagram_reduction(JSON.stringify(request)));
}

/** Converts one operand to a target system. */
export function convert(from: RequestOperand, to: SystemId, require: 'ordinal' | 'image' = 'ordinal'): WireConvertReport {
    const request = { from, to, require };
    return decode<WireConvertReport>(() => binding('convert').convert(JSON.stringify(request)));
}
