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
    Hierarchy,
    RuleInfo,
    SystemId,
    WireCompareReport,
    WireConvertReport,
    WireDiagramReport,
    WireDiagramStep,
    WireDriveReport,
    WireFsReport,
    WireGrowthReport,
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
): WireGrowthReport {
    const request = { system, term, hierarchy, index: index.toString(), budget, basis: basis ?? null };
    return decode<WireGrowthReport>(() => binding('growth').growth(JSON.stringify(request)));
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
