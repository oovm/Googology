/**
 * Orthogonal native operations.
 *
 * One function performs one operation and returns data. Argument parsing,
 * display text and exit codes belong to `cli.ts`.
 */

import { NotImplementedError, GogError, errorCodes, type GogErrorCode } from './errors.js';
import { nativeBinding } from './native.js';
import type {
    BridgeInfo,
    CompareReport,
    ComparisonKind,
    ConvertReport,
    FsReport,
    Operand,
    RankReport,
    RuleInfo,
    SystemInfo,
} from './types.js';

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

function translate(error: unknown): GogError {
    if (error instanceof GogError) {
        return error;
    }
    const message = error instanceof Error ? error.message : String(error);
    const separator = message.indexOf(': ');
    const code = separator > 0 ? message.slice(0, separator) : '';
    if (knownCodes.has(code)) {
        return new GogError(code as GogErrorCode, message.slice(separator + 2));
    }
    return new GogError('native/error', message, { cause: error });
}

/** Reads the version of the installed addon. */
export function version(): string {
    return decode<string>(() => binding('version').version());
}

/** Reads the capability matrix. */
export function systems(): SystemInfo[] {
    return decode<SystemInfo[]>(() => binding('systems').systems());
}

/** Reads the rule registry. */
export function rules(): RuleInfo[] {
    return decode<RuleInfo[]>(() => binding('rules').rules());
}

/** Reads the bridge registry. */
export function bridges(): BridgeInfo[] {
    return decode<BridgeInfo[]>(() => binding('bridges').bridges());
}

/** Compares two operands. */
export function compare(left: Operand, right: Operand, kind?: ComparisonKind): CompareReport {
    const request = { left, right, kind: kind ?? null };
    return decode<CompareReport>(() => binding('compare').compare(JSON.stringify(request)));
}

/** Ranks one operand. */
export function rank(operand: Operand, kind?: ComparisonKind): RankReport {
    const request = { system: operand.system, term: operand.term, kind: kind ?? null };
    return decode<RankReport>(() => binding('rank').rank(JSON.stringify(request)));
}

/** Observes one fundamental-sequence step. */
export function fs(operand: Operand, index: number, budget: number): FsReport {
    const request = { system: operand.system, term: operand.term, index, budget };
    return decode<FsReport>(() => binding('fs').fs(JSON.stringify(request)));
}

/** Converts one operand to a target system. */
export function convert(operand: Operand, to: Operand['system']): ConvertReport {
    const request = { from: operand, to };
    return decode<ConvertReport>(() => binding('convert').convert(JSON.stringify(request)));
}
