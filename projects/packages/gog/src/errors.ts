/**
 * Stable error surface of `@wae/gog`.
 *
 * Codes are contract. The Rust core derives them from its error variants; the
 * CLI localizes display text around them and never parses the message.
 */

/** Every stable code this package may report. */
export const errorCodes = [
    'input/empty',
    'input/parse',
    'input/out-of-domain',
    'input/system-required',
    'input/too-large',
    'system/unknown',
    'nat/invalid-integer',
    'nat/too-large',
    'cnf/invalid-term',
    'cnf/coefficient-overflow',
    'bms/invalid-term',
    'bms/height-mismatch',
    'bms/out-of-domain',
    'bms/value-out-of-range',
    'bms/too-large',
    'compare/kind-not-supported',
    'bridge/unregistered',
    'bridge/out-of-domain',
    'rule/not-applicable',
    'rule/unavailable',
    'budget/exhausted',
    'native/argument-invalid',
    'native/unavailable',
    'native/error',
    'internal',
    'cli/missing-argument',
    'cli/missing-option',
    'cli/invalid-option',
    'cli/invalid-number',
] as const;

/** Union of {@link errorCodes}. */
export type GogErrorCode = (typeof errorCodes)[number];

/** Options accepted by {@link GogError}. */
export interface GogErrorOptions {
    readonly recoverable?: boolean;
    readonly cause?: unknown;
}

/** Every failure thrown or rejected by this package. */
export class GogError extends Error {
    /** Stable, comparable code. */
    readonly code: GogErrorCode;
    /** Whether retrying with different input can succeed. */
    readonly recoverable: boolean;

    constructor(code: GogErrorCode, message: string, options: GogErrorOptions = {}) {
        super(message, options.cause === undefined ? undefined : { cause: options.cause });
        this.name = 'GogError';
        this.code = code;
        this.recoverable = options.recoverable ?? false;
    }
}

/** Reported when the optional native addon is absent. */
export class NotImplementedError extends GogError {
    constructor(feature: string, message = `\`${feature}\` needs the native addon, which is not installed`) {
        super('native/unavailable', message);
        this.name = 'NotImplementedError';
    }
}

/** Narrows an unknown thrown value to {@link GogError}. */
export function isGogError(value: unknown): value is GogError {
    return value instanceof GogError;
}
