/**
 * Stable error surface of `@sxo/googology`.
 *
 * Codes are contract. The Rust core derives them from its error variants; the
 * CLI localizes display text around them and never parses the message. Callers
 * switch on `code` and structured `params`, never on `message`.
 */

/** Every stable code this package may report. */
export const errorCodes = [
    'input/empty',
    'input/parse',
    'input/out-of-domain',
    'input/system-required',
    'input/too-large',
    'system/unknown',
    'system/disabled',
    'nat/invalid-integer',
    'nat/too-large',
    'cnf/invalid-term',
    'cnf/coefficient-overflow',
    'bms/invalid-term',
    'bms/height-mismatch',
    'bms/unsupported-height',
    'bms/out-of-domain',
    'bms/value-out-of-range',
    'bms/too-large',
    'veblen/invalid-term',
    'veblen/too-large',
    'bocf/invalid-term',
    'bocf/non-standard-term',
    'bocf/out-of-domain',
    'bocf/too-large',
    'mocf/invalid-term',
    'mocf/non-standard-term',
    'mocf/out-of-domain',
    'mocf/too-large',
    'hydra/invalid-term',
    'hydra/too-large',
    'goodstein/invalid-term',
    'goodstein/too-large',
    'pss/invalid-term',
    'pss/out-of-domain',
    'pss/value-out-of-range',
    'pss/too-large',
    'prss/invalid-term',
    'prss/out-of-domain',
    'prss/value-out-of-range',
    'prss/too-large',
    '0-y/invalid-term',
    '0-y/out-of-domain',
    '0-y/value-out-of-range',
    '0-y/too-large',
    '1-y/invalid-term',
    '1-y/out-of-domain',
    '1-y/value-out-of-range',
    '1-y/too-large',
    '1-y/expansion-failed',
    'w-y/invalid-term',
    'w-y/out-of-domain',
    'w-y/value-out-of-range',
    'w-y/too-large',
    'w-y/expansion-failed',
    'compare/kind-not-supported',
    'diagram/unsupported',
    'diagram/invalid-option',
    'bridge/unregistered',
    'bridge/out-of-domain',
    'rule/not-applicable',
    'rule/unavailable',
    'budget/exhausted',
    'growth/value-overflow',
    'growth/too-deep',
    'growth/no-fundamental-sequence',
    'operation/aborted',
    'resource/output-limit',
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
export type GoogologyErrorCode = (typeof errorCodes)[number];

/** Structured, machine-readable detail attached to an error. */
export type GoogologyErrorParams = Readonly<Record<string, unknown>>;

/** Options accepted by {@link GoogologyError}. */
export interface GoogologyErrorOptions {
    readonly params?: GoogologyErrorParams;
    readonly recoverable?: boolean;
    readonly cause?: unknown;
}

/** Every failure thrown or rejected by this package. */
export class GoogologyError extends Error {
    /** Stable, comparable code. */
    readonly code: GoogologyErrorCode;
    /** Structured details for programmatic handling. */
    readonly params: GoogologyErrorParams;
    /** Whether retrying with different input can succeed. */
    readonly recoverable: boolean;

    constructor(code: GoogologyErrorCode, message: string, options: GoogologyErrorOptions = {}) {
        super(message, options.cause === undefined ? undefined : { cause: options.cause });
        this.name = 'GoogologyError';
        this.code = code;
        this.params = options.params ?? {};
        this.recoverable = options.recoverable ?? false;
    }
}

/** Reported when the optional native addon is absent. */
export class NotImplementedError extends GoogologyError {
    constructor(feature: string, message = `\`${feature}\` needs the native addon, which is not installed`) {
        super('native/unavailable', message, { params: { feature } });
        this.name = 'NotImplementedError';
    }
}

/** Narrows an unknown thrown value to {@link GoogologyError}. */
export function isGoogologyError(value: unknown): value is GoogologyError {
    return value instanceof GoogologyError;
}

/** Throws `operation/aborted` when the caller has cancelled the operation. */
export function throwIfAborted(signal: AbortSignal | undefined): void {
    if (signal?.aborted === true) {
        throw new GoogologyError('operation/aborted', 'the operation was cancelled', {
            recoverable: true,
            params: { reason: signal.reason instanceof Error ? signal.reason.message : String(signal.reason ?? '') },
        });
    }
}
