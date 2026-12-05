/**
 * `new Gog()` assembly over the native core.
 *
 * The class owns argument ergonomics and the on-demand observation stream. It
 * never duplicates parsing, ordering or expansion rules.
 */

import { GogError } from './errors.js';
import * as service from './service.js';
import type {
    BridgeInfo,
    CompareReport,
    ComparisonKind,
    ConvertReport,
    FsOptions,
    FsReport,
    ObserveOptions,
    Operand,
    RankReport,
    RuleInfo,
    SystemId,
    SystemInfo,
} from './types.js';

const SYSTEM_IDS: readonly SystemId[] = ['nat', 'cnf', 'bms'];

/** Whether `value` is a registered system id. */
export function isSystemId(value: string): value is SystemId {
    return (SYSTEM_IDS as readonly string[]).includes(value);
}

/**
 * Parses `system:term`, or a bare term with the supplied default system.
 *
 * The separator is the first colon; no supported term syntax contains a colon.
 */
export function parseOperand(raw: string, defaultSystem?: string): Operand {
    const trimmed = raw.trim();
    const separator = trimmed.indexOf(':');
    if (separator > 0) {
        const prefix = trimmed.slice(0, separator).trim();
        if (isSystemId(prefix)) {
            return { system: prefix, term: trimmed.slice(separator + 1).trim() };
        }
        if (/^[a-z][a-z0-9-]*$/i.test(prefix)) {
            throw new GogError('system/unknown', `unknown system \`${prefix}\`; use nat, cnf or bms`);
        }
    }
    if (defaultSystem !== undefined) {
        if (!isSystemId(defaultSystem)) {
            throw new GogError('system/unknown', `unknown system \`${defaultSystem}\`; use nat, cnf or bms`);
        }
        return { system: defaultSystem, term: trimmed };
    }
    throw new GogError(
        'input/system-required',
        `qualify the term as \`system:term\` (nat, cnf or bms) or pass --system`,
    );
}

/** Options accepted by {@link Gog.compare} and {@link Gog.rank}. */
export interface KindOptions {
    readonly kind?: ComparisonKind;
    readonly system?: SystemId;
}

/** Googology session. */
export class Gog {
    /** Compares two operands. Bare strings may use `options.system`. */
    compare(left: Operand | string, right: Operand | string, options: KindOptions = {}): CompareReport {
        const leftOperand = typeof left === 'string' ? parseOperand(left, options.system) : left;
        const rightOperand =
            typeof right === 'string' ? parseOperand(right, options.system ?? leftOperand.system) : right;
        return service.compare(leftOperand, rightOperand, options.kind);
    }

    /** Ranks one operand. Bare strings may use `options.system`. */
    rank(operand: Operand | string, options: KindOptions = {}): RankReport {
        const value = typeof operand === 'string' ? parseOperand(operand, options.system) : operand;
        return service.rank(value, options.kind);
    }

    /** Observes one fundamental-sequence step. */
    fs(operand: Operand | string, options: FsOptions = {}): FsReport {
        const value = typeof operand === 'string' ? parseOperand(operand) : operand;
        return service.fs(value, options.index ?? 0, options.budget ?? 8192);
    }

    /**
     * Opens a bounded, on-demand observation stream.
     *
     * Each `next()` performs at most one expansion. A completed expansion, an
     * inapplicable rule and budget exhaustion are different results.
     */
    observe(operand: Operand | string, options: ObserveOptions = {}): FsObservation {
        const value = typeof operand === 'string' ? parseOperand(operand) : operand;
        return new FsObservation(value, options);
    }

    /** Executes a registered same-system or cross-system conversion. */
    convert(operand: Operand | string, to: string): ConvertReport {
        const value = typeof operand === 'string' ? parseOperand(operand) : operand;
        if (!isSystemId(to)) {
            throw new GogError('system/unknown', `unknown target system \`${to}\`; use nat, cnf or bms`);
        }
        return service.convert(value, to);
    }

    /** Reads the capability matrix. */
    systems(): SystemInfo[] {
        return service.systems();
    }

    /** Reads the rule registry. */
    rules(): RuleInfo[] {
        return service.rules();
    }

    /** Reads the bridge registry. */
    bridges(): BridgeInfo[] {
        return service.bridges();
    }

    /** Reads the native binding version. */
    version(): string {
        return service.version();
    }
}

/** A bounded fundamental-sequence observation stream. */
export class FsObservation {
    private readonly operand: Operand;
    private index: number;
    private remaining: number;
    private finished = false;

    constructor(operand: Operand, options: ObserveOptions = {}) {
        this.operand = operand;
        this.index = options.start ?? 0;
        this.remaining = options.budget ?? 8192;
        if (!Number.isSafeInteger(this.index) || this.index < 0) {
            throw new GogError('input/out-of-domain', 'the observation index must be a non-negative safe integer');
        }
        if (!Number.isSafeInteger(this.remaining) || this.remaining < 0) {
            throw new GogError('input/out-of-domain', 'the observation budget must be a non-negative safe integer');
        }
    }

    /** Whether no further step can be observed. */
    get done(): boolean {
        return this.finished;
    }

    /**
     * Produces the next observation, or `undefined` after a terminal result.
     *
     * A terminal result (`not-applicable` or `budget-exhausted`) is returned
     * once; subsequent calls return `undefined`.
     */
    next(): FsReport | undefined {
        if (this.finished) {
            return undefined;
        }
        const report = service.fs(this.operand, this.index, this.remaining);
        if (report.status === 'expanded') {
            this.remaining = Math.max(0, this.remaining - report.budget.used);
            this.index += 1;
        } else {
            this.finished = true;
        }
        return report;
    }
}
