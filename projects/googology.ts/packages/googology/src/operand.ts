/**
 * Command-line operand syntax: `system:term` or a bare term plus `--system`.
 *
 * This helper is internal. The SDK requires an explicit system on every
 * `parse` call, so one string never acquires two meanings silently.
 */

import { GoogologyError } from './errors.js';
import type { SystemId } from './types.js';

const SYSTEM_IDS: readonly SystemId[] = [
    'nat',
    'cnf',
    'bms',
    'veblen',
    'bocf',
    'mocf',
    'hydra',
    'goodstein',
    'pss',
    '0y',
];

/** Whether `value` is a registered system id. */
export function isSystemId(value: string): value is SystemId {
    return (SYSTEM_IDS as readonly string[]).includes(value);
}

/** A system-qualified surface term. */
export interface Operand {
    readonly system: SystemId;
    readonly term: string;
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
            throw new GoogologyError('system/unknown', `unknown system \`${prefix}\`; use a registered system id`, {
                params: { system: prefix },
            });
        }
    }
    if (defaultSystem !== undefined) {
        if (!isSystemId(defaultSystem)) {
            throw new GoogologyError('system/unknown', `unknown system \`${defaultSystem}\`; use a registered system id`, {
                params: { system: defaultSystem },
            });
        }
        return { system: defaultSystem, term: trimmed };
    }
    throw new GoogologyError(
        'input/system-required',
        'qualify the term as `system:term` or pass --system',
    );
}
