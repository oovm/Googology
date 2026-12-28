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
    'prss',
    '0-y',
    '1-y',
    'w-y',
];

const LEGACY_SYSTEM_ALIASES: Readonly<Record<string, SystemId>> = { '0y': '0-y' };

/** Whether `value` is a registered system id. */
export function isSystemId(value: string): value is SystemId {
    return (SYSTEM_IDS as readonly string[]).includes(value);
}

/** Normalizes user input to a registered system id; legacy `0y` reads as `0-y`. */
export function normalizeSystemId(value: string): SystemId | undefined {
    const mapped = LEGACY_SYSTEM_ALIASES[value] ?? value;
    return isSystemId(mapped) ? mapped : undefined;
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
        const system = normalizeSystemId(prefix);
        if (system !== undefined) {
            return { system, term: trimmed.slice(separator + 1).trim() };
        }
        if (/^[a-z][a-z0-9-]*$/i.test(prefix)) {
            throw new GoogologyError('system/unknown', `unknown system \`${prefix}\`; use a registered system id`, {
                params: { system: prefix },
            });
        }
    }
    if (defaultSystem !== undefined) {
        const system = normalizeSystemId(defaultSystem);
        if (system === undefined) {
            throw new GoogologyError('system/unknown', `unknown system \`${defaultSystem}\`; use a registered system id`, {
                params: { system: defaultSystem },
            });
        }
        return { system, term: trimmed };
    }
    throw new GoogologyError(
        'input/system-required',
        'qualify the term as `system:term` or pass --system',
    );
}
