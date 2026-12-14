/**
 * Package-level exports only.
 *
 * Notation readers live in `@sxo/googology/notation`. Operations live in
 * `@sxo/googology/operations`. This root entry intentionally does not flatten
 * either group, so importing it never installs a second API surface.
 */

export { version } from './service.js';
export { GoogologyError, NotImplementedError, errorCodes, isGoogologyError } from './errors.js';
export type { GoogologyErrorCode, GoogologyErrorOptions, GoogologyErrorParams } from './errors.js';
