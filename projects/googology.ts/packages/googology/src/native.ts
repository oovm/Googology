/**
 * Native addon discovery.
 *
 * The addon maps values only. The platform package is an optional dependency;
 * when it is absent, calls report `native/unavailable` instead of inventing a
 * result.
 */

import { createRequire } from 'node:module';

const requireNative = createRequire(import.meta.url);

/** Exports of the built addon. Every call returns a JSON string. */
export interface NativeBinding {
    version(): string;
    systems(): string;
    rules(): string;
    bridges(): string;
    parse(requestJson: string): string;
    parse_tree(requestJson: string): string;
    compare(requestJson: string): string;
    rank(requestJson: string): string;
    fs(requestJson: string): string;
    growth(requestJson: string): string;
    growth_resume(requestJson: string): string;
    step(requestJson: string): string;
    drive(requestJson: string): string;
    convert(requestJson: string): string;
    tex(requestJson: string): string;
    diagram_mountain(requestJson: string): string;
    diagram_expansion(requestJson: string): string;
    diagram_reduction(requestJson: string): string;
}

let cached: NativeBinding | null | undefined;

/** Loads the addon once, or returns `undefined` when it is not installed. */
export function nativeBinding(): NativeBinding | undefined {
    if (cached === undefined) {
        cached = load();
    }
    return cached ?? undefined;
}

function load(): NativeBinding | null {
    for (const candidate of candidates()) {
        try {
            return requireNative(candidate) as NativeBinding;
        } catch (error) {
            if (candidate === explicitPath()) {
                throw error;
            }
            if (!isModuleNotFound(error, candidate)) {
                throw error;
            }
        }
    }
    return null;
}

function candidates(): string[] {
    const explicit = explicitPath();
    if (explicit) {
        return [explicit];
    }
    return [`@sxo/googology-${process.platform}-${process.arch}`];
}

function explicitPath(): string | undefined {
    const value = process.env.GOG_NATIVE;
    return value !== undefined && value.length > 0 ? value : undefined;
}

function isModuleNotFound(error: unknown, candidate: string): boolean {
    if (typeof error !== 'object' || error === null) {
        return false;
    }
    const code = (error as { code?: unknown }).code;
    const message = (error as Error).message.replace(/\\/g, '/');
    return code === 'MODULE_NOT_FOUND' && message.includes(candidate);
}
