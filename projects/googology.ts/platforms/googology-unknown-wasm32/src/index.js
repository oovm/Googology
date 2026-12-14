/**
 * Browser facade over the generated wasm-bindgen module.
 *
 * Build the package before importing it:
 *   pnpm --filter @sxo/googology-unknown-wasm32 build
 *
 * The facade only parses JSON strings and initializes the module. Notation
 * rules remain in the Rust core.
 */

import init, * as wasm from '../pkg/gog_wasm.js';

let ready;

/**
 * Loads and initializes the WASM module once.
 *
 * A browser passes nothing and the generated module fetches its own file.
 * A Node or Worker host may pass `{ module_or_path }` with bytes, a module or
 * a response so initialization does not depend on a network fetch.
 */
export function loadGoogologyWasm(input) {
    if (ready === undefined) {
        ready = init(input).then(() => wasm);
    }
    return ready;
}

function decode(text) {
    return JSON.parse(text);
}

/** Returns the core version. */
export async function version() {
    const api = await loadGoogologyWasm();
    return api.version();
}

/** Returns the system capability matrix. */
export async function systems() {
    const api = await loadGoogologyWasm();
    return decode(api.systems());
}

/** Returns the rule registry. */
export async function rules() {
    const api = await loadGoogologyWasm();
    return decode(api.rules());
}

/** Returns the bridge registry. */
export async function bridges() {
    const api = await loadGoogologyWasm();
    return decode(api.bridges());
}

/** Parses one operand. */
export async function parse(request) {
    const api = await loadGoogologyWasm();
    return decode(api.parse(JSON.stringify(request)));
}

/** Parses a notation that keeps its literal written form. */
export async function parseTree(request) {
    const api = await loadGoogologyWasm();
    return decode(api.parse_tree(JSON.stringify(request)));
}

/** Compares two operands. */
export async function compare(request) {
    const api = await loadGoogologyWasm();
    return decode(api.compare(JSON.stringify(request)));
}

/** Ranks one operand. */
export async function rank(request) {
    const api = await loadGoogologyWasm();
    return decode(api.rank(JSON.stringify(request)));
}

/** Observes one fundamental-sequence step. */
export async function fs(request) {
    const api = await loadGoogologyWasm();
    return decode(api.fs(JSON.stringify(request)));
}

/** Evaluates one derivation hierarchy. */
export async function growth(request) {
    const api = await loadGoogologyWasm();
    return decode(api.growth(JSON.stringify(request)));
}

/** Continues one growth evaluation from its recorded state. */
export async function growthResume(request) {
    const api = await loadGoogologyWasm();
    return decode(api.growth_resume(JSON.stringify(request)));
}

/** Performs one deterministic derivation step. */
export async function step(request) {
    const api = await loadGoogologyWasm();
    return decode(api.step(JSON.stringify(request)));
}

/** Drives one sample, run or chop request through the unified executor. */
export async function drive(request) {
    const api = await loadGoogologyWasm();
    return decode(api.drive(JSON.stringify(request)));
}

/** Converts one operand to another system. */
export async function convert(request) {
    const api = await loadGoogologyWasm();
    return decode(api.convert(JSON.stringify(request)));
}

/** Renders a TeX fragment. The native export already returns the raw string. */
export async function tex(request) {
    const api = await loadGoogologyWasm();
    return api.tex(JSON.stringify(request));
}

/** Renders a mountain figure. */
export async function diagramMountain(request) {
    const api = await loadGoogologyWasm();
    return decode(api.diagram_mountain(JSON.stringify(request)));
}

/** Renders already-computed expansion samples. */
export async function diagramExpansion(request) {
    const api = await loadGoogologyWasm();
    return decode(api.diagram_expansion(JSON.stringify(request)));
}

/** Renders already-recorded reduction steps. */
export async function diagramReduction(request) {
    const api = await loadGoogologyWasm();
    return decode(api.diagram_reduction(JSON.stringify(request)));
}
