/**
 * Browser facade over the generated wasm-bindgen module.
 *
 * Build the package before importing it:
 *   pnpm --filter @sxo/googology-unknown-wasm32 build
 *
 * Requests and results are typed JS objects. Mathematical integers cross the
 * boundary as bigint; notation rules remain in the Rust core.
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

/** Returns the core version. */
export async function version() {
    const api = await loadGoogologyWasm();
    return api.version();
}

/** Returns the system capability matrix. */
export async function systems() {
    const api = await loadGoogologyWasm();
    return api.systems();
}

/** Returns the rule registry. */
export async function rules() {
    const api = await loadGoogologyWasm();
    return api.rules();
}

/** Returns the bridge registry. */
export async function bridges() {
    const api = await loadGoogologyWasm();
    return api.bridges();
}

/** Parses one operand. */
export async function parse(request) {
    const api = await loadGoogologyWasm();
    return api.parse(request);
}

/** Parses a notation that keeps its literal written form. */
export async function parseTree(request) {
    const api = await loadGoogologyWasm();
    return api.parse_tree(request);
}

/** Compares two operands. */
export async function compare(request) {
    const api = await loadGoogologyWasm();
    return api.compare(request);
}

/** Ranks one operand. */
export async function rank(request) {
    const api = await loadGoogologyWasm();
    return api.rank(request);
}

/** Observes one fundamental-sequence step. */
export async function fs(request) {
    const api = await loadGoogologyWasm();
    return api.fs(request);
}

/** Evaluates one derivation hierarchy. */
export async function growth(request) {
    const api = await loadGoogologyWasm();
    return api.growth(request);
}

/** Continues one growth evaluation from its recorded state. */
export async function growthResume(request) {
    const api = await loadGoogologyWasm();
    return api.growth_resume(request);
}

/** Performs one deterministic derivation step. */
export async function step(request) {
    const api = await loadGoogologyWasm();
    return api.step(request);
}

/** Drives one sample, run or chop request through the unified executor. */
export async function drive(request) {
    const api = await loadGoogologyWasm();
    return api.drive(request);
}

/** Converts one operand to another system. */
export async function convert(request) {
    const api = await loadGoogologyWasm();
    return api.convert(request);
}

/** Renders a TeX fragment. The native export already returns the raw string. */
export async function tex(request) {
    const api = await loadGoogologyWasm();
    return api.tex(request);
}

/** Renders an abyss figure. */
export async function diagramAbyss(request) {
    const api = await loadGoogologyWasm();
    return api.diagram_abyss(request);
}

/** Renders the same term with the original word at the bottom. */
export async function diagramMountain(request) {
    const api = await loadGoogologyWasm();
    return api.diagram_mountain(request);
}

/** Renders already-computed expansion samples. */
export async function diagramExpansion(request) {
    const api = await loadGoogologyWasm();
    return api.diagram_expansion(request);
}

/** Renders already-recorded reduction steps. */
export async function diagramReduction(request) {
    const api = await loadGoogologyWasm();
    return api.diagram_reduction(request);
}

/** Renders a recorded block expansion without re-running expansion. */
export async function diagramBlock(request) {
    const api = await loadGoogologyWasm();
    return api.diagram_block(request);
}
