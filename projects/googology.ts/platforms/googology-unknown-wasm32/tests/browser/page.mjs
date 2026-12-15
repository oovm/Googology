// Browser host for the WASM HTTP contract.
//
// The page imports the built package over HTTP, so the glue fetches
// `pkg/gog_wasm_bg.wasm` itself; a Node-only byte load would hide a broken
// MIME type or a missing payload. The status element carries the result for a
// human or a browser-driven check.
import { drive, fs, growth, growthResume, loadGoogologyWasm, parse } from '../../src/index.js';
import { runEdgeContract } from '../contract-cases.mjs';

const status = document.querySelector('#status');
const detail = document.querySelector('#detail');

try {
    await loadGoogologyWasm();
    // 2^53 + 1 is not representable as a JS number, so a float round trip fails here.
    const exact = 9_007_199_254_740_993n;
    const observed = await fs({ system: 'cnf', term: 'ω', index: exact, budget: 1000n });
    if (observed.index !== exact) {
        throw new Error(`fs index came back as ${typeof observed.index} ${String(observed.index)}`);
    }
    const evaluated = await growth({ system: 'nat', term: '0', hierarchy: 'hardy', index: exact, budget: 1000n, steps: 100n });
    if (evaluated.status !== 'evaluated' || evaluated.value !== exact) {
        throw new Error(`growth returned ${String(evaluated.status)} ${String(evaluated.value)}`);
    }
    // The frozen object edge contract runs on this host too: the browser engine
    // must reach the same decisions and field paths as the Node bindings.
    const edges = await runEdgeContract({
        rejectPrefix: 'wasm/argument-invalid: ',
        fs,
        parse,
        drive,
        growthResume,
    });
    status.textContent = `wasm http contract ok ${String(observed.index)} (${edges.length} edge cases)`;
    status.dataset.status = 'ok';
} catch (error) {
    status.textContent = String(error);
    status.dataset.status = 'error';
    detail.textContent = error?.stack ?? '';
}
