// Cross-binding parity: the same requests through the Node addon and through
// the WASM module must produce the same report field by field. Wide integers
// cross both boundaries as bigint, so 2^53+1 must survive unchanged.
//
// The addon is required from the sibling platform package; when it has not been
// built yet the script reports a skip instead of failing the WASM-only job.
import assert from 'node:assert/strict';
import { createRequire } from 'node:module';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const require = createRequire(import.meta.url);
const addonPath = path.join(here, '..', '..', `googology-${process.platform}-${process.arch}`, `gog.${process.platform}-${process.arch}.node`);
const wasmRoot = path.join(here, '..');

if (!fs.existsSync(addonPath)) {
    console.log('parity skip: no native addon next to the WASM package');
    process.exit(0);
}

const native = require(addonPath);
const wasm = await import(pathToFileURL(path.join(wasmRoot, 'src', 'index.js')).href);
await wasm.loadGoogologyWasm({ module_or_path: fs.readFileSync(path.join(wasmRoot, 'pkg', 'gog_wasm_bg.wasm')) });

const exact = 9_007_199_254_740_993n;

/** Run one request on both bindings and require byte-identical reports. */
async function same(label, request, wasmLabel = label) {
    const fromNative = native[label](request);
    const fromWasm = await wasm[wasmLabel](request);
    assert.deepEqual(fromWasm, fromNative, label);
    return fromNative;
}

assert.equal(await wasm.version(), native.version());
same('parse', { operand: { system: 'cnf', term: 'ω^2 + 1' } });
same('compare', { left: { system: 'nat', term: '1' }, right: { system: 'nat', term: '2' } });
same('rank', { system: 'cnf', term: 'ω' });
same('convert', { from: { system: 'nat', term: '5' }, to: 'cnf' });
assert.equal(await wasm.tex({ system: 'cnf', term: 'ω^2' }), native.tex({ system: 'cnf', term: 'ω^2' }));

// H₀(n) = n keeps 2^53+1 exact in the report, the reasoning parameters and the
// value; this is the case a number-based boundary would round to 2^53.
const hardZero = await same('growth', { system: 'nat', term: '0', hierarchy: 'hardy', index: exact, budget: 1000n, steps: 100n });
assert.equal(typeof hardZero.value, 'bigint');
assert.equal(hardZero.value, exact);
const evaluated = hardZero.reasoning.find((step) => step.kind === 'evaluate');
assert.equal(evaluated.params.value, exact);

// A fundamental-sequence sample and a hydra chop keep the same event indices.
const sampled = await same('fs', { system: 'cnf', term: 'ω', index: exact, budget: 1000n });
assert.equal(sampled.index, exact);
assert.equal(sampled.result, `${exact + 1n}`);
await same('drive', { system: 'cnf', term: 'ω^2', op: 'fs', mode: 'sample', indices: [0n, 1n, exact], budget: 1000n });
const chopped = await same('drive', { system: 'hydra', term: '((()))', op: 'chop', copies: [1n, 2n], budget: 1000n });
assert.equal(typeof chopped.steps[1].event.copies, 'bigint');
assert.equal(chopped.steps[1].event.copies, 2n);
await same('step', { system: 'hydra', term: '((()))', copies: 2n });

// A bounded run leaves the same resume state on both ends, and each binding can
// continue the other's state without drift.
const bounded = await same('growth', { system: 'cnf', term: 'ω', hierarchy: 'hardy', index: 2n, budget: 1000n, steps: 1n });
assert.equal(bounded.status, 'running');
assert.ok(bounded.state !== undefined);
// The state is plain data: each binding continues the other's record.
const resumed = await same('growth_resume', { state: bounded.state, budget: 1000n, steps: 100n }, 'growthResume');
assert.equal(resumed.status, 'evaluated');
const crossResumed = await wasm.growthResume({ state: native.growth({
    system: 'cnf', term: 'ω', hierarchy: 'hardy', index: 2n, budget: 1000n, steps: 1n,
}).state, budget: 1000n, steps: 100n });
assert.deepEqual(crossResumed, resumed);

// Wide-integer fields only accept bigint on both ends: a string or a number is
// rejected before the domain runs, with the field path in the message.
for (const index of [`${exact}`, 5]) {
    const invalid = { system: 'cnf', term: 'ω', index };
    assert.throws(() => native.fs(invalid), /argument-invalid: expected bigint at `index`/);
    await assert.rejects(() => wasm.fs(invalid), /argument-invalid: expected bigint at `index`/);
}

console.log('binding parity ok');
