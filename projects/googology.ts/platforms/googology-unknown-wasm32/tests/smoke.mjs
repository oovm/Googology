import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { fs, growth, loadGoogologyWasm, parse, tex } from '../src/index.js';

const here = path.dirname(fileURLToPath(import.meta.url));
// `wae wasm smoke` hands the staged package over in WAE_WASM_PACKAGE; a direct
// run reads the package that ships next to the tests.
const packageDir = process.env.WAE_WASM_PACKAGE ?? path.join(here, '..', 'pkg');
const bytes = await readFile(path.join(packageDir, 'gog_wasm_bg.wasm'));
await loadGoogologyWasm({ module_or_path: bytes });

const exact = 9_007_199_254_740_993n;

const parsed = await parse({ operand: { system: 'nat', term: '5' } });
assert.equal(parsed.normalized, '5');

const observed = await fs({ system: 'cnf', term: 'ω', index: exact, budget: 1000n });
assert.equal(typeof observed.index, 'bigint');
assert.equal(observed.index, exact);

const evaluated = await growth({ system: 'nat', term: '0', hierarchy: 'hardy', index: exact, budget: 1000n, steps: 100n });
assert.equal(typeof evaluated.value, 'bigint');
assert.equal(evaluated.value, exact);
// Reasoning parameters keep exact integers as decimal strings on both ends.
const integers = evaluated.reasoning.flatMap((step) =>
    ['index', 'value'].filter((key) => key in step.params).map((key) => step.params[key]),
);
assert.ok(integers.length > 0);
for (const value of integers) {
    assert.equal(typeof value, 'string');
    assert.match(value, /^\d+$/);
}
assert.equal(evaluated.reasoning.find((step) => step.kind === 'evaluate').params.value, `${exact}`);

assert.equal(typeof (await tex({ system: 'cnf', term: 'ω' })), 'string');

await assert.rejects(
    () => parse({ operand: { system: 'nat', term: 5 } }),
    (error) => String(error).includes('wasm/argument-invalid'),
);

console.log('wasm object protocol ok');
