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
import { runEdgeContract } from './contract-cases.mjs';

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

// The registries and the figure family are typed as well: the same payload
// shape must cross both bindings, and observation indices stay exact bigints.
assert.deepEqual(await wasm.systems(), native.systems());
assert.deepEqual(await wasm.rules(), native.rules());
assert.deepEqual(await wasm.bridges(), native.bridges());
const ridge = await same('diagram_abyss', { system: 'bms', term: '(0)(1)(2)' }, 'diagramAbyss');
assert.equal(typeof ridge.summary.drawn.from, 'bigint');
assert.equal(ridge.summary.kind, 'abyss');
const multi = await same('diagram_abyss', { system: 'bms', term: '(0,0)(1,1)(2,2)' }, 'diagramAbyss');
assert.equal(multi.summary.cells.length, 6);
const pssAbyss = await same('diagram_abyss', { system: 'pss', term: '(0,0)(1,1)(2,1)' }, 'diagramAbyss');
assert.deepEqual(pssAbyss.summary.parentRows.filter((cell) => cell.column === 2).map((cell) => cell.parent), [1, 0]);
await same('diagram_abyss', { system: 'prss', term: '1,2,3,3' }, 'diagramAbyss');
await same('diagram_abyss', { system: '0-y', term: '1,3,5' }, 'diagramAbyss');
await same('diagram_abyss', { system: '1-y', term: '1,4,16' }, 'diagramAbyss');
const contours = { system: 'w-y', term: '1,6,30,155,575,1046,867', track: 6n };
const down = await same('diagram_abyss', contours, 'diagramAbyss');
const up = await same('diagram_mountain', contours, 'diagramMountain');
assert.equal(up.summary.kind, 'mountain');
assert.equal(up.summary.abyss.lanes.rows[5].label, 'ω');
assert.deepEqual(up.summary.abyss, down.summary.abyss);
for (const [system, result] of [['1-y', '1,4,15,54'], ['w-y', '1,4,15,57,230,1011']]) {
    const expanded = await same('fs', { system, term: '1,4,16', index: 2n, budget: 1_000_000n });
    assert.equal(expanded.result, result);
}
const prssFs = await same('fs', { system: 'prss', term: '1,2,3,3', index: 1n, budget: 1_000_000n });
assert.equal(prssFs.result, '1,2,3,2,3');
assert.equal(prssFs.block.copies, 2n);
const prssBlock = await same(
    'diagram_block',
    {
        system: 'prss',
        input: '1,2,3,3',
        record: {
            root: 1,
            activeRow: 0,
            width: 2,
            good: ['1'],
            bad: ['2', '3'],
            copies: 2n,
            removed: '3',
            added: ['2', '3', '2', '3'],
            delta: [],
            result: '1,2,3,2,3',
            candidates: [{ column: 1, value: '1', accepted: true, relation: 'less' }],
            ascended: [],
        },
    },
    'diagramBlock',
);
assert.equal(prssBlock.summary.kind, 'block');
assert.equal(prssBlock.summary.edges, 0, 'block figures keep supplied candidate lists out of the drawn edge set');
const figure = await same(
    'diagram_expansion',
    { system: 'cnf', samples: ['ω', 'ω·2'], source: 'ω^2', indices: [], rules: [] },
    'diagramExpansion',
);
assert.equal(figure.summary.mode, 'fundamental-sequence');
const stopped = await same(
    'diagram_expansion',
    {
        system: 'cnf',
        samples: ['ω'],
        stop: { code: 'budget/exhausted', message: 'stopped', at_index: exact },
        indices: [],
        rules: [],
    },
    'diagramExpansion',
);
assert.equal(stopped.summary.stop.at_index, exact);
assert.equal(stopped.summary.truncated, false);
const nonContiguous = await same(
    'diagram_expansion',
    {
        system: 'cnf',
        samples: ['ω', 'ω·2'],
        source: 'ω^2',
        indices: [2n, exact],
        rules: [],
    },
    'diagramExpansion',
);
assert.deepEqual(nonContiguous.summary.steps.map((step) => step.index), [2n, exact]);
assert.equal(nonContiguous.summary.drawn.from, 2n);
assert.equal(nonContiguous.summary.drawn.to, exact);
const traced = await same('diagram_reduction', {
    system: 'cnf',
    source: 'ω^2',
    steps: [{ index: exact, from: 'ω^2', result: 'ω·2', rule: 'cnf/fundamental-sequence@1', status: 'expanded' }],
}, 'diagramReduction');
assert.equal(traced.summary.steps[0].index, exact);
const cancelledTrace = await same('diagram_reduction', {
    system: 'cnf',
    source: 'ω^2',
    steps: [
        { index: exact, from: 'ω^2', result: 'ω', rule: 'cnf/fundamental-sequence@1', status: 'expanded' },
        { index: exact, from: 'ω', status: 'cancelled' },
    ],
}, 'diagramReduction');
assert.equal(cancelledTrace.summary.stop.code, 'operation/aborted');
assert.equal(cancelledTrace.summary.steps.at(-1).status, 'cancelled');
assert.equal(cancelledTrace.svg.includes('cancelled'), true);
for (const [label, request] of [
    ['diagram_expansion', { system: 'goodstein', samples: ['1'], source: '1', indices: [], rules: [] }],
    ['diagram_reduction', { system: 'nat', source: '1', steps: [] }],
]) {
    assert.throws(() => native[label](request), (error) => error.code === 'diagram/unsupported');
    await assert.rejects(() => wasm[label === 'diagram_expansion' ? 'diagramExpansion' : 'diagramReduction'](request), (error) => error.code === 'diagram/unsupported');
}

// H₀(n) = n keeps 2^53+1 exact in the report, the reasoning parameters and the
// value; this is the case a number-based boundary would round to 2^53.
const hardZero = await same('growth', { system: 'nat', term: '0', hierarchy: 'hardy', index: exact, budget: 1000n, steps: 100n });
assert.equal(typeof hardZero.value, 'bigint');
assert.equal(hardZero.value, exact);
const evaluated = hardZero.reasoning.find((step) => step.kind === 'evaluate');
assert.equal(evaluated.params.value, `${exact}`);

// A fundamental-sequence sample and a hydra chop keep the same event indices.
const sampled = await same('fs', { system: 'cnf', term: 'ω', index: exact, budget: 1000n });
assert.equal(sampled.index, exact);
assert.equal(sampled.result, `${exact + 1n}`);
// The same typed chain carries the u64 upper edge and the budget snapshot.
const nearMax = await same('fs', { system: 'cnf', term: 'ω', index: 2n ** 64n - 2n, budget: 10n });
assert.equal(nearMax.index, 2n ** 64n - 2n);
assert.equal(nearMax.result, `${2n ** 64n - 1n}`);
assert.equal(typeof nearMax.budget.limit, 'bigint');
assert.equal(nearMax.budget.limit, 10n);
const exhausted = await same('fs', { system: 'cnf', term: 'ω', index: 0n, budget: 0n });
assert.equal(exhausted.status, 'budget-exhausted');
assert.equal(exhausted.budget.remaining, 0n);
await same('drive', { system: 'cnf', term: 'ω^2', op: 'fs', mode: 'sample', indices: [0n, 1n, exact], budget: 1000n });
const chopped = await same('drive', { system: 'hydra', term: '((()))', op: 'chop', copies: [1n, 2n], budget: 1000n });
// Drive events stay a JSON payload; wide counters inside remain decimal strings.
assert.equal(typeof chopped.steps[1].event.copies, 'string');
assert.equal(chopped.steps[1].event.copies, '2');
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
// Node resumes a state produced by WASM, and both match a one-shot evaluation.
const nativeResumed = native.growth_resume({
    state: (await wasm.growth({ system: 'cnf', term: 'ω', hierarchy: 'hardy', index: 2n, budget: 1000n, steps: 1n })).state,
    budget: 1000n,
    steps: 100n,
});
const oneShot = native.growth({ system: 'cnf', term: 'ω', hierarchy: 'hardy', index: 2n, budget: 1000n });
assert.equal(nativeResumed.status, oneShot.status);
assert.equal(nativeResumed.value, oneShot.value);
assert.equal(crossResumed.value, oneShot.value);

// The shared frame limit is 2^32-1; 2^32 is rejected by both ends before the
// domain runs, so wasm32 and native 64-bit make the same decision.
const frameMax = await same('growth', {
    system: 'cnf', term: 'ω', hierarchy: 'hardy', index: 2n, budget: 10n, steps: 4_294_967_295n,
});
assert.equal(frameMax.status, 'evaluated');
assert.equal(frameMax.index, 2n);
const tooMany = { system: 'cnf', term: 'ω', hierarchy: 'hardy', index: 2n, budget: 10n, steps: 4_294_967_296n };
assert.throws(() => native.growth(tooMany), (error) => error.code === 'input/out-of-domain');
await assert.rejects(() => wasm.growth(tooMany), (error) => error.code === 'input/out-of-domain');

// A zero budget keeps the same report envelope: bigint snapshot, stable reason.
const noBudget = await same('growth', {
    system: 'cnf', term: 'ω', hierarchy: 'hardy', index: 2n, budget: 0n, steps: 10n,
});
assert.equal(noBudget.status, 'budget-exhausted');
assert.equal(noBudget.budget.remaining, 0n);
assert.equal(noBudget.reason.code, 'budget/exhausted');

// Every wide-integer field is typed, so both ends reject the same shapes before
// the domain runs: number, decimal string, negative, u64 overflow and explicit
// null are not bigint. Missing optional fields stay valid.
for (const [label, index] of [
    ['string', `${exact}`],
    ['number', 5],
    ['negative', -1n],
    ['overflow', 2n ** 64n],
    ['null', null],
]) {
    const invalid = { system: 'cnf', term: 'ω', index };
    assert.throws(() => native.fs(invalid), /field `index`:/, label);
    await assert.rejects(() => wasm.fs(invalid), /field `index`:/, label);
}
assert.equal(native.fs({ system: 'cnf', term: 'ω' }).index, 0n);
assert.equal((await wasm.fs({ system: 'cnf', term: 'ω' })).index, 0n);

// The boundary accepts u64::MAX; the domain still owns the math error and both
// ends surface the same stable error code.
const atMax = { system: 'cnf', term: 'ω', index: 2n ** 64n - 1n, budget: 10n };
assert.throws(() => native.fs(atMax), (error) => error.code === 'cnf/coefficient-overflow');
await assert.rejects(() => wasm.fs(atMax), (error) => error.code === 'cnf/coefficient-overflow');

// The shared 0-Y corpus must decide identically on both bindings: same result,
// same block record, same stable error codes.
const corpus = JSON.parse(fs.readFileSync(path.join(here, '..', '..', '..', '..', '..', 'documentation', 'fixtures', '0y.json'), 'utf8'));
for (const testCase of corpus.cases) {
    const request = { system: '0-y', term: testCase.term, index: BigInt(testCase.index), budget: BigInt(testCase.budget ?? 1_000_000) };
    if (testCase.error !== undefined) {
        assert.throws(() => native.fs(request), (error) => error.code === testCase.error, `0y ${testCase.name}`);
        await assert.rejects(() => wasm.fs(request), (error) => error.code === testCase.error, `0y ${testCase.name}`);
        continue;
    }
    const report = await same('fs', request);
    if (testCase.status !== undefined) {
        assert.equal(report.status, testCase.status, `0y ${testCase.name}`);
        assert.equal(report.reason.code, testCase.code, `0y ${testCase.name}`);
        continue;
    }
    assert.equal(report.result, testCase.result, `0y ${testCase.name}`);
    if (testCase.record === undefined) {
        assert.equal(report.y, undefined, `0y ${testCase.name}: no record`);
        continue;
    }
    assert.ok(report.y !== undefined, `0y ${testCase.name}: record present`);
    for (const [field, wireField] of [
        ['root', 'root'],
        ['active_row', 'activeRow'],
        ['width', 'width'],
        ['head', 'head'],
        ['result', 'result'],
    ]) {
        assert.equal(report.y[wireField], testCase.record[field], `0y ${testCase.name}: ${field}`);
    }
    assert.equal(report.y.copies, BigInt(testCase.record.copies), `0y ${testCase.name}: copies`);
    for (const field of ['good', 'bad', 'added']) {
        assert.deepEqual(report.y[field], testCase.record[field], `0y ${testCase.name}: ${field}`);
    }
}

// The shared BM4 corpus must decide identically on both bindings, including
// the multi-row record with its active row and ascension offsets.
const bmsCorpus = JSON.parse(fs.readFileSync(path.join(here, '..', '..', '..', '..', '..', 'documentation', 'fixtures', 'bms.json'), 'utf8'));
for (const testCase of bmsCorpus.cases) {
    const request = { system: 'bms', term: testCase.term, index: BigInt(testCase.index), budget: 1_000_000n };
    if (testCase.error !== undefined) {
        assert.throws(() => native.fs(request), (error) => error.code === testCase.error, `bms ${testCase.name}`);
        await assert.rejects(() => wasm.fs(request), (error) => error.code === testCase.error, `bms ${testCase.name}`);
        continue;
    }
    const report = await same('fs', request);
    assert.equal(report.result, testCase.result, `bms ${testCase.name}`);
    if (testCase.record === null) {
        assert.equal(report.bms, undefined, `bms ${testCase.name}: no record`);
        continue;
    }
    if (testCase.record === undefined) {
        continue;
    }
    assert.ok(report.bms !== undefined, `bms ${testCase.name}: record present`);
    assert.equal(report.bms.root, testCase.record.root, `bms ${testCase.name}: root`);
    assert.equal(report.bms.copies, BigInt(testCase.record.copies), `bms ${testCase.name}: copies`);
    assert.equal(report.bms.result, testCase.record.result, `bms ${testCase.name}: result`);
    for (const field of ['good', 'bad', 'added']) {
        if (testCase.record[field] !== undefined) {
            assert.deepEqual(report.bms[field], testCase.record[field], `bms ${testCase.name}: ${field}`);
        }
    }
    if (testCase.record.active_row !== undefined) {
        assert.equal(report.bms.active_row, testCase.record.active_row, `bms ${testCase.name}: active row`);
        assert.deepEqual(report.bms.delta, testCase.record.delta, `bms ${testCase.name}: delta`);
    }
    else {
        assert.equal(report.bms.active_row, undefined, `bms ${testCase.name}: no multi-row fields`);
    }
}

// The frozen WAE object edge contract must decide identically on both hosts:
// same accept/reject, same normalized field path after the host prefix. The
// addon reports conversion failures as `argument 0 (request): ...`, the WASM
// glue as `wasm/argument-invalid: ...`; the shared cases strip those prefixes.
const nativeEdges = await runEdgeContract({
    rejectPrefix: 'argument 0 (request): ',
    fs: (request) => native.fs(request),
    parse: (request) => native.parse(request),
    drive: (request) => native.drive(request),
    growthResume: (request) => native.growth_resume(request),
});
const wasmEdges = await runEdgeContract({
    rejectPrefix: 'wasm/argument-invalid: ',
    fs: (request) => wasm.fs(request),
    parse: (request) => wasm.parse(request),
    drive: (request) => wasm.drive(request),
    growthResume: (request) => wasm.growthResume(request),
});
assert.deepEqual(wasmEdges, nativeEdges, 'edge contract');

// The per-system corpora (veblen, bocf, mocf, hydra, goodstein, pss, growth)
// must decide identically on both bindings: the same stable error code, the
// same status and reason, the same exact result, relation, bridge and basis.
const corpusOps = ['veblen', 'bocf', 'mocf', 'hydra', 'goodstein', 'pss', 'prss', '1y', 'wy', 'growth'];

/** Run one corpus case on one binding and return a comparable decision. */
async function corpusDecision(host, caseSpec) {
    const system = caseSpec.system ?? host.fileSystem;
    const operand = (value) => (typeof value === 'string' ? { system, term: value } : { system: value.system ?? system, term: value.term });
    const call = async () => {
        switch (caseSpec.op) {
            case 'parse':
                return { normalized: (await host.call('parse', { operand: { system, term: caseSpec.term } })).normalized };
            case 'parseTree':
                return { normalized: (await host.call('parseTree', { operand: { system, term: caseSpec.term } })).normalized };
            case 'fs': {
                const report = await host.call('fs', { system, term: caseSpec.term, index: BigInt(caseSpec.index), budget: BigInt(caseSpec.budget ?? 1_000_000) });
                return { status: report.status, result: report.result, code: report.reason?.code };
            }
            case 'compare': {
                const report = await host.call('compare', { left: { system, term: caseSpec.term }, right: operand(caseSpec.right) });
                return { status: report.status, relation: report.relation, code: report.reason?.code, bridge: report.bridge?.id };
            }
            case 'rank': {
                const report = await host.call('rank', { system, term: caseSpec.term });
                return { status: report.status, value: report.value, code: report.reason?.code };
            }
            case 'step': {
                const report = await host.call('step', { system, term: caseSpec.term, copies: caseSpec.copies === undefined ? undefined : BigInt(caseSpec.copies) });
                return { status: report.status, result: report.result };
            }
            case 'convert': {
                const report = await host.call('convert', { from: operand(caseSpec.from ?? caseSpec.term), to: caseSpec.to, require: caseSpec.require });
                return { status: report.status, result: report.result?.normalized, relation: report.relation, bridge: report.bridge?.id };
            }
            case 'growth': {
                const report = await host.call('growth', { system, term: caseSpec.term, hierarchy: caseSpec.hierarchy, index: BigInt(caseSpec.index), budget: BigInt(caseSpec.budget ?? 100_000), basis: caseSpec.basis });
                return { status: report.status, value: report.value, code: report.reason?.code, basis: report.basis };
            }
            case 'resume': {
                const request = { system, term: caseSpec.term, hierarchy: caseSpec.hierarchy, index: BigInt(caseSpec.index), budget: BigInt(caseSpec.budget ?? 100_000) };
                const splits = caseSpec.splits.map((split) => (split === 0 ? undefined : BigInt(split)));
                let report = await host.call('growth', { ...request, steps: splits[0] });
                for (const split of splits.slice(1)) {
                    report = await host.call('growthResume', { state: report.state, budget: request.budget, steps: split });
                }
                const oneShot = await host.call('growth', request);
                if (String(oneShot.value) !== String(report.value) || oneShot.status !== report.status) {
                    throw new Error(`${caseSpec.name}: the split chain drifted from the one-shot run`);
                }
                return { status: report.status, value: report.value };
            }
            default:
                throw new Error(`unknown corpus op ${caseSpec.op}`);
        }
    };
    try {
        return { decision: 'ok', ...(await call()) };
    } catch (error) {
        return { decision: 'error', code: error.code ?? `transport: ${error.message ?? error}` };
    }
}

/** Check one decision against the frozen corpus row. */
function checkCorpusCase(caseSpec, decision) {
    if (caseSpec.error !== undefined) {
        assert.equal('error', decision.decision, `${caseSpec.name}: must be rejected`);
        assert.equal(caseSpec.error, decision.code, `${caseSpec.name}: error code`);
        return;
    }
    assert.equal('ok', decision.decision, `${caseSpec.name}: must not fail (${decision.code ?? ''})`);
    if (caseSpec.op === 'parse' || caseSpec.op === 'parseTree') {
        assert.equal(caseSpec.normalized, decision.normalized, `${caseSpec.name}: normalized`);
        return;
    }
    const statusDefaults = { fs: 'expanded', compare: 'decided', rank: 'exact', step: 'stepped', convert: 'converted', growth: 'evaluated', resume: 'evaluated' };
    assert.equal(caseSpec.status ?? statusDefaults[caseSpec.op], decision.status, `${caseSpec.name}: status`);
    if (caseSpec.code !== undefined) {
        assert.equal(caseSpec.code, decision.code, `${caseSpec.name}: reason code`);
    }
    if (caseSpec.result !== undefined) {
        assert.equal(caseSpec.result, decision.result, `${caseSpec.name}: result`);
    }
    if (caseSpec.relation !== undefined) {
        assert.equal(caseSpec.relation, decision.relation, `${caseSpec.name}: relation`);
    }
    if (caseSpec.value !== undefined) {
        assert.equal(caseSpec.value, String(decision.value), `${caseSpec.name}: value`);
    }
    if (caseSpec.bridge !== undefined) {
        assert.equal(caseSpec.bridge, decision.bridge, `${caseSpec.name}: bridge`);
    }
    if (caseSpec.selectedBasis !== undefined) {
        assert.equal(caseSpec.selectedBasis, decision.basis, `${caseSpec.name}: basis`);
    }
}

const nativeCorpusHost = {
    fileSystem: null,
    call: (name, request) => {
        const label = name === 'parseTree' ? 'parse_tree' : name === 'growthResume' ? 'growth_resume' : name;
        return native[label](request);
    },
};
const wasmCorpusHost = { fileSystem: null, call: (name, request) => wasm[name](request) };

for (const fileSystem of corpusOps) {
    const corpus = JSON.parse(fs.readFileSync(path.join(here, '..', '..', '..', '..', '..', 'documentation', 'fixtures', `${fileSystem}.json`), 'utf8'));
    nativeCorpusHost.fileSystem = corpus.system === 'growth' ? undefined : corpus.system;
    wasmCorpusHost.fileSystem = nativeCorpusHost.fileSystem;
    for (const caseSpec of corpus.cases) {
        const fromNative = await corpusDecision(nativeCorpusHost, caseSpec);
        const fromWasm = await corpusDecision(wasmCorpusHost, caseSpec);
        assert.deepEqual(fromWasm, fromNative, `${caseSpec.name}: cross-binding decision`);
        checkCorpusCase(caseSpec, fromNative);
    }
}

console.log('binding parity ok');
