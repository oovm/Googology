import assert from 'node:assert/strict';
import test from 'node:test';

import { CAPABILITY_OPERATIONS, DIAGRAM_AVAILABILITY, capabilityRows } from '../src/capabilities.js';

test('the support matrix covers all operations and the first two batches', () => {
    assert.equal(CAPABILITY_OPERATIONS.length, 8);
    const ids = new Set(capabilityRows().map((row) => row.id));
    for (const id of ['bms', 'pss', 'bm33', '0-y', 'bocf', 'mocf', 'hydra', 'goodstein', '1-y', 'w-y', 'zss-hydra', 'projection', 'upms', 'tbms', 'iii-y']) {
        assert.ok(ids.has(id), `missing ${id}`);
    }
    for (const row of capabilityRows()) {
        assert.ok(row.version.length > 0, `${row.id} needs a version`);
        assert.ok(row.scope.length > 0, `${row.id} needs a scope`);
        assert.equal(Object.keys(row.operations).length, CAPABILITY_OPERATIONS.length);
    }
});

test('planned rows do not advertise expansion support', () => {
    for (const row of capabilityRows()) {
        if (
            (row.batch === 'first' || row.batch === 'second' || row.batch === 'experimental') &&
            !['hydra', 'bms', 'pss', 'prss', '0-y', '1-y', 'w-y'].includes(row.id)
        ) {
            assert.notEqual(row.operations.expand.status, 'supported', `${row.id} must not claim expansion`);
        }
    }
    const hydra = capabilityRows().find((row) => row.id === 'hydra');
    assert.ok(hydra);
    assert.equal(hydra.operations.expand.status, 'supported');
    assert.equal(hydra.operations.convert.status, 'supported');
    assert.equal(hydra.operations.step.status, 'supported');
    const goodstein = capabilityRows().find((row) => row.id === 'goodstein');
    assert.ok(goodstein);
    assert.equal(goodstein.operations.expand.status, 'not-supported');
    assert.equal(goodstein.operations.convert.status, 'supported');
    assert.equal(goodstein.operations.step.status, 'supported');
    const bms = capabilityRows().find((row) => row.id === 'bms');
    assert.ok(bms);
    assert.equal(bms.operations.expand.status, 'supported');
    assert.match(bms.operations.expand.note ?? '', /multi-row @2/);
    assert.equal(bms.operations.tex.status, 'supported');
    assert.match(bms.scope, /Height one/);
    assert.match(bms.scope, /lexicographic notation order/);
    const pss = capabilityRows().find((row) => row.id === 'pss');
    assert.ok(pss);
    assert.equal(pss.operations.expand.status, 'partial');
    assert.equal(pss.operations.compare.status, 'partial');
    assert.equal(pss.operations.convert.status, 'partial');
    assert.equal(pss.operations.diagram.status, 'supported');
    assert.equal(pss.operations.step.status, 'not-supported');
    assert.match(pss.scope, /lexicographic/);
    assert.match(pss.scope, /Buchholz/);
    const prss = capabilityRows().find((row) => row.id === 'prss');
    assert.ok(prss);
    assert.equal(prss.operations.diagram.status, 'supported');
    assert.equal(prss.operations.convert.status, 'partial');
    assert.match(prss.operations.convert.note ?? '', /canonical primitive-sequence fragment/);
    assert.equal(prss.operations.step.status, 'not-supported');
    const zeroY = capabilityRows().find((row) => row.id === '0-y');
    assert.ok(zeroY);
    assert.equal(zeroY.operations.diagram.status, 'supported');
    assert.match(zeroY.operations.diagram.note ?? '', /executable numeric word/);
    for (const id of ['1-y', 'w-y']) {
        const row = capabilityRows().find((item) => item.id === id);
        assert.ok(row, `missing ${id}`);
        assert.equal(row.operations.expand.status, 'partial');
        assert.equal(row.operations.diagram.status, 'supported');
        assert.equal(row.operations.convert.status, 'not-supported');
        assert.equal(row.operations.step.status, 'not-supported');
    }
});

test('the capability table states figure availability per system', () => {
    assert.deepEqual(DIAGRAM_AVAILABILITY.nat, { abyss: 'unavailable', mountain: 'unavailable', expansion: 'unavailable', block: 'unavailable' });
    assert.deepEqual(DIAGRAM_AVAILABILITY.goodstein, { abyss: 'unavailable', mountain: 'unavailable', expansion: 'partial', block: 'unavailable' });
    for (const id of ['nat', 'goodstein']) {
        const row = capabilityRows().find((item) => item.id === id);
        assert.deepEqual(row?.figures, DIAGRAM_AVAILABILITY[id]);
    }
    const goodstein = capabilityRows().find((item) => item.id === 'goodstein');
    assert.equal(goodstein?.operations.trace.status, 'supported');
    assert.equal(goodstein?.operations.diagram.status, 'supported');
    assert.match(goodstein?.operations.diagram.note ?? '', /recorded Goodstein steps/);
    assert.deepEqual(DIAGRAM_AVAILABILITY.prss, { abyss: 'supported', mountain: 'supported', expansion: 'supported', block: 'supported' });
    for (const id of ['1-y', 'w-y']) {
        assert.deepEqual(DIAGRAM_AVAILABILITY[id], { abyss: 'supported', mountain: 'supported', expansion: 'partial', block: 'supported' });
    }
});

test('baseline systems keep their delivered operations', () => {
    const cnf = capabilityRows().find((row) => row.id === 'cnf');
    assert.ok(cnf);
    assert.equal(cnf.operations.expand.status, 'supported');
    assert.equal(cnf.operations.diagram.status, 'supported');
    assert.equal(cnf.operations.tex.status, 'supported');

    const nat = capabilityRows().find((row) => row.id === 'nat');
    assert.ok(nat);
    assert.equal(nat.operations.expand.status, 'not-supported');
    assert.equal(nat.operations.convert.status, 'supported');
});
