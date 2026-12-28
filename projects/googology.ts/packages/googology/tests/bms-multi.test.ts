// BM4 multi-row on the SDK surface: the shared corpus decides with the
// notation order, the block record carries the active row and the ascension
// offsets, and a persisted run record replays with those fields intact.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import * as notation from '../src/notation.js';
import * as operations from '../src/operations.js';
import { nativeBinding } from '../src/native.js';

const here = path.dirname(fileURLToPath(import.meta.url));
function findRoot(start: string): string {
    let current = start;
    for (let depth = 0; depth < 8; depth += 1) {
        try {
            readFileSync(path.join(current, 'documentation', 'fixtures', 'bms.json'));
            return current;
        } catch {
            current = path.dirname(current);
        }
    }
    throw new Error('could not locate the repository root that owns documentation/fixtures/bms.json');
}

const root = findRoot(here);
const corpus = JSON.parse(readFileSync(path.join(root, 'documentation', 'fixtures', 'bms.json'), 'utf8')) as {
    cases: {
        name: string;
        term: string;
        index: number;
        result?: string;
        error?: string;
        record?: { active_row?: string; delta?: readonly string[] };
    }[];
};

const addon = nativeBinding();
const needsNative = { skip: addon === undefined };

test('multi-row matrices parse and expand through the SDK', needsNative, () => {
    const matrix = notation.bms.parse('(0,0)(1,1)(2,2)');
    assert.equal(matrix.text, '(0,0)(1,1)(2,2)');
    const result = operations.run(matrix, { op: 'fs', indices: [2n] }, { budget: 100_000 });
    assert.equal(result.status, 'completed');
    const step = result.steps[0]!;
    assert.equal(step.to, '(0,0)(1,1)(2,1)(3,1)');
    assert.equal(step.rule, 'bms/fundamental-sequence@2');
    assert.ok(step.bms !== undefined, 'the driven step carries a block record');
    assert.equal(step.bms!.activeRow, 1);
    assert.deepEqual(step.bms!.delta, ['1', '0']);
});

test('multi-row comparison reports the notation order only', needsNative, () => {
    const left = notation.bms.parse('(0,0)(1,1)(2,2)');
    const right = notation.bms.parse('(0,0)(1,1)(2,1)');
    const compared = operations.compare(left, right);
    assert.equal(compared.status, 'decided');
    assert.equal(compared.kind, 'notation-order');
    if (compared.status === 'decided') {
        assert.equal(compared.order, 'greater');
    }
    assert.throws(
        () => operations.compare(left, right, { kind: 'ordinal-order' }),
        (error: unknown) => error instanceof notation.GoogologyError && error.code === 'compare/kind-not-supported',
    );
});

test('multi-row rank and bridges stay unproven', needsNative, () => {
    const matrix = notation.bms.parse('(0,0)(1,1)(2,2)');
    const rank = operations.rank(matrix);
    assert.equal(rank.status, 'undetermined');
    assert.throws(
        () => matrix.convert('cnf'),
        (error: unknown) => error instanceof notation.GoogologyError && error.code === 'bridge/out-of-domain',
    );
});

test('a persisted multi-row run record replays with its split fields', needsNative, () => {
    const matrix = notation.bms.parse('(0,0)(1,1)(2,2)');
    const result = operations.run(matrix, { op: 'fs', indices: [2n] }, { budget: 100_000 });
    const step = result.steps[0]!;
    const record = operations.toRunRecord(result);
    assert.equal(record.steps[0]!.bms?.activeRow, 1);
    assert.equal(record.steps[0]!.bms?.root, 1);
    assert.equal(record.steps[0]!.bms?.rule, 'bms/fundamental-sequence@2');
    assert.deepEqual(record.steps[0]!.bms?.delta, ['1', '0']);
    assert.deepEqual(record.steps[0]!.bms?.ascended, step.bms?.ascended);
    assert.ok((record.steps[0]!.bms?.ascended.length ?? 0) > 0, 'ascension cells are recorded');
    const replay = operations.replayRunRecord(record);
    assert.ok(replay.matches, replay.mismatches.join('; '));
    assert.deepEqual(replay.normalized, []);
});

test('every shared BM4 case decides identically through the SDK reader', needsNative, () => {
    for (const testCase of corpus.cases) {
        if (testCase.error !== undefined) {
            assert.throws(
                () => notation.bms.parse(testCase.term),
                (error: unknown) => error instanceof notation.GoogologyError && error.code === testCase.error,
                testCase.name,
            );
            continue;
        }
        const matrix = notation.bms.parse(testCase.term);
        const result = operations.run(matrix, { op: 'fs', indices: [BigInt(testCase.index)] }, { budget: 100_000 });
        const last = result.steps[result.steps.length - 1]!;
        assert.equal(last.to, testCase.result, `${testCase.name}: result`);
        if (testCase.record?.active_row === undefined) {
            continue;
        }
        assert.equal(last.bms?.activeRow, Number(testCase.record.active_row), `${testCase.name}: active row`);
        assert.deepEqual(last.bms?.delta, testCase.record.delta, `${testCase.name}: delta`);
    }
});
