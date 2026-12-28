// The shared 0-Y corpus must decide identically on every product surface:
// the raw addon, the TypeScript SDK driver and the CLI. Expected values are
// hand-computed in documentation/fixtures/0y.json.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import * as notation from '../src/notation.js';
import * as operations from '../src/operations.js';
import { nativeBinding } from '../src/native.js';

interface FixtureCase {
    readonly name: string;
    readonly term: string;
    readonly index: number;
    readonly budget?: number;
    readonly result?: string;
    readonly status?: string;
    readonly code?: string;
    readonly error?: string;
    readonly record?: {
        readonly root: string;
        readonly active_row: string;
        readonly width: string;
        readonly good: readonly string[];
        readonly bad: readonly string[];
        readonly copies: string;
        readonly head: string;
        readonly added: readonly string[];
        readonly result: string;
    };
}

const here = path.dirname(fileURLToPath(import.meta.url));
function findRoot(start: string): string {
    let current = start;
    for (let depth = 0; depth < 8; depth += 1) {
        try {
            readFileSync(path.join(current, 'documentation', 'fixtures', '0y.json'));
            return current;
        } catch {
            current = path.dirname(current);
        }
    }
    throw new Error('could not locate the repository root that owns documentation/fixtures/0y.json');
}

const root = findRoot(here);
const fixture = JSON.parse(readFileSync(path.join(root, 'documentation', 'fixtures', '0y.json'), 'utf8')) as {
    cases: FixtureCase[];
};

const addon = nativeBinding();
const needsNative = { skip: addon === undefined };

function checkRecord(name: string, expected: FixtureCase['record'], actual: notation.YExpansion | undefined): void {
    assert.ok(expected !== undefined && actual !== undefined, `${name}: record presence`);
    assert.equal(expected.root, String(actual!.root), `${name}: root`);
    assert.equal(expected.active_row, String(actual!.activeRow), `${name}: active row`);
    assert.equal(expected.width, String(actual!.width), `${name}: width`);
    assert.equal(expected.copies, actual!.copies.toString(), `${name}: copies`);
    assert.equal(expected.head, actual!.head, `${name}: head`);
    assert.equal(expected.result, actual!.result, `${name}: result`);
    assert.deepEqual([...expected.good], [...actual!.good], `${name}: good`);
    assert.deepEqual([...expected.bad], [...actual!.bad], `${name}: bad`);
    assert.deepEqual([...expected.added], [...actual!.added], `${name}: added`);
}

test('the addon decides every shared 0-Y case', needsNative, () => {
    for (const testCase of fixture.cases) {
        const request = { system: '0-y', term: testCase.term, index: BigInt(testCase.index), budget: BigInt(testCase.budget ?? 1_000_000) };
        if (testCase.error !== undefined) {
            assert.throws(
                () => addon!.fs(request),
                (error: { code: string }) => error.code === testCase.error,
                testCase.name,
            );
            continue;
        }
        const report = addon!.fs(request);
        if (testCase.status !== undefined) {
            assert.equal(testCase.status, report.status, `${testCase.name}: status`);
            assert.equal(testCase.code, report.reason?.code, `${testCase.name}: reason code`);
            continue;
        }
        assert.equal('expanded', report.status, testCase.name);
        assert.equal(testCase.result, report.result, `${testCase.name}: result`);
        if (testCase.record === undefined) {
            assert.equal(undefined, report.y, `${testCase.name}: no record expected`);
            continue;
        }
        const y = report.y!;
        assert.equal(testCase.record.root, y.root, `${testCase.name}: root`);
        assert.equal(testCase.record.active_row, y.active_row, `${testCase.name}: active row`);
        assert.equal(testCase.record.width, y.width, `${testCase.name}: width`);
        assert.equal(testCase.record.copies, y.copies, `${testCase.name}: copies`);
        assert.equal(testCase.record.head, y.head, `${testCase.name}: head`);
        assert.equal(testCase.record.result, y.result, `${testCase.name}: result`);
        assert.deepEqual([...testCase.record.good], [...y.good], `${testCase.name}: good`);
        assert.deepEqual([...testCase.record.bad], [...y.bad], `${testCase.name}: bad`);
        assert.deepEqual([...testCase.record.added], [...y.added], `${testCase.name}: added`);
    }
});

test('the SDK driver reproduces the shared 0-Y corpus', () => {
    for (const testCase of fixture.cases) {
        if (testCase.error !== undefined || testCase.status !== undefined) {
            continue;
        }
        const term = notation.zeroY.parse(testCase.term);
        const result = operations.run(term, { op: 'fs', indices: [BigInt(testCase.index)] }, { budget: testCase.budget ?? 1_000_000 });
        assert.equal('completed', result.status, `${testCase.name}: status`);
        const last = result.steps[result.steps.length - 1]!;
        assert.equal(testCase.result, last.to, `${testCase.name}: result`);
        if (testCase.record === undefined) {
            assert.equal(undefined, last.y, `${testCase.name}: no record expected`);
            continue;
        }
        checkRecord(testCase.name, testCase.record, last.y);
    }
});

test('the SDK rejects out-of-domain words with stable codes', () => {
    const rejections = fixture.cases.filter((testCase) => testCase.error !== undefined && testCase.error !== '0-y/too-large');
    for (const testCase of rejections) {
        assert.throws(
            () => notation.zeroY.parse(testCase.term),
            (error: unknown) => error instanceof notation.GoogologyError && error.code === testCase.error,
            testCase.name,
        );
    }
    // The working-limit failure belongs to the expansion, not the reader.
    const heavy = fixture.cases.find((testCase) => testCase.error === '0-y/too-large')!;
    assert.throws(
        () => operations.run(notation.zeroY.parse(heavy.term), { op: 'fs', indices: [BigInt(heavy.index)] }, { budget: heavy.budget }),
        (error: unknown) => error instanceof notation.GoogologyError && error.code === '0-y/too-large',
        heavy.name,
    );
});

test('the CLI decides representative shared cases', () => {
    const cli = path.join(root, 'projects', 'googology.ts', 'packages', 'googology', 'dist', 'cli.js');
    const expanded = fixture.cases.find((testCase) => testCase.record !== undefined && testCase.name === 'raised-block-index-2')!;
    const run = spawnSync(process.execPath, [cli, '--json', 'fs', `0-y:${expanded.term}`, '--index', String(expanded.index), '--budget', '1000000'], {
        encoding: 'utf8',
    });
    assert.equal(run.status, 0, run.stderr);
    const view = JSON.parse(run.stdout) as { status: string; result?: string };
    assert.equal('expanded', view.status);
    assert.equal(expanded.result, view.result);

    const rejected = fixture.cases.find((testCase) => testCase.error === '0-y/out-of-domain')!;
    const fail = spawnSync(process.execPath, [cli, '--json', 'fs', `0-y:${rejected.term}`, '--index', '0'], { encoding: 'utf8' });
    assert.notEqual(fail.status, 0, 'an out-of-domain word must not exit zero');
});

test('a persisted legacy 0y record replays to the same step and stop position', () => {
    const source = notation.zeroY.parse('1,3,5');
    const live = operations.run(source, { op: 'fs', indices: [2n] }, { budget: 1_000_000 });
    const fresh = operations.toRunRecord(live);
    assert.equal(fresh.source.system, '0-y');
    assert.equal(fresh.ruleset, '0-y@1');
    // The previous release wrote 0y in the system id and in every rule/diagnostic id.
    const legacy = JSON.parse(JSON.stringify(fresh).replaceAll('0-y', '0y')) as operations.RunRecord;
    const replay = operations.replayRunRecord(legacy);
    assert.deepEqual(replay.mismatches, []);
    assert.equal(replay.result.status, live.status);
    assert.equal(replay.result.advanced, live.advanced);
    assert.equal(replay.result.offset, live.offset);
    assert.equal(replay.result.steps[0]?.to, '1,3,4,6,7,9');
    // The restored term and the newly written record use the canonical spelling.
    assert.equal(replay.result.source.system, '0-y');
    assert.equal(replay.result.source.ruleset, '0-y@1');
    assert.equal(operations.toRunRecord(replay.result).ruleset, '0-y@1');
});

test('a legacy record with an unknown rule version is rejected instead of guessed', () => {
    const source = notation.zeroY.parse('1,3');
    const fresh = operations.toRunRecord(operations.run(source, { op: 'fs', indices: [2n] }, { budget: 1000 }));
    const unknown = JSON.parse(
        JSON.stringify(fresh).replaceAll('0-y', '0y').replaceAll('0y@1', '0y@2'),
    ) as operations.RunRecord;
    assert.throws(
        () => operations.replayRunRecord(unknown),
        (error: unknown) => error instanceof notation.GoogologyError && error.code === 'rule/unavailable',
    );
});

test('the CLI keeps reading the legacy 0y operand prefix', () => {
    const cli = path.join(root, 'projects', 'googology.ts', 'packages', 'googology', 'dist', 'cli.js');
    const legacy = spawnSync(process.execPath, [cli, '--json', 'fs', '0y:1,3,5', '--index', '2', '--budget', '1000000'], {
        encoding: 'utf8',
    });
    assert.equal(legacy.status, 0, legacy.stderr);
    const view = JSON.parse(legacy.stdout) as { status: string; result?: string; system?: string };
    assert.equal('expanded', view.status);
    assert.equal('1,3,4,6,7,9', view.result);
});
