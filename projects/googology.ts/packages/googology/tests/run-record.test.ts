// Persisted run records must carry every block-bearing decision and replay
// must reject any tampered field instead of defaulting it.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import * as notation from '../src/notation.js';
import * as operations from '../src/operations.js';
import { nativeBinding } from '../src/native.js';

const addon = nativeBinding();
const needsNative = { skip: addon === undefined };

function repositoryRoot(): string {
    let current = path.dirname(fileURLToPath(import.meta.url));
    for (let depth = 0; depth < 8; depth += 1) {
        if (existsSync(path.join(current, 'documentation', 'features.json'))) return current;
        current = path.dirname(current);
    }
    throw new Error('could not locate the repository root');
}
const repoRoot = repositoryRoot();
const cli = path.join(repoRoot, 'projects', 'googology.ts', 'packages', 'googology', 'dist', 'cli.js');

type RecordShape = operations.RunRecord;

function freshRecord(system: 'bms' | '0-y' | 'pss' | 'prss', text: string, index: bigint): RecordShape {
    const term =
        system === 'bms'
            ? notation.bms.parse(text)
            : system === '0-y'
              ? notation.zeroY.parse(text)
              : system === 'pss'
                ? notation.pss.parse(text)
                : notation.prss.parse(text);
    const result = operations.run(term, { op: 'fs', indices: [index] }, { budget: 100_000 });
    assert.equal(result.status, 'completed', `${system} ${text}: run status`);
    const record = operations.toRunRecord(result);
    const replay = operations.replayRunRecord(JSON.parse(JSON.stringify(record)) as RecordShape);
    assert.ok(replay.matches, `${system} ${text}: fresh replay ${replay.mismatches.join('; ')}`);
    assert.deepEqual(replay.normalized, [], `${system} ${text}: fresh record needs no normalization`);
    assert.deepEqual(
        operations.toRunRecord(replay.result),
        record,
        `${system} ${text}: record round-trips through JSON without drift`,
    );
    return record;
}

function clone(record: RecordShape): RecordShape {
    return JSON.parse(JSON.stringify(record)) as RecordShape;
}

function mismatchOf(record: RecordShape, fragment: string): string {
    const replay = operations.replayRunRecord(record);
    assert.equal(replay.matches, false, `tampered record must not match (expected ${fragment})`);
    assert.ok(
        replay.mismatches.some((line) => line.includes(fragment)),
        `expected a mismatch mentioning \`${fragment}\`, got: ${replay.mismatches.join('; ')}`,
    );
    return replay.mismatches.join('; ');
}

test('block-bearing steps keep their full record through JSON', needsNative, () => {
    const bms = freshRecord('bms', '(0,0)(1,1)(2,2)', 2n);
    const bmsBlock = bms.steps[0]!.bms!;
    assert.equal(bmsBlock.rule, 'bms/fundamental-sequence@2');
    assert.equal(bmsBlock.root, 1);
    assert.equal(bmsBlock.activeRow, 1);
    assert.deepEqual(bmsBlock.delta, ['1', '0']);
    assert.deepEqual(bmsBlock.ascended, [
        { column: 1, row: 0 },
        { column: 1, row: 1 },
    ]);
    assert.equal(bmsBlock.copies, '3');
    assert.deepEqual(bmsBlock.added, ['(1,1)', '(2,1)', '(3,1)']);

    const zero = freshRecord('0-y', '1,2,5,3', 1n);
    const zeroY = zero.steps[0]!.y!;
    assert.equal(zeroY.rule, '0-y/fundamental-sequence@1');
    assert.equal(zeroY.removed, '(3)');
    assert.ok(Array.isArray(zeroY.candidates) && zeroY.candidates.length > 0, '0-Y candidates are kept');
    assert.ok(zero.steps[0]!.block !== undefined, '0-Y block record is kept beside the y record');
    assert.deepEqual(zero.steps[0]!.block!.candidates, zeroY.candidates);
    assert.deepEqual(zeroY.candidates, [
        { column: 4, value: '5', accepted: false, relation: 'greater' },
        { column: 3, value: '2', accepted: true, relation: 'less' },
    ]);
    assert.ok(
        zero.steps[0]!.block!.head !== undefined && zero.steps[0]!.block!.head.length > 0,
        '0-Y block keeps its head column',
    );

    const pss = freshRecord('pss', '(0,0)(1,1)', 1n);
    assert.ok(pss.steps[0]!.block !== undefined, 'PSS block record survives toRunRecord');
    assert.equal(pss.steps[0]!.block!.rule, 'pss/fundamental-sequence@1');
    assert.deepEqual(pss.steps[0]!.block!.delta, ['1', '0']);

    const prss = freshRecord('prss', '1,2,3,3', 0n);
    assert.ok(prss.steps[0]!.block !== undefined, 'PrSS block record survives toRunRecord');
    assert.equal(prss.steps[0]!.block!.root, 1);
    assert.equal(prss.steps[0]!.block!.removed, '3');
    assert.equal(prss.steps[0]!.block!.copies, '1');
});

test('tampering each BMS block field is reported', needsNative, () => {
    const base = freshRecord('bms', '(0,0)(1,1)(2,2)', 2n);

    const root = clone(base);
    (root.steps[0]!.bms as unknown as { root: number }).root = 0;
    mismatchOf(root, 'steps[0].bms.root');

    const active = clone(base);
    (active.steps[0]!.bms as unknown as { activeRow: number }).activeRow = 0;
    mismatchOf(active, 'steps[0].bms.activeRow');

    const added = clone(base);
    (added.steps[0]!.bms as unknown as { added: string[] }).added[0] = '(9,9)';
    mismatchOf(added, 'steps[0].bms.added');

    const copies = clone(base);
    (copies.steps[0]!.bms as unknown as { copies: string }).copies = '9';
    mismatchOf(copies, 'steps[0].bms.copies');

    const delta = clone(base);
    (delta.steps[0]!.bms as unknown as { delta: string[] }).delta[0] = '7';
    mismatchOf(delta, 'steps[0].bms.delta');

    const ascended = clone(base);
    (ascended.steps[0]!.bms as unknown as { ascended: { column: number; row: number }[] }).ascended[0]!.row = 1;
    mismatchOf(ascended, 'steps[0].bms.ascended');

    const rule = clone(base);
    (rule.steps[0]!.bms as unknown as { rule: string }).rule = 'bms/fundamental-sequence@1';
    mismatchOf(rule, 'steps[0].bms.rule');

    const good = clone(base);
    (good.steps[0]!.bms as unknown as { good: string[] }).good[0] = '(7,7)';
    mismatchOf(good, 'steps[0].bms.good');

    const result = clone(base);
    (result.steps[0]!.bms as unknown as { result: string }).result = '(0,0)(1,1)(2,1)(9,9)';
    mismatchOf(result, 'steps[0].bms.result');

    const unknown = clone(base);
    delete (unknown.steps[0]!.bms as unknown as { ascended?: unknown }).ascended;
    mismatchOf(unknown, 'steps[0].bms.ascended: missing in record');
});

test('tampering each 0-Y field is reported', needsNative, () => {
    const base = freshRecord('0-y', '1,2,5,3', 1n);

    const width = clone(base);
    (width.steps[0]!.y as unknown as { width: number }).width = 9;
    mismatchOf(width, 'steps[0].y.width');

    const root = clone(base);
    (root.steps[0]!.y as unknown as { root: number }).root = 0;
    mismatchOf(root, 'steps[0].y.root');

    const active = clone(base);
    (active.steps[0]!.y as unknown as { activeRow: number }).activeRow = 1;
    mismatchOf(active, 'steps[0].y.activeRow');

    const removed = clone(base);
    (removed.steps[0]!.y as unknown as { removed: string }).removed = '(2)';
    mismatchOf(removed, 'steps[0].y.removed');

    const candidates = clone(base);
    (candidates.steps[0]!.y as unknown as { candidates: { value: string }[] }).candidates[0]!.value = '4';
    mismatchOf(candidates, 'steps[0].y.candidates');

    const verdict = clone(base);
    (verdict.steps[0]!.y as unknown as { candidates: { accepted: boolean }[] }).candidates[0]!.accepted = true;
    mismatchOf(verdict, 'steps[0].y.candidates');

    const relation = clone(base);
    (relation.steps[0]!.y as unknown as { candidates: { relation?: string }[] }).candidates[0]!.relation = 'equal';
    mismatchOf(relation, 'steps[0].y.candidates');

    const missingCandidates = clone(base);
    delete (missingCandidates.steps[0]!.y as unknown as { candidates?: unknown }).candidates;
    mismatchOf(missingCandidates, 'steps[0].y.candidates: missing in record');

    const blockRemoved = clone(base);
    delete (blockRemoved.steps[0] as unknown as { block?: unknown }).block;
    mismatchOf(blockRemoved, 'steps[0].block: missing in record');
});

test('tampering each PSS / PrSS block field is reported', needsNative, () => {
    const pss = freshRecord('pss', '(0,0)(1,1)', 1n);
    const delta = clone(pss);
    (delta.steps[0]!.block as unknown as { delta: string[] }).delta[0] = '0';
    mismatchOf(delta, 'steps[0].block.delta');

    const root = clone(pss);
    (root.steps[0]!.block as unknown as { root: number }).root = 1;
    mismatchOf(root, 'steps[0].block.root');

    const added = clone(pss);
    (added.steps[0]!.block as unknown as { added: string[] }).added[0] = '(9,9)';
    mismatchOf(added, 'steps[0].block.added');

    const dropped = clone(pss);
    delete (dropped.steps[0] as unknown as { block?: unknown }).block;
    mismatchOf(dropped, 'steps[0].block: missing in record');

    const prss = freshRecord('prss', '1,2,3,3', 0n);
    const prssWidth = clone(prss);
    (prssWidth.steps[0]!.block as unknown as { width: number }).width = 9;
    mismatchOf(prssWidth, 'steps[0].block.width');

    const prssRemoved = clone(prss);
    (prssRemoved.steps[0]!.block as unknown as { removed: string }).removed = '2';
    mismatchOf(prssRemoved, 'steps[0].block.removed');
});

test('legacy block field spellings are read and explicitly annotated', needsNative, () => {
    const base = freshRecord('bms', '(0,0)(1,1)(2,2)', 2n);
    const legacy = clone(base) as unknown as RecordShape;
    const block = (legacy.steps[0] as unknown as { bms?: Record<string, unknown> }).bms!;
    block.parent = block.root;
    delete block.root;
    block.active_row = String(block.activeRow);
    delete block.activeRow;
    block.copies = 3;
    const replay = operations.replayRunRecord(legacy);
    assert.ok(replay.matches, replay.mismatches.join('; '));
    assert.ok(replay.normalized.some((line) => line.includes('parent')), replay.normalized.join('; '));
    assert.ok(replay.normalized.some((line) => line.includes('active_row')), replay.normalized.join('; '));
    assert.ok(replay.normalized.some((line) => line.includes('copies')), replay.normalized.join('; '));
});

test('the CLI draws a saved run record without self-contradiction and rejects missing fields', needsNative, () => {
    const dir = mkdtempSync(path.join(tmpdir(), 'gog-record-'));
    try {
        const pss = freshRecord('pss', '(0,0)(1,1)', 1n);
        const pssFile = path.join(dir, 'pss-record.json');
        writeFileSync(pssFile, JSON.stringify(pss), 'utf8');
        const drawn = spawnSync(
            process.execPath,
            [cli, '--json', 'draw', '--kind', 'block', '--system', 'pss', '(0,0)(1,1)', '--record', pssFile],
            { encoding: 'utf8' },
        );
        assert.equal(drawn.status, 0, drawn.stderr);
        const summary = JSON.parse(drawn.stdout) as { block?: { root?: number; copies?: string; delta?: string[] } };
        assert.equal(summary.block?.root, 0);
        assert.equal(summary.block?.copies, '2');
        assert.deepEqual(summary.block?.delta, ['1', '0']);

        const bms = freshRecord('bms', '(0,0)(1,1)(2,2)', 2n);
        const bmsFile = path.join(dir, 'bms-record.json');
        writeFileSync(bmsFile, JSON.stringify(bms), 'utf8');
        const bmsDrawn = spawnSync(
            process.execPath,
            [cli, '--json', 'draw', '--kind', 'block', '--system', 'bms', '(0,0)(1,1)(2,2)', '--record', bmsFile],
            { encoding: 'utf8' },
        );
        assert.equal(bmsDrawn.status, 0, bmsDrawn.stderr);
        const bmsSummary = JSON.parse(bmsDrawn.stdout) as {
            block?: { root?: number; copies?: string; activeRow?: number };
        };
        assert.equal(bmsSummary.block?.root, 1);
        assert.equal(bmsSummary.block?.copies, '3');
        assert.equal(bmsSummary.block?.activeRow, 1);

        const broken = clone(pss) as unknown as { steps: { block?: Record<string, unknown> }[] };
        delete broken.steps[0]!.block!.good;
        const brokenFile = path.join(dir, 'broken-record.json');
        writeFileSync(brokenFile, JSON.stringify(broken), 'utf8');
        const rejected = spawnSync(
            process.execPath,
            [cli, '--json', 'draw', '--kind', 'block', '--system', 'pss', '(0,0)(1,1)', '--record', brokenFile],
            { encoding: 'utf8' },
        );
        assert.notEqual(rejected.status, 0, 'a record missing good columns must be rejected');
        assert.match(rejected.stderr, /missing `good`|missing.*good/);
    } finally {
        rmSync(dir, { recursive: true, force: true });
    }
});