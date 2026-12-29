// CLI boundaries for block records and paired draw outputs.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import * as notation from '../src/notation.js';
import * as operations from '../src/operations.js';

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

function run(args: readonly string[], cwd = repoRoot) {
    return spawnSync(process.execPath, [cli, ...args], { cwd, encoding: 'utf8' });
}

function tempDir(t: { after: (fn: () => void) => void }): string {
    const dir = mkdtempSync(path.join(tmpdir(), 'googology-cli-draw-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    return dir;
}

function runRecord(system: 'bms', text: string, indices: readonly bigint[]): operations.RunRecord {
    const term = notation.bms.parse(text);
    const result = operations.run(term, { op: 'fs', indices }, { budget: 100_000 });
    assert.equal(result.status, 'completed', `${text}: run status ${result.status}`);
    return operations.toRunRecord(result);
}

function writeJson(file: string, value: unknown): string {
    writeFileSync(file, `${JSON.stringify(value, null, 2)}\n`, 'utf8');
    return file;
}

type MutableRunRecord = {
    plan: { op: string; indices: string[] };
    steps: Array<Record<string, unknown>>;
};

type MutableBmsBlockRecord = {
    steps: Array<{
        bms: {
            root: number;
            activeRow: number;
            copies: string;
            added: string[];
        };
    }>;
};

test('R1 direct BMS block figures match saved sampling records for one, two and three rows', (t) => {
    const dir = tempDir(t);
    const cases: Array<{ text: string; index: string; normalized: string; ruleVersion: string; delta: boolean }> = [
        { text: '(0)(1)(2)', index: '1', normalized: '(0)(1)(1)', ruleVersion: '1', delta: false },
        { text: '(0,0)(1,1)(2,2)', index: '2', normalized: '(0,0)(1,1)(2,1)(3,1)', ruleVersion: '2', delta: true },
        {
            text: '(0,0,0)(1,1,1)(2,1,0)(1,1,1)',
            index: '2',
            normalized: '(0,0,0)(1,1,1)(2,1,0)(1,1,0)(2,2,1)(3,2,0)(2,2,0)(3,3,1)(4,3,0)',
            ruleVersion: '2',
            delta: true,
        },
    ];
    for (const [position, entry] of cases.entries()) {
        const term = `bms:${entry.text}`;
        const directJson = run(['draw', term, '--kind', 'block', '--index', entry.index, '--json']);
        assert.equal(directJson.status, 0, directJson.stderr);
        const directSummary = JSON.parse(directJson.stdout) as {
            kind: string;
            ruleset: string;
            normalized: string;
            rules: { id: string }[];
        };
        assert.equal(directSummary.kind, 'block');
        assert.equal(directSummary.ruleset, 'bms@1');
        assert.equal(directSummary.normalized, entry.normalized);
        assert.ok(directSummary.rules.some((rule) => rule.id === `bms/fundamental-sequence@${entry.ruleVersion}`));

        const directSvg = path.join(dir, `direct-${position}.svg`);
        const directWritten = run(['draw', term, '--kind', 'block', '--index', entry.index, '--out', directSvg]);
        assert.equal(directWritten.status, 0, directWritten.stderr);
        const directMarkup = readFileSync(directSvg, 'utf8');
        assert.match(directMarkup, new RegExp(`id="block-output-0-r0"[^>]*>${entry.text.startsWith('(') ? '0' : ''}`));
        if (entry.delta) {
            assert.ok(directMarkup.includes('block-delta-'), `${entry.text}: expected a real delta label`);
            assert.match(directMarkup, />\+[1-9]\d*<\/text>/);
        } else {
            assert.ok(!directMarkup.includes('block-delta-'), `${entry.text}: no delta should be invented`);
        }

        const sampling = path.join(dir, `sampling-${position}.json`);
        const expansionSvg = path.join(dir, `expansion-${position}.svg`);
        const saved = run([
            'draw',
            term,
            '--kind',
            'expansion',
            '--mode',
            'fundamental-sequence',
            '--indices',
            entry.index,
            '--sampling-out',
            sampling,
            '--out',
            expansionSvg,
        ]);
        assert.equal(saved.status, 0, saved.stderr);

        const replaySvg = path.join(dir, `replay-${position}.svg`);
        const replayJson = run(['draw', term, '--kind', 'block', '--record', sampling, '--out', replaySvg, '--json']);
        assert.equal(replayJson.status, 0, replayJson.stderr);
        const replaySummary = JSON.parse(replayJson.stdout) as Record<string, unknown>;
        assert.deepEqual(replaySummary, JSON.parse(directJson.stdout));
        assert.equal(readFileSync(replaySvg, 'utf8'), directMarkup);
    }
});

test('R2 block drawing binds the record to system, term, selected step and output', (t) => {
    const dir = tempDir(t);
    const term = 'bms:(0,0)(1,1)(2,2)';
    const original = runRecord('bms', '(0,0)(1,1)(2,2)', [2n]);
    const recordPath = writeJson(path.join(dir, 'run.json'), original);
    const direct = run(['draw', term, '--kind', 'block', '--index', '2']);
    assert.equal(direct.status, 0, direct.stderr);
    const replayed = run(['draw', term, '--kind', 'block', '--record', recordPath]);
    assert.equal(replayed.status, 0, replayed.stderr);
    assert.equal(replayed.stdout, direct.stdout);

    const asset = path.join(repoRoot, 'projects', 'googology.ts', 'sites', 'homepage', 'public', 'assets', 'prss-block-record.json');
    const wrongSystem = run(['draw', 'bms:(0)(1)(2)', '--kind', 'block', '--record', asset]);
    assert.equal(wrongSystem.status, 2);
    assert.match(wrongSystem.stderr, /another system/);
    const wrongSource = run(['draw', 'prss:1,2,3', '--kind', 'block', '--record', asset]);
    assert.equal(wrongSource.status, 2);
    assert.match(wrongSource.stderr, /another source term/);

    const tampered = JSON.parse(JSON.stringify(original)) as MutableBmsBlockRecord;
    tampered.steps[0]!.bms!.added[1] = '(9,9)';
    const tamperedPath = writeJson(path.join(dir, 'tampered.json'), tampered);
    const out = path.join(dir, 'must-not-exist.svg');
    const rejected = run(['draw', term, '--kind', 'block', '--record', tamperedPath, '--out', out]);
    assert.equal(rejected.status, 2);
    assert.match(rejected.stderr, /steps\[0\]/);
    assert.match(rejected.stderr, /contradicts its good and added columns/);
    assert.equal(existsSync(out), false);

    const badRoot = JSON.parse(JSON.stringify(original)) as MutableBmsBlockRecord;
    badRoot.steps[0]!.bms!.root = 99;
    const badRootPath = writeJson(path.join(dir, 'bad-root.json'), badRoot);
    const rootResult = run(['draw', term, '--kind', 'block', '--record', badRootPath]);
    assert.equal(rootResult.status, 2);
    assert.match(rootResult.stderr, /steps\[0\] root/);

    const badActive = JSON.parse(JSON.stringify(original)) as MutableBmsBlockRecord;
    badActive.steps[0]!.bms!.activeRow = 9;
    const badActivePath = writeJson(path.join(dir, 'bad-active.json'), badActive);
    const activeResult = run(['draw', term, '--kind', 'block', '--record', badActivePath]);
    assert.equal(activeResult.status, 2);
    assert.match(activeResult.stderr, /steps\[0\] activeRow/);

    const badCopies = JSON.parse(JSON.stringify(original)) as MutableBmsBlockRecord;
    badCopies.steps[0]!.bms!.copies = '2';
    const badCopiesPath = writeJson(path.join(dir, 'bad-copies.json'), badCopies);
    const copiesResult = run(['draw', term, '--kind', 'block', '--record', badCopiesPath]);
    assert.equal(copiesResult.status, 2);
    assert.match(copiesResult.stderr, /copies disagree/);

    const first = JSON.parse(JSON.stringify(runRecord('bms', '(0,0)(1,1)(2,2)', [1n]))) as MutableRunRecord;
    const second = JSON.parse(JSON.stringify(original)) as MutableRunRecord;
    const multiplePath = writeJson(path.join(dir, 'multiple.json'), {
        ...second,
        plan: { ...second.plan, indices: ['1', '2'] },
        steps: [
            { ...first.steps[0]!, offset: 0, input: '1' },
            { ...second.steps[0]!, offset: 1, input: '2' },
        ],
    });
    const ambiguous = run(['draw', term, '--kind', 'block', '--record', multiplePath]);
    assert.equal(ambiguous.status, 2);
    assert.match(ambiguous.stderr, /choose one explicitly with --index/);
    const selected = run(['draw', term, '--kind', 'block', '--record', multiplePath, '--index', '2']);
    assert.equal(selected.status, 0, selected.stderr);
    assert.equal(selected.stdout, direct.stdout);

    const legacy = structuredClone(original) as unknown as { steps: Array<{ bms: Record<string, unknown> }> };
    legacy.steps[0]!.bms.active_row = 1;
    const legacyPath = writeJson(path.join(dir, 'legacy.json'), legacy);
    const legacyResult = run(['draw', term, '--kind', 'block', '--record', legacyPath]);
    assert.equal(legacyResult.status, 2);
    assert.match(legacyResult.stderr, /legacy field alias/);
});

test('Generated cells align with the output after saving and reloading either record format', (t) => {
    const dir = tempDir(t);
    for (const [source, index, expected, start] of [
        [notation.zeroY.parse('1,2,5,3'), 1n, ['2', '5'], 3],
        [notation.zeroY.parse('1,3,5'), 2n, ['4', '6', '7', '9'], 2],
        [notation.zeroY.parse('1,3'), 1n, ['2'], 1],
        [notation.prss.parse('1'), 1n, [], 0],
        [notation.bms.parse('(0,0)(1,1)'), 1n, ['0', '1'], 0],
        [notation.zeroY.parse('1,3,5'), 0n, [], 2],
        [notation.zeroY.parse('1,2,1'), 2n, [], 2],
        [notation.oneY.parse('1,3,5'), 1n, ['4', '7'], 2],
        [notation.omegaY.parse('1,4,16'), 1n, ['15', '57'], 2],
    ] as const) {
        const args = ['draw', source.system + ':' + source.text, '--kind', 'block', '--index', String(index)];
        const direct = run(args);
        assert.equal(direct.status, 0, direct.stderr);
        const cells = new Map([...direct.stdout.matchAll(/<text id="([^"]+)"[^>]* x="([^"]+)"[^>]*>([^<]+)</g)]
            .map(([, id, x, value]) => [id, { x, value }] as const));
        assert.equal(cells.has('block-row-1'), expected.length > 0);
        expected.forEach((value, i) => {
            const suffix = source.system === 'bms' ? '-r0' : '';
            const cell = cells.get('block-copy-' + i + suffix);
            assert.equal(cell?.value, value);
            assert.deepEqual(cell, cells.get('block-output-' + (start + i) + suffix));
        });
        const saved = operations.toRunRecord(operations.run(source, { op: 'fs', indices: [index] }));
        const samples = operations.toSamplingRecord(source.fundamentalSequence().sample({ indices: [index] }));
        for (const record of [saved, samples]) {
            const replay = run([...args, '--record', writeJson(path.join(dir, 'record.json'), record)]);
            assert.equal(replay.status, 0, replay.stderr);
            assert.equal(replay.stdout, direct.stdout);
        }
    }
});

test('a changed Y tape conflicts with the second copy in a stored record', (t) => {
    const dir = tempDir(t);
    const source = notation.zeroY.parse('1,3,5');
    const saved = operations.toRunRecord(operations.run(source, { op: 'fs', indices: [2n] }));
    const step = saved.steps[0]!;
    const wrong = { ...saved, steps: [{ ...step, y: { ...step.y, head: '(8)' } }] };
    const replay = run(['draw', '0-y:1,3,5', '--kind', 'block', '--record', writeJson(path.join(dir, 'wrong.json'), wrong)]);
    assert.equal(replay.status, 2);
    assert.match(replay.stderr, /conflicting y and block/);
    const sampling = operations.toSamplingRecord(source.fundamentalSequence().sample({ indices: [2n] }));
    const entry = sampling.entries[0]!;
    assert.throws(() => operations.parseSamplingRecord({ ...sampling, entries: [{ ...entry, block: { ...entry.block, head: '(8)' } }] }), /tape inconsistent/);
});

test('R3 a sampling record fixes one rule setting across its entries', (t) => {
    const dir = tempDir(t);
    const sampling = path.join(dir, 'wy-mixed.json');
    const created = run(['draw', 'w-y:1,2,4,5,4', '--kind', 'expansion', '--mode', 'fundamental-sequence', '--indices', '1', '--sampling-out', sampling, '--out', path.join(dir, 'wy.svg')]);
    assert.equal(created.status, 0, created.stderr);
    const parsed = JSON.parse(readFileSync(sampling, 'utf8')) as { entries: Array<{ rule: string }> };
    const mixed = structuredClone(parsed);
    mixed.entries.push({ ...mixed.entries[0]!, rule: mixed.entries[0]!.rule.endsWith('@2') ? 'w-y/fundamental-sequence@1' : 'w-y/fundamental-sequence@2' });
    const mixedPath = writeJson(path.join(dir, 'wy-mixed-bad.json'), mixed);
    const rejected = run(['draw', 'w-y:1,2,4,5,4', '--kind', 'block', '--record', mixedPath]);
    assert.equal(rejected.status, 2);
    assert.match(rejected.stderr, /one sampling record fixes one rule setting/);
});

test('R4 paired sampling and trace outputs are transactional', (t) => {
    const dir = tempDir(t);
    const same = path.join(dir, 'same.out');
    const collision = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'fundamental-sequence', '--take', '2', '--sampling-out', same, '--out', same]);
    assert.equal(collision.status, 2);
    assert.match(collision.stderr, /same path/);
    assert.equal(existsSync(same), false);
    const traceCollision = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'continuous', '--take', '2', '--trace-out', same, '--out', same]);
    assert.equal(traceCollision.status, 2);
    assert.match(traceCollision.stderr, /same path/);
    assert.equal(existsSync(same), false);

    const normalSampling = path.join(dir, 'normal-sampling.json');
    const normalSamplingSvg = path.join(dir, 'normal-sampling.svg');
    const savedSampling = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'fundamental-sequence', '--take', '2', '--sampling-out', normalSampling, '--out', normalSamplingSvg]);
    assert.equal(savedSampling.status, 0, savedSampling.stderr);
    assert.equal((JSON.parse(readFileSync(normalSampling, 'utf8')) as { schema: number }).schema, 1);
    assert.match(readFileSync(normalSamplingSvg, 'utf8'), /<svg/);

    const normalTrace = path.join(dir, 'normal-trace.json');
    const normalTraceSvg = path.join(dir, 'normal-trace.svg');
    const savedTrace = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'continuous', '--take', '2', '--trace-out', normalTrace, '--out', normalTraceSvg]);
    assert.equal(savedTrace.status, 0, savedTrace.stderr);
    assert.equal((JSON.parse(readFileSync(normalTrace, 'utf8')) as { schema: number }).schema, 1);
    assert.match(readFileSync(normalTraceSvg, 'utf8'), /<svg/);

    const missingDir = path.join(dir, 'missing-parent');
    const orphanSampling = path.join(dir, 'orphan-sampling.json');
    const missingSampling = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'fundamental-sequence', '--take', '2', '--sampling-out', orphanSampling, '--out', path.join(missingDir, 'out.svg')]);
    assert.equal(missingSampling.status, 2);
    assert.match(missingSampling.stderr, /could not stage output/);
    assert.equal(existsSync(orphanSampling), false);

    const orphanTrace = path.join(dir, 'orphan-trace.json');
    const missingTrace = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'continuous', '--take', '2', '--trace-out', orphanTrace, '--out', path.join(missingDir, 'out.svg')]);
    assert.equal(missingTrace.status, 2);
    assert.match(missingTrace.stderr, /could not stage output/);
    assert.equal(existsSync(orphanTrace), false);

    const durable = path.join(dir, 'durable-trace.json');
    writeFileSync(durable, 'OLD RECORD\n', 'utf8');
    const blockingDirectory = path.join(dir, 'directory-as-svg');
    mkdirSync(blockingDirectory);
    const rollback = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'continuous', '--take', '2', '--trace-out', durable, '--out', blockingDirectory]);
    assert.equal(rollback.status, 2);
    assert.match(rollback.stderr, /could not commit draw outputs/);
    assert.equal(readFileSync(durable, 'utf8'), 'OLD RECORD\n');
    assert.equal(readdirSync(dir).some((name) => name.includes('.tmp-')), false);
});
