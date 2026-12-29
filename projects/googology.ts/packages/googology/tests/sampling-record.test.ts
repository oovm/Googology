import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import { expansion } from '../src/diagram.js';
import { parseSamplingRecord, toSamplingRecord } from '../src/operations.js';
import { bms, cnf, omegaY, zeroY } from '../src/systems.js';

function repositoryRoot(): string {
    let current = path.dirname(fileURLToPath(import.meta.url));
    for (let depth = 0; depth < 8; depth += 1) {
        if (existsSync(path.join(current, 'documentation', 'features.json'))) return current;
        current = path.dirname(current);
    }
    throw new Error('could not locate the repository root');
}

function cliPath(): string {
    return path.join(repositoryRoot(), 'projects', 'googology.ts', 'packages', 'googology', 'dist', 'cli.js');
}

function run(args: readonly string[]) {
    return spawnSync(process.execPath, [cliPath(), ...args], { encoding: 'utf8' });
}

function tempDir(t: { after: (fn: () => void) => void }): string {
    const dir = mkdtempSync(path.join(tmpdir(), 'googology-sampling-record-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    return dir;
}

function assertInvalid(value: unknown, name: string): void {
    assert.throws(
        () => parseSamplingRecord(value),
        (error: { code?: string }) => error.code === 'diagram/invalid-option',
        `parse: ${name}`,
    );
    assert.throws(
        () => expansion(value as never),
        (error: { code?: string }) => error.code === 'diagram/invalid-option',
        `expansion: ${name}`,
    );
}

test('sampling records round-trip wide, non-contiguous and duplicate indices without recomputing', () => {
    const wide = 9_007_199_254_740_993n;
    const sampling = cnf.parse('ω^2').fundamentalSequence().sample({ indices: [wide, 2n, 2n] });
    const record = toSamplingRecord(sampling);
    assert.equal(record.schema, 1);
    assert.equal(record.system, 'cnf');
    assert.equal(record.ruleset, 'cnf@1');
    assert.equal(record.source, 'ω^2');
    assert.equal(record.truncated, false);
    assert.deepEqual(
        record.entries.map((entry) => entry.index),
        [wide.toString(), '2', '2'],
    );
    assert.deepEqual(
        record.entries.map((entry) => entry.term),
        sampling.entries.map((entry) => entry.term.text),
    );
    assert.ok(record.entries.every((entry) => entry.rule === 'cnf/fundamental-sequence@1'));

    const parsed = parseSamplingRecord(JSON.parse(JSON.stringify(record)));
    assert.deepEqual(parsed, record);

    const direct = expansion(sampling);
    const replayed = expansion(record);
    assert.deepEqual(replayed.summary, direct.summary);
    assert.equal(replayed.svg, direct.svg);
    assert.match(replayed.svg, new RegExp(`\\[${wide}\\]`));
    assert.equal(replayed.summary.drawn.from, wide);
    assert.equal(replayed.summary.steps?.length, 3);
});

test('sampling records preserve BMS, 0-y and omega-Y rule versions and structured snapshots', () => {
    const bmsSampling = bms.parse('(0,0)(1,1)(2,2)').fundamentalSequence().sample({ indices: [2n] });
    const bmsRecord = toSamplingRecord(bmsSampling);
    const bmsEntry = bmsRecord.entries[0]!;
    assert.equal(bmsRecord.ruleset, 'bms@1');
    assert.equal(bmsEntry.rule, 'bms/fundamental-sequence@2');
    assert.ok(bmsEntry.bms, 'the BMS split snapshot is retained');
    assert.match(bmsEntry.bms.copies, /^(0|[1-9]\d*)$/);
    assert.equal(bmsEntry.bms.result, bmsEntry.term);
    assert.deepEqual(parseSamplingRecord(JSON.parse(JSON.stringify(bmsRecord))), bmsRecord);
    assert.deepEqual(expansion(bmsRecord).summary, expansion(bmsSampling).summary);
    assert.equal(expansion(bmsRecord).svg, expansion(bmsSampling).svg);

    const zeroSampling = zeroY.parse('1,3,5').fundamentalSequence().sample({ take: 2 });
    const zeroRecord = toSamplingRecord(zeroSampling);
    const zeroEntry = zeroRecord.entries[1]!;
    assert.equal(zeroEntry.rule, '0-y/fundamental-sequence@1');
    assert.ok(zeroEntry.y, 'the 0-y line snapshot is retained');
    assert.ok(zeroEntry.block, 'the 0-y block snapshot is retained');
    assert.equal(typeof zeroEntry.block.copies, 'string');
    assert.equal(typeof zeroEntry.y.copies, 'string');
    assert.equal(zeroEntry.block.result, zeroEntry.term);
    assert.deepEqual(parseSamplingRecord(JSON.parse(JSON.stringify(zeroRecord))), zeroRecord);
    assert.deepEqual(expansion(zeroRecord).summary, expansion(zeroSampling).summary);
    assert.equal(expansion(zeroRecord).svg, expansion(zeroSampling).svg);

    const omegaSampling = omegaY
        .parse('1,2,4,5,4')
        .fundamentalSequence({ legBasedAscension: true })
        .sample({ indices: [1n] });
    const omegaRecord = toSamplingRecord(omegaSampling);
    const omegaEntry = omegaRecord.entries[0]!;
    assert.equal(omegaRecord.ruleset, 'w-y@1');
    assert.equal(omegaEntry.rule, 'w-y/fundamental-sequence@2');
    assert.ok(omegaEntry.block);
    assert.equal(omegaEntry.block.rule, 'w-y/fundamental-sequence@2');
    assert.equal(typeof omegaEntry.block.copies, 'string');
    assert.deepEqual(parseSamplingRecord(JSON.parse(JSON.stringify(omegaRecord))), omegaRecord);
    assert.deepEqual(expansion(omegaRecord).summary, expansion(omegaSampling).summary);
    assert.equal(expansion(omegaRecord).svg, expansion(omegaSampling).svg);
});

test('sampling records retain stop markers and truncation state', () => {
    const stopped = cnf.parse('ω + 1').fundamentalSequence().sample({ take: 4 });
    const stopRecord = toSamplingRecord(stopped);
    assert.deepEqual(stopRecord.entries, []);
    assert.equal(stopRecord.truncated, true);
    assert.deepEqual(stopRecord.stop, {
        code: 'rule/not-applicable',
        message: stopped.stop?.message,
        atIndex: '0',
    });
    assert.deepEqual(parseSamplingRecord(JSON.parse(JSON.stringify(stopRecord))), stopRecord);
    const stopFigure = expansion(stopRecord);
    assert.equal(stopFigure.summary.stop?.code, 'rule/not-applicable');
    assert.match(stopFigure.svg, /sample-0-stop/);
    assert.deepEqual(stopFigure.summary, expansion(stopped).summary);
    assert.equal(stopFigure.svg, expansion(stopped).svg);

    const budgeted = cnf.parse('ω^2').fundamentalSequence().sample({ take: 4, budget: 2 });
    const budgetRecord = toSamplingRecord(budgeted);
    assert.equal(budgetRecord.entries.length, 1);
    assert.equal(budgetRecord.truncated, true);
    assert.equal(budgetRecord.stop?.code, 'budget/exhausted');
    assert.equal(budgetRecord.stop?.atIndex, '1');
    assert.deepEqual(parseSamplingRecord(JSON.parse(JSON.stringify(budgetRecord))), budgetRecord);
    const budgetFigure = expansion(budgetRecord);
    assert.equal(budgetFigure.summary.stop?.code, 'budget/exhausted');
    assert.match(budgetFigure.svg, /sample-1-stop/);
    assert.deepEqual(budgetFigure.summary, expansion(budgeted).summary);
});

test('sampling record validation rejects malformed, mismatched and tampered fields', () => {
    const sampling = cnf.parse('ω^2').fundamentalSequence().sample({ indices: [2n, 7n] });
    const base = JSON.parse(JSON.stringify(toSamplingRecord(sampling))) as Record<string, any>;
    const stopped = JSON.parse(
        JSON.stringify(
            toSamplingRecord(cnf.parse('ω + 1').fundamentalSequence().sample({ take: 4 })),
        ),
    ) as Record<string, any>;
    const bmsBase = JSON.parse(
        JSON.stringify(toSamplingRecord(bms.parse('(0,0)(1,1)(2,2)').fundamentalSequence().sample({ indices: [2n] }))),
    ) as Record<string, any>;
    const zeroBase = JSON.parse(
        JSON.stringify(toSamplingRecord(zeroY.parse('1,3,5').fundamentalSequence().sample({ take: 2 }))),
    ) as Record<string, any>;
    const clone = () => JSON.parse(JSON.stringify(base)) as Record<string, any>;
    const cases: Array<[string, unknown]> = [
        ['array root', []],
        ['missing schema', (() => { const c = clone(); delete c.schema; return c; })()],
        ['wrong schema', { ...clone(), schema: 2 }],
        ['unknown system', { ...clone(), system: 'bm33' }],
        ['nat system', { ...clone(), system: 'nat', ruleset: 'nat@1' }],
        ['goodstein system', { ...clone(), system: 'goodstein', ruleset: 'goodstein@1' }],
        ['wrong ruleset', { ...clone(), ruleset: 'cnf@2' }],
        ['empty source', { ...clone(), source: '' }],
        ['non-string source', { ...clone(), source: 1 }],
        ['non-boolean truncated', { ...clone(), truncated: 'no' }],
        ['missing entries', (() => { const c = clone(); delete c.entries; return c; })()],
        ['non-array entries', { ...clone(), entries: {} }],
        ['empty entries without stop', { ...clone(), entries: [] }],
        ['numeric index', { ...clone(), entries: [{ ...clone().entries[0], index: 2 }] }],
        ['leading zero index', { ...clone(), entries: [{ ...clone().entries[0], index: '02' }] }],
        ['overflow index', { ...clone(), entries: [{ ...clone().entries[0], index: '18446744073709551616' }] }],
        ['empty term', { ...clone(), entries: [{ ...clone().entries[0], term: '' }] }],
        ['missing rule', (() => { const c = clone(); delete c.entries[0].rule; return c; })()],
        ['empty rule', { ...clone(), entries: [{ ...clone().entries[0], rule: '' }] }],
        ['unregistered rule', { ...clone(), entries: [{ ...clone().entries[0], rule: 'cnf/fundamental-sequence@9' }] }],
        ['wrong-system rule', { ...clone(), entries: [{ ...clone().entries[0], rule: 'bms/fundamental-sequence@1' }] }],
        ['syntax rule', { ...clone(), entries: [{ ...clone().entries[0], rule: 'cnf/syntax@1' }] }],
        ['bad stop code', { ...stopped, stop: { ...stopped.stop, code: 'surprise/stop' } }],
        ['empty stop message', { ...stopped, stop: { ...stopped.stop, message: '' } }],
        ['numeric stop atIndex', { ...stopped, stop: { ...stopped.stop, atIndex: 0 } }],
        ['leading zero stop atIndex', { ...stopped, stop: { ...stopped.stop, atIndex: '00' } }],
        ['overflow stop atIndex', { ...stopped, stop: { ...stopped.stop, atIndex: '18446744073709551616' } }],
        ['missing bms result', (() => { const c = JSON.parse(JSON.stringify(bmsBase)); delete c.entries[0].bms.result; return c; })()],
        ['bms copies number', { ...JSON.parse(JSON.stringify(bmsBase)), entries: [{ ...bmsBase.entries[0], bms: { ...bmsBase.entries[0].bms, copies: 1 } }] }],
        ['bms copies leading zero', { ...JSON.parse(JSON.stringify(bmsBase)), entries: [{ ...bmsBase.entries[0], bms: { ...bmsBase.entries[0].bms, copies: '01' } }] }],
        ['bms negative root', { ...JSON.parse(JSON.stringify(bmsBase)), entries: [{ ...bmsBase.entries[0], bms: { ...bmsBase.entries[0].bms, root: -1 } }] }],
        ['bms bad good entry', { ...JSON.parse(JSON.stringify(bmsBase)), entries: [{ ...bmsBase.entries[0], bms: { ...bmsBase.entries[0].bms, good: [1] } }] }],
        ['bms wrong result', { ...JSON.parse(JSON.stringify(bmsBase)), entries: [{ ...bmsBase.entries[0], bms: { ...bmsBase.entries[0].bms, result: 'wrong' } }] }],
        ['block copies number', { ...JSON.parse(JSON.stringify(zeroBase)), entries: [zeroBase.entries[0], { ...zeroBase.entries[1], block: { ...zeroBase.entries[1].block, copies: 1 } }] }],
        ['block wrong rule', { ...JSON.parse(JSON.stringify(zeroBase)), entries: [zeroBase.entries[0], { ...zeroBase.entries[1], block: { ...zeroBase.entries[1].block, rule: 'cnf/fundamental-sequence@1' } }] }],
        ['block bad candidates', { ...JSON.parse(JSON.stringify(zeroBase)), entries: [zeroBase.entries[0], { ...zeroBase.entries[1], block: { ...zeroBase.entries[1].block, candidates: [{ column: 0, value: '1', accepted: true, relation: 'sideways' }] } }] }],
        ['y copies overflow', { ...JSON.parse(JSON.stringify(zeroBase)), entries: [zeroBase.entries[0], { ...zeroBase.entries[1], y: { ...zeroBase.entries[1].y, copies: '18446744073709551616' } }] }],
        ['y wrong result', { ...JSON.parse(JSON.stringify(zeroBase)), entries: [zeroBase.entries[0], { ...zeroBase.entries[1], y: { ...zeroBase.entries[1].y, result: 'wrong' } }] }],
        ['y bad candidates', { ...JSON.parse(JSON.stringify(zeroBase)), entries: [zeroBase.entries[0], { ...zeroBase.entries[1], y: { ...zeroBase.entries[1].y, candidates: [{ column: 0, value: '1', accepted: true, relation: 'sideways' }] } }] }],
        ['y missing width', { ...JSON.parse(JSON.stringify(zeroBase)), entries: [zeroBase.entries[0], { ...zeroBase.entries[1], y: (() => { const y = { ...zeroBase.entries[1].y }; delete y.width; return y; })() }] }],
    ];
    for (const [name, value] of cases) {
        assertInvalid(value, name);
    }
});

test('the CLI saves and replays CNF, BMS, omega-Y and stopped sampling records', (t) => {
    const dir = tempDir(t);
    const cnfPath = path.join(dir, 'cnf.json');
    const cnfSvg = path.join(dir, 'cnf.svg');
    const saved = run([
        'draw',
        'cnf:ω^2',
        '--kind',
        'expansion',
        '--mode',
        'fundamental-sequence',
        '--indices',
        '2,7',
        '--sampling-out',
        cnfPath,
        '--out',
        cnfSvg,
    ]);
    assert.equal(saved.status, 0, saved.stderr);
    const record = JSON.parse(readFileSync(cnfPath, 'utf8')) as {
        schema: number;
        system: string;
        ruleset: string;
        source: string;
        truncated: boolean;
        entries: Array<{ index: string; term: string; rule: string }>;
    };
    assert.equal(record.schema, 1);
    assert.equal(record.system, 'cnf');
    assert.equal(record.ruleset, 'cnf@1');
    assert.equal(record.source, 'ω^2');
    assert.equal(record.truncated, false);
    assert.deepEqual(record.entries.map((entry) => entry.index), ['2', '7']);
    assert.ok(record.entries.every((entry) => entry.rule === 'cnf/fundamental-sequence@1'));

    const direct = run(['--json', 'draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'fundamental-sequence', '--indices', '2,7']);
    const replay = run(['--json', 'draw', 'cnf:ω^2', '--kind', 'expansion', '--sampling', cnfPath]);
    assert.equal(direct.status, 0, direct.stderr);
    assert.equal(replay.status, 0, replay.stderr);
    assert.deepEqual(JSON.parse(replay.stdout), JSON.parse(direct.stdout));
    const replaySvg = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--sampling', cnfPath]);
    assert.equal(replaySvg.status, 0, replaySvg.stderr);
    assert.equal(replaySvg.stdout, readFileSync(cnfSvg, 'utf8'));

    const bmsPath = path.join(dir, 'bms.json');
    const bmsSaved = run([
        'draw',
        'bms:(0,0)(1,1)(2,2)',
        '--kind',
        'expansion',
        '--mode',
        'fundamental-sequence',
        '--indices',
        '2',
        '--sampling-out',
        bmsPath,
    ]);
    assert.equal(bmsSaved.status, 0, bmsSaved.stderr);
    const bmsRecord = JSON.parse(readFileSync(bmsPath, 'utf8')) as {
        ruleset: string;
        entries: Array<{ rule: string; bms?: { copies: string } }>;
    };
    assert.equal(bmsRecord.ruleset, 'bms@1');
    assert.equal(bmsRecord.entries[0]?.rule, 'bms/fundamental-sequence@2');
    assert.equal(typeof bmsRecord.entries[0]?.bms?.copies, 'string');
    assert.equal(
        run(['--json', 'draw', 'bms:(0,0)(1,1)(2,2)', '--kind', 'expansion', '--sampling', bmsPath]).status,
        0,
    );

    const omegaPath = path.join(dir, 'omega-y.json');
    const omegaSaved = run([
        'draw',
        'w-y:1,2,4,5,4',
        '--kind',
        'expansion',
        '--mode',
        'fundamental-sequence',
        '--take',
        '1',
        '--index',
        '1',
        '--leg-based-ascension',
        '--sampling-out',
        omegaPath,
    ]);
    assert.equal(omegaSaved.status, 0, omegaSaved.stderr);
    const omegaRecord = JSON.parse(readFileSync(omegaPath, 'utf8')) as {
        ruleset: string;
        entries: Array<{ rule: string; block?: { rule?: string } }>;
    };
    assert.equal(omegaRecord.ruleset, 'w-y@1');
    assert.equal(omegaRecord.entries[0]?.rule, 'w-y/fundamental-sequence@2');
    assert.equal(omegaRecord.entries[0]?.block?.rule, 'w-y/fundamental-sequence@2');
    const omegaReplay = run(['--json', 'draw', 'w-y:1,2,4,5,4', '--kind', 'expansion', '--sampling', omegaPath]);
    assert.equal(omegaReplay.status, 0, omegaReplay.stderr);

    const stopPath = path.join(dir, 'stop.json');
    const stopSaved = run([
        'draw',
        'cnf:ω + 1',
        '--kind',
        'expansion',
        '--mode',
        'fundamental-sequence',
        '--take',
        '4',
        '--sampling-out',
        stopPath,
    ]);
    assert.equal(stopSaved.status, 0, stopSaved.stderr);
    const stopRecord = JSON.parse(readFileSync(stopPath, 'utf8')) as {
        truncated: boolean;
        entries: unknown[];
        stop?: { code: string; atIndex?: string };
    };
    assert.equal(stopRecord.truncated, true);
    assert.deepEqual(stopRecord.entries, []);
    assert.equal(stopRecord.stop?.code, 'rule/not-applicable');
    assert.equal(stopRecord.stop?.atIndex, '0');
    const stopReplay = run(['--json', 'draw', 'cnf:ω + 1', '--kind', 'expansion', '--sampling', stopPath]);
    assert.equal(stopReplay.status, 0, stopReplay.stderr);
    const stopSummary = JSON.parse(stopReplay.stdout) as { stop?: { code: string } };
    assert.equal(stopSummary.stop?.code, 'rule/not-applicable');
});

test('draw --sampling replays a synthetic record and rejects tampering or invalid options', (t) => {
    const dir = tempDir(t);
    const recordPath = path.join(dir, 'synthetic.json');
    const record = {
        schema: 1,
        system: 'cnf',
        ruleset: 'cnf@1',
        source: 'ω^2',
        truncated: false,
        entries: [
            { index: '9007199254740993', term: 'custom-a', rule: 'cnf/fundamental-sequence@1' },
            { index: '7', term: 'custom-b', rule: 'cnf/fundamental-sequence@1' },
        ],
    };
    writeFileSync(recordPath, JSON.stringify(record), 'utf8');
    const replay = run(['--json', 'draw', 'cnf:ω^2', '--kind', 'expansion', '--sampling', recordPath]);
    assert.equal(replay.status, 0, replay.stderr);
    const summary = JSON.parse(replay.stdout) as {
        mode?: string;
        drawn: { from: string; to: string };
        steps: Array<{ index: string; result?: string }>;
    };
    assert.equal(summary.mode, 'fundamental-sequence');
    assert.equal(summary.drawn.from, '9007199254740993');
    assert.equal(summary.drawn.to, '7');
    assert.deepEqual(
        summary.steps.map((step) => step.result),
        ['custom-a', 'custom-b'],
    );
    assert.equal(summary.steps[0]?.index, '9007199254740993');
    const svgReplay = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--sampling', recordPath]);
    assert.equal(svgReplay.status, 0, svgReplay.stderr);
    assert.match(svgReplay.stdout, /custom-a/);
    assert.match(svgReplay.stdout, /custom-b/);

    const tampered: Array<[string, unknown]> = [
        ['wrong schema', { ...record, schema: 2 }],
        ['wrong system', { ...record, system: 'bms', ruleset: 'bms@1' }],
        ['wrong ruleset', { ...record, ruleset: 'cnf@2' }],
        ['empty source', { ...record, source: '' }],
        ['empty entries', { ...record, entries: [] }],
        ['missing entries', { ...record, entries: undefined }],
        ['numeric index', { ...record, entries: [{ ...record.entries[0], index: 9_007_199_254_740_993 }] }],
        ['leading zero index', { ...record, entries: [{ ...record.entries[0], index: '07' }] }],
        ['overflow index', { ...record, entries: [{ ...record.entries[0], index: '18446744073709551616' }] }],
        ['empty term', { ...record, entries: [{ ...record.entries[0], term: '' }] }],
        ['wrong rule', { ...record, entries: [{ ...record.entries[0], rule: 'cnf/syntax@1' }] }],
        ['non-boolean truncated', { ...record, truncated: 0 }],
        ['missing record kind', { schema: 1 }],
        ['array root', []],
    ];
    for (const [name, value] of tampered) {
        const tamperedPath = path.join(dir, `${name.replace(/ /g, '-')}.json`);
        writeFileSync(tamperedPath, JSON.stringify(value), 'utf8');
        const result = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--sampling', tamperedPath]);
        assert.equal(result.status, 2, `${name}: ${result.stderr}`);
        assert.match(result.stderr, /diagram\/invalid-option/, name);
    }

    const wrongSystem = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--sampling', recordPath, '--system', 'bms']);
    assert.equal(wrongSystem.status, 2);
    assert.match(wrongSystem.stderr, /diagram\/invalid-option/);
    const wrongTerm = run(['draw', 'cnf:ω^3', '--kind', 'expansion', '--sampling', recordPath]);
    assert.equal(wrongTerm.status, 2);
    assert.match(wrongTerm.stderr, /diagram\/invalid-option/);

    for (const args of [
        ['--mode', 'fundamental-sequence'],
        ['--steps', '1'],
        ['--record', recordPath],
        ['--trace', recordPath],
        ['--trace-out', path.join(dir, 'other-trace.json')],
        ['--sampling-out', path.join(dir, 'other-sampling.json')],
        ['--indices', '1,2'],
        ['--take', '1'],
        ['--index', '1'],
        ['--budget', '100'],
        ['--leg-based-ascension'],
    ]) {
        const result = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--sampling', recordPath, ...args]);
        assert.equal(result.status, 2, args.join(' '));
        assert.match(result.stderr, /diagram\/invalid-option/, args.join(' '));
    }

    const noRecord = path.join(dir, 'must-not-exist.json');
    const failed = run([
        'draw',
        'nat:1',
        '--kind',
        'expansion',
        '--mode',
        'fundamental-sequence',
        '--sampling-out',
        noRecord,
    ]);
    assert.equal(failed.status, 2, failed.stderr);
    assert.equal(existsSync(noRecord), false);

    for (const args of [
        ['draw', 'cnf:ω^2', '--kind', 'expansion', '--take', '2', '--sampling-out', path.join(dir, 'missing-mode.json')],
        [
            'draw',
            'cnf:ω^2',
            '--kind',
            'expansion',
            '--mode',
            'continuous',
            '--sampling-out',
            path.join(dir, 'continuous.json'),
        ],
        ['draw', 'cnf:ω^2', '--kind', 'abyss', '--sampling-out', path.join(dir, 'abyss.json')],
        ['draw', 'cnf:ω^2', '--kind', 'block', '--sampling-out', path.join(dir, 'block.json')],
        [
            'draw',
            'cnf:ω^2',
            '--kind',
            'expansion',
            '--mode',
            'fundamental-sequence',
            '--steps',
            '2',
            '--sampling-out',
            path.join(dir, 'steps.json'),
        ],
        [
            'draw',
            'cnf:ω^2',
            '--kind',
            'expansion',
            '--mode',
            'fundamental-sequence',
            '--trace',
            recordPath,
            '--sampling-out',
            path.join(dir, 'trace.json'),
        ],
        [
            'draw',
            'cnf:ω^2',
            '--kind',
            'expansion',
            '--mode',
            'fundamental-sequence',
            '--trace-out',
            path.join(dir, 'trace-out.json'),
            '--sampling-out',
            path.join(dir, 'both.json'),
        ],
        [
            'draw',
            'cnf:ω^2',
            '--kind',
            'expansion',
            '--mode',
            'fundamental-sequence',
            '--record',
            recordPath,
            '--sampling-out',
            path.join(dir, 'record.json'),
        ],
    ]) {
        const result = run(args);
        assert.equal(result.status, 2, `${args.join(' ')}: ${result.stderr}`);
        assert.match(result.stderr, /diagram\/(invalid-option|unsupported)/, args.join(' '));
    }
});

test('sampling record rejects mixed omega-Y ascension settings per entry', () => {
    const base = omegaY.parse('1,2,4,5,4');
    const defaultRecord = toSamplingRecord(base.fundamentalSequence().sample({ indices: [1n] }));
    const variantRecord = JSON.parse(
        JSON.stringify(
            toSamplingRecord(
                base.fundamentalSequence({ legBasedAscension: true }).sample({ indices: [1n] }),
            ),
        ),
    ) as Record<string, any>;
    assert.equal(defaultRecord.entries[0]!.rule, 'w-y/fundamental-sequence@1');
    assert.equal(variantRecord.entries[0].rule, 'w-y/fundamental-sequence@2');
    variantRecord.entries.push({ ...defaultRecord.entries[0], index: '2' });
    assert.throws(
        () => parseSamplingRecord(variantRecord),
        /one sampling record fixes one rule setting; got w-y\/fundamental-sequence@2, w-y\/fundamental-sequence@1/,
    );
});