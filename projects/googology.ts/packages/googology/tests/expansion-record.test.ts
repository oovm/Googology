import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import { reduction } from '../src/diagram.js';
import { parseExpansionTraceRecord, toExpansionTraceRecord } from '../src/operations.js';
import { cnf, omegaY } from '../src/systems.js';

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
    const dir = mkdtempSync(path.join(tmpdir(), 'googology-expansion-record-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    return dir;
}

test('continuous expansion records preserve wide observation indices and saved chain text', () => {
    const wide = 9_007_199_254_740_993n;
    const trace = cnf.parse('ω^2').fundamentalSequence().reduction({ take: 3, index: wide });
    const record = toExpansionTraceRecord(trace);
    assert.equal(record.schema, 1);
    assert.equal(record.system, 'cnf');
    assert.equal(record.ruleset, 'cnf@1');
    assert.equal(record.source, 'ω^2');
    assert.deepEqual(
        record.steps.map((step) => step.index),
        [wide.toString(), wide.toString(), wide.toString()],
    );
    assert.deepEqual(parseExpansionTraceRecord(JSON.parse(JSON.stringify(record))), record);

    const figure = reduction(record);
    assert.equal(figure.summary.mode, 'continuous');
    assert.equal(figure.summary.drawn.from, wide);
    assert.equal(figure.summary.drawn.to, wide);
    assert.match(figure.svg, new RegExp(`\\[${wide}\\]`));
});

test('reduction consumes a saved expansion record without recomputing the next term', () => {
    const record = parseExpansionTraceRecord({
        schema: 1,
        system: 'cnf',
        ruleset: 'cnf@1',
        source: 'ω^2',
        steps: [
            {
                index: '3',
                from: 'ω^2',
                result: 'custom-a',
                rule: 'cnf/fundamental-sequence@1',
                status: 'expanded',
            },
            {
                index: '3',
                from: 'custom-a',
                result: 'custom-b',
                rule: 'cnf/fundamental-sequence@1',
                status: 'expanded',
            },
            { index: '3', from: 'custom-b', status: 'budget-exhausted' },
        ],
    });
    const figure = reduction(record);
    assert.equal(figure.summary.mode, 'continuous');
    assert.equal(figure.summary.nodes, 4);
    assert.deepEqual(
        figure.summary.steps?.map((step) => step.result),
        ['custom-a', 'custom-b', undefined],
    );
    assert.equal(figure.summary.stop?.code, 'budget/exhausted');
    assert.match(figure.svg, /custom-a/);
    assert.match(figure.svg, /custom-b/);
});

test('expansion record validation rejects malformed records and tampered chains', () => {
    const trace = cnf.parse('ω^2').fundamentalSequence().reduction({ take: 3, index: 2n });
    const record = toExpansionTraceRecord(trace);
    const clone = () => JSON.parse(JSON.stringify(record)) as Record<string, any>;
    const cases: Array<[string, Record<string, any>]> = [
        ['missing schema', (() => { const c = clone(); delete c.schema; return c; })()],
        ['wrong schema', { ...clone(), schema: 2 }],
        ['unknown system', { ...clone(), system: 'bm33' }],
        ['nat system', { ...clone(), system: 'nat', ruleset: 'nat@1' }],
        ['goodstein system', { ...clone(), system: 'goodstein', ruleset: 'goodstein@1' }],
        ['wrong ruleset', { ...clone(), ruleset: 'cnf@2' }],
        ['empty source', { ...clone(), source: '' }],
        ['empty steps', { ...clone(), steps: [] }],
        ['numeric index', { ...clone(), steps: [{ ...clone().steps[0], index: 2 }, clone().steps[1]] }],
        ['leading zero index', { ...clone(), steps: [{ ...clone().steps[0], index: '02' }] }],
        ['overflow index', { ...clone(), steps: [{ ...clone().steps[0], index: '18446744073709551616' }] }],
        ['mixed observation indices', { ...clone(), steps: [clone().steps[0], { ...clone().steps[1], index: '3' }] }],
        ['wrong first source', { ...clone(), steps: [{ ...clone().steps[0], from: 'ω + 1' }] }],
        ['broken chain', { ...clone(), steps: [clone().steps[0], { ...clone().steps[1], from: 'ω' }] }],
        ['missing result', (() => { const c = clone(); delete c.steps[0].result; return c; })()],
        ['empty result', { ...clone(), steps: [{ ...clone().steps[0], result: '' }] }],
        ['missing rule', (() => { const c = clone(); delete c.steps[0].rule; return c; })()],
        ['unregistered rule', { ...clone(), steps: [{ ...clone().steps[0], rule: 'cnf/fundamental-sequence@9' }] }],
        ['wrong-system rule', { ...clone(), steps: [{ ...clone().steps[0], rule: 'bms/fundamental-sequence@1' }] }],
        ['syntax rule', { ...clone(), steps: [{ ...clone().steps[0], rule: 'cnf/syntax@1' }] }],
        ['unknown status', { ...clone(), steps: [{ ...clone().steps[0], status: 'surprise' }] }],
        ['stop before last', {
            ...clone(),
            steps: [
                { index: '2', from: 'ω^2', status: 'cancelled' },
                { index: '2', from: 'ω^2', result: 'ω·2', rule: 'cnf/fundamental-sequence@1', status: 'expanded' },
            ],
        }],
        ['stop with result', { ...clone(), steps: [{ index: '2', from: 'ω^2', result: 'budget reached', status: 'budget-exhausted' }] }],
        ['stop with rule', {
            ...clone(),
            steps: [{ index: '2', from: 'ω^2', rule: 'cnf/fundamental-sequence@1', status: 'budget-exhausted' }],
        }],
    ];
    for (const [name, value] of cases) {
        assert.throws(
            () => parseExpansionTraceRecord(value),
            (error: { code?: string }) => error.code === 'diagram/invalid-option',
            name,
        );
    }
    assert.throws(
        () => reduction({ ...record, steps: [{ ...record.steps[0], from: 'ω' }] }),
        (error: { code?: string }) => error.code === 'diagram/invalid-option',
    );
});

test('the CLI saves continuous CNF and omega-Y records and replays the same figure', (t) => {
    const dir = tempDir(t);
    const cnfPath = path.join(dir, 'cnf.json');
    const cnfSvg = path.join(dir, 'cnf.svg');
    const saved = run([
        'draw',
        'cnf:ω^2',
        '--kind',
        'expansion',
        '--mode',
        'continuous',
        '--take',
        '4',
        '--index',
        '2',
        '--trace-out',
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
        steps: Array<{ index: string; rule?: string }>;
    };
    assert.equal(record.schema, 1);
    assert.equal(record.system, 'cnf');
    assert.equal(record.ruleset, 'cnf@1');
    assert.equal(record.source, 'ω^2');
    assert.ok(record.steps.length >= 1);
    assert.deepEqual(
        record.steps.map((step) => step.index),
        record.steps.map(() => '2'),
    );
    assert.equal(record.steps[0]?.rule, 'cnf/fundamental-sequence@1');

    const direct = run(['--json', 'draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'continuous', '--take', '4', '--index', '2']);
    const replay = run(['--json', 'draw', 'cnf:ω^2', '--kind', 'expansion', '--trace', cnfPath]);
    assert.equal(direct.status, 0, direct.stderr);
    assert.equal(replay.status, 0, replay.stderr);
    assert.deepEqual(JSON.parse(replay.stdout), JSON.parse(direct.stdout));

    const replaySvg = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--trace', cnfPath]);
    assert.equal(replaySvg.status, 0, replaySvg.stderr);
    assert.equal(replaySvg.stdout, readFileSync(cnfSvg, 'utf8'));

    const hydraPath = path.join(dir, 'hydra.json');
    const hydraSaved = run([
        'draw',
        'hydra:(()(()))',
        '--kind',
        'expansion',
        '--mode',
        'continuous',
        '--take',
        '2',
        '--trace-out',
        hydraPath,
    ]);
    assert.equal(hydraSaved.status, 0, hydraSaved.stderr);
    const hydraRecord = JSON.parse(readFileSync(hydraPath, 'utf8')) as { source: string; steps: Array<{ rule?: string }> };
    assert.equal(hydraRecord.source, '(()(()))');
    assert.equal(hydraRecord.steps[0]?.rule, 'hydra/fundamental-sequence@1');
    const hydraReplay = run(['--json', 'draw', 'hydra:(()(()))', '--kind', 'expansion', '--trace', hydraPath]);
    assert.equal(hydraReplay.status, 0, hydraReplay.stderr);
    assert.equal((JSON.parse(hydraReplay.stdout) as { mode?: string }).mode, 'continuous');

    const omegaPath = path.join(dir, 'omega-y.json');
    const omegaSaved = run([
        'draw',
        'w-y:1,2,4,5,4',
        '--kind',
        'expansion',
        '--mode',
        'continuous',
        '--take',
        '3',
        '--index',
        '2',
        '--leg-based-ascension',
        '--trace-out',
        omegaPath,
    ]);
    assert.equal(omegaSaved.status, 0, omegaSaved.stderr);
    const omegaRecord = JSON.parse(readFileSync(omegaPath, 'utf8')) as {
        system: string;
        ruleset: string;
        steps: Array<{ rule?: string }>;
    };
    assert.equal(omegaRecord.system, 'w-y');
    assert.equal(omegaRecord.ruleset, 'w-y@1');
    assert.equal(omegaRecord.steps[0]?.rule, 'w-y/fundamental-sequence@2');
    const omegaReplay = run(['--json', 'draw', 'w-y:1,2,4,5,4', '--kind', 'expansion', '--trace', omegaPath]);
    assert.equal(omegaReplay.status, 0, omegaReplay.stderr);
    const omegaSummary = JSON.parse(omegaReplay.stdout) as { mode?: string; drawn: { from: string; to: string } };
    assert.equal(omegaSummary.mode, 'continuous');
    assert.equal(omegaSummary.drawn.from, '2');
    assert.equal(omegaSummary.drawn.to, '2');

    assert.equal(omegaY.version(), '1');
});

test('draw --trace replays a synthetic continuous chain and rejects tampering or invalid options', (t) => {
    const dir = tempDir(t);
    const recordPath = path.join(dir, 'synthetic.json');
    const record = {
        schema: 1,
        system: 'cnf',
        ruleset: 'cnf@1',
        source: 'ω^2',
        steps: [
            {
                index: '9007199254740993',
                from: 'ω^2',
                result: 'custom-a',
                rule: 'cnf/fundamental-sequence@1',
                status: 'expanded',
            },
            {
                index: '9007199254740993',
                from: 'custom-a',
                result: 'custom-b',
                rule: 'cnf/fundamental-sequence@1',
                status: 'expanded',
            },
            { index: '9007199254740993', from: 'custom-b', status: 'cancelled' },
        ],
    };
    writeFileSync(recordPath, JSON.stringify(record), 'utf8');
    const replay = run(['--json', 'draw', 'cnf:ω^2', '--kind', 'expansion', '--trace', recordPath]);
    assert.equal(replay.status, 0, replay.stderr);
    const summary = JSON.parse(replay.stdout) as {
        mode?: string;
        drawn: { from: string; to: string };
        stop?: { code: string };
        steps: Array<{ index: string; result?: string; status: string }>;
    };
    assert.equal(summary.mode, 'continuous');
    assert.equal(summary.drawn.from, '9007199254740993');
    assert.equal(summary.drawn.to, '9007199254740993');
    assert.equal(summary.stop?.code, 'operation/aborted');
    assert.deepEqual(summary.steps.map((step) => step.result), ['custom-a', 'custom-b', undefined]);
    assert.equal(summary.steps[0]?.index, '9007199254740993');

    const tampered: Array<[string, unknown]> = [
        ['wrong schema', { ...record, schema: 2 }],
        ['wrong system', { ...record, system: 'bms', ruleset: 'bms@1' }],
        ['wrong ruleset', { ...record, ruleset: 'cnf@2' }],
        ['empty source', { ...record, source: '' }],
        ['empty steps', { ...record, steps: [] }],
        ['skipped-like index', { ...record, steps: [record.steps[0], { ...record.steps[1], index: '4' }, record.steps[2]] }],
        ['leading zero index', { ...record, steps: [{ ...record.steps[0], index: '02' }, record.steps[1], record.steps[2]] }],
        ['overflow index', { ...record, steps: [{ ...record.steps[0], index: '18446744073709551616' }, record.steps[1], record.steps[2]] }],
        ['broken chain', { ...record, steps: [record.steps[0], { ...record.steps[1], from: 'ω' }, record.steps[2]] }],
        ['empty result', { ...record, steps: [{ ...record.steps[0], result: '' }, record.steps[1], record.steps[2]] }],
        ['wrong rule', { ...record, steps: [{ ...record.steps[0], rule: 'cnf/syntax@1' }, record.steps[1], record.steps[2]] }],
        ['unknown status', { ...record, steps: [{ ...record.steps[0], status: 'surprise' }, record.steps[1], record.steps[2]] }],
        ['stop before last', {
            ...record,
            steps: [
                { index: record.steps[0]!.index, from: 'ω^2', status: 'cancelled' },
                record.steps[0],
            ],
        }],
        ['stop with result', {
            ...record,
            steps: [{ index: record.steps[0]!.index, from: 'ω^2', result: 'budget reached', status: 'budget-exhausted' }],
        }],
        ['missing record kind', { schema: 1 }],
        ['array root', []],
    ];
    for (const [name, value] of tampered) {
        const tamperedPath = path.join(dir, `${name.replace(/ /g, '-')}.json`);
        writeFileSync(tamperedPath, JSON.stringify(value), 'utf8');
        const result = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--trace', tamperedPath]);
        assert.equal(result.status, 2, `${name}: ${result.stderr}`);
        assert.match(result.stderr, /diagram\/invalid-option/, name);
    }

    const wrongSystem = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--trace', recordPath, '--system', 'bms']);
    assert.equal(wrongSystem.status, 2);
    assert.match(wrongSystem.stderr, /diagram\/invalid-option/);

    const wrongTerm = run(['draw', 'cnf:ω^3', '--kind', 'expansion', '--trace', recordPath]);
    assert.equal(wrongTerm.status, 2);
    assert.match(wrongTerm.stderr, /diagram\/invalid-option/);

    for (const args of [
        ['--mode', 'continuous'],
        ['--steps', '1'],
        ['--record', recordPath],
        ['--indices', '1,2'],
        ['--take', '1'],
        ['--index', '1'],
        ['--budget', '100'],
        ['--trace-out', path.join(dir, 'other.json')],
    ]) {
        const result = run(['draw', 'cnf:ω^2', '--kind', 'expansion', '--trace', recordPath, ...args]);
        assert.equal(result.status, 2, args.join(' '));
        assert.match(result.stderr, /diagram\/invalid-option/, args.join(' '));
    }

    for (const args of [
        ['draw', 'cnf:ω^2', '--kind', 'expansion', '--take', '2', '--trace-out', path.join(dir, 'missing-mode.json')],
        ['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'fundamental-sequence', '--trace-out', path.join(dir, 'sample-mode.json')],
        ['draw', 'cnf:ω^2', '--kind', 'abyss', '--mode', 'continuous', '--trace-out', path.join(dir, 'abyss.json')],
        ['draw', 'cnf:ω^2', '--kind', 'block', '--mode', 'continuous', '--trace-out', path.join(dir, 'block.json')],
        ['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'continuous', '--steps', '2', '--trace-out', path.join(dir, 'steps.json')],
        ['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'continuous', '--indices', '1,2', '--trace-out', path.join(dir, 'indices.json')],
        ['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'continuous', '--view', 'numbers', '--trace-out', path.join(dir, 'view.json')],
        ['draw', 'cnf:ω^2', '--kind', 'expansion', '--mode', 'continuous', '--track', '0', '--trace-out', path.join(dir, 'track.json')],
        ['draw', 'nat:1', '--kind', 'expansion', '--mode', 'continuous', '--trace-out', path.join(dir, 'nat.json')],
        ['draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--mode', 'continuous', '--trace-out', path.join(dir, 'goodstein.json')],
    ]) {
        const result = run(args);
        assert.equal(result.status, 2, `${args.join(' ')}: ${result.stderr}`);
        assert.match(result.stderr, /diagram\/(invalid-option|unsupported)/, args.join(' '));
    }
});
