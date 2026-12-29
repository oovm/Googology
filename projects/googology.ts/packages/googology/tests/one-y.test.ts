import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync } from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import { abyss, mountain } from '../src/diagram.js';
import { GoogologyError, omegaY, oneY } from '../src/notation.js';
import * as service from '../src/service.js';

function repositoryRoot(): string {
    let current = path.dirname(fileURLToPath(import.meta.url));
    for (let depth = 0; depth < 8; depth += 1) {
        if (existsSync(path.join(current, 'documentation', 'features.json'))) return current;
        current = path.dirname(current);
    }
    throw new Error('could not locate the repository root');
}

test('1-y keeps original positions in sparse layers instead of compressing gaps', () => {
    const figure = abyss(oneY.parse('1,2,1,3'));
    assert.deepEqual(figure.summary.cells, [
        ['1', '1'],
        ['2', ''],
        ['1', '2'],
        ['3', ''],
    ]);
    assert.deepEqual(figure.summary.parentRows, [
        [null, null],
        [0, null],
        [null, null],
        [2, null],
    ]);
    assert.equal(figure.summary.nodes, 6);
    assert.equal(figure.summary.edges, 2);
    assert.equal(figure.summary.abyss?.view, 'positions');
    const lanes = figure.summary.abyss?.lanes;
    assert.ok(lanes);
    assert.equal(lanes.rows[1]?.cells[1]?.position, 2);
    assert.doesNotMatch(figure.svg, /id="abyss-leg-/);
    assert.match(figure.svg, /id="abyss-difference-1-2-minuend"/);
    assert.match(figure.svg, /id="abyss-difference-1-2-subtrahend"/);
    assert.doesNotMatch(figure.svg, /official whY|each row is a lane|top to bottom/);
});

test('w-y 1,4,16 slices keep original positions and slice-local parent edges', () => {
    const figure = abyss(omegaY.parse('1,4,16'));
    assert.deepEqual(figure.summary.cells, [
        ['1', '', '', '', '', '', ''],
        ['4', '3', '', '2', '', '', '1'],
        ['16', '12', '9', '6', '4', '2', '1'],
    ]);
    assert.deepEqual(figure.summary.parentRows, [
        [null, null, null, null, null, null, null],
        [0, null, null, null, null, null, null],
        [1, 1, null, 1, null, null, null],
    ]);
    assert.equal(figure.summary.nodes, 12);
    assert.equal(figure.summary.edges, 4);
    assert.match(figure.svg, /id="abyss-cell-2-2"[^>]*>9</);
    assert.doesNotMatch(figure.svg, /id="abyss-cell-2-1"/);
    assert.match(figure.svg, /id="abyss-cell-3-2"[^>]*>6</);
    assert.match(figure.svg, /id="abyss-cell-3-1"[^>]*>2</);
    assert.match(figure.svg, /id="abyss-cell-6-1"[^>]*>1</);
    assert.match(figure.svg, /id="abyss-cell-6-2"[^>]*>1</);
    assert.doesNotMatch(figure.svg, /dim-1 contour slices|top to bottom|each row is a lane/);
});

test('1-y and w-y parse, compare and keep distinct official expansions', () => {
    const one = oneY.parse('1,4,16');
    assert.equal(one.system, '1-y');
    assert.equal(one.ruleset, '1-y@1');
    const omega = omegaY.parse('1,4,16');
    assert.equal(omega.system, 'w-y');
    assert.equal(omega.ruleset, 'w-y@1');
    const less = oneY.parse('1,2,3').compare(oneY.parse('1,3'));
    assert.equal(less.status, 'decided');
    assert.equal(less.order, 'less');
    const same = omegaY.parse('1,4,16').compare(omegaY.parse('1,4,16'));
    assert.equal(same.status, 'decided');
    assert.equal(same.order, 'equal');
    assert.deepEqual(
        one.fundamentalSequence().sample({ take: 2 }).entries.map((entry) => entry.term.text),
        ['1,4', '1,4,15'],
    );
    assert.deepEqual(
        omega.fundamentalSequence().sample({ take: 2 }).entries.map((entry) => entry.term.text),
        ['1,4', '1,4,15,57'],
    );
    assert.equal(service.fs('1-y', '1,4,16', 2n, 1_000_000).result, '1,4,15,54');
    assert.equal(service.fs('w-y', '1,4,16', 2n, 1_000_000).result, '1,4,15,57,230,1011');
    assert.equal(service.fs('1-y', '1,4', 2n, 1_000_000).result, '1,3,9');
    assert.equal(service.fs('w-y', '1,4', 2n, 1_000_000).result, '1,3,10');
    assert.throws(
        () => oneY.parse('2,3'),
        (error: unknown) => error instanceof GoogologyError && error.code === '1-y/out-of-domain',
    );
    assert.throws(
        () => omegaY.parse('1,0'),
        (error: unknown) => error instanceof GoogologyError && error.code === 'w-y/out-of-domain',
    );
    for (const [system, result] of [
        ['1-y', '1,4'],
        ['w-y', '1,4'],
    ] as const) {
        const rank = service.rank(system, '1,4,16');
        assert.equal(rank.status, 'undecided');
        assert.equal(rank.reason?.code, 'rule/unavailable');
        const empty = service.fs(system, '0', 0n, 1_000_000);
        assert.equal(empty.status, 'not-applicable');
        assert.equal(empty.reason?.code, 'rule/not-applicable');
        assert.ok(result.length > 0);
    }
});

test('1-y and w-y mountain figures expose the official construction and contour slices', () => {
    const one = abyss(oneY.parse('1,4,16'));
    assert.equal(one.summary.system, '1-y');
    assert.deepEqual(one.summary.cells, [
        ['1', '3', '9'],
        ['4', '12', ''],
        ['16', '', ''],
    ]);
    assert.deepEqual(one.summary.parentRows?.[1], [0, 0, null]);
    assert.equal(one.summary.edges, 3);
    assert.deepEqual(one.summary.levels, ['1', '4', '16']);
    assert.ok(one.summary.rules.some((rule) => rule.id === '1-y/fundamental-sequence@1') === false);
    assert.equal(one.summary.abyss?.view, 'positions');
    assert.equal(one.summary.abyss?.lanes?.rows.length, 3);
    assert.equal(one.summary.abyss?.lanes?.rows[2]?.cells[0]?.value, '9');
    assert.doesNotMatch(one.svg, /official whY|top to bottom|each row is a lane/);
    const omega = abyss(omegaY.parse('1,4,16'));
    assert.equal(omega.summary.system, 'w-y');
    assert.deepEqual(omega.summary.cells, [
        ['1', '', '', '', '', '', ''],
        ['4', '3', '', '2', '', '', '1'],
        ['16', '12', '9', '6', '4', '2', '1'],
    ]);
    assert.deepEqual(omega.summary.parentRows?.[2]?.[3], 1, 'r3 leaf 6 keeps its parent at original position 1');
    assert.equal(omega.summary.nodes, 12);
    assert.equal(omega.summary.edges, 4);
    assert.equal(omega.summary.abyss?.view, 'positions');
    assert.equal(omega.summary.abyss?.lanes?.rows.length, 7);
    assert.equal(omega.summary.abyss?.lanes?.rows[2]?.cells.length, 1);
    assert.equal(omega.summary.abyss?.lanes?.rows[2]?.cells[0]?.column, 2);
    assert.equal(omega.summary.abyss?.lanes?.rows[2]?.cells[0]?.value, '9');
    assert.deepEqual(
        omega.summary.abyss?.lanes?.rows[3]?.cells.map((cell) => [cell.column, cell.value]),
        [[1, '2'], [2, '6']],
    );
    assert.deepEqual(
        omega.summary.abyss?.lanes?.rows[6]?.cells.map((cell) => [cell.column, cell.value]),
        [[1, '1'], [2, '1']],
    );
    assert.doesNotMatch(omega.svg, /dim-1 contour slices|top to bottom|each row is a lane/);
});

test('CLI defaults to abyss and accepts a mountain with the same ω-Y slice addresses', () => {
    const root = repositoryRoot();
    const cli = path.join(root, 'projects', 'googology.ts', 'packages', 'googology', 'dist', 'cli.js');
    const draw = (args: string[]) => {
        const result = spawnSync(process.execPath, [cli, '--json', 'draw', 'w-y:1,4,16', ...args], { encoding: 'utf8' });
        assert.equal(result.status, 0, result.stderr);
        return JSON.parse(result.stdout);
    };
    const down = draw([]);
    const up = draw(['--kind', 'mountain']);
    assert.equal(down.kind, 'abyss');
    assert.equal(up.kind, 'mountain');
    assert.deepEqual(up.abyss, down.abyss);
    assert.equal(up.abyss.lanes.rows[3].label, 'ω');
    assert.equal(up.abyss.lanes.rows[6].label, 'ω²');
    const term = omegaY.parse('1,4,16');
    assert.deepEqual(mountain(term, { track: 2 }).summary.abyss, abyss(term, { track: 2 }).summary.abyss);
    const invalid = spawnSync(process.execPath, [cli, 'draw', '--kind', 'mountain', '--index', '1', 'w-y:1,4,16'], { encoding: 'utf8' });
    assert.notEqual(invalid.status, 0);
    for (const [system, result] of [
        ['1-y', '1,4,15,54'],
        ['w-y', '1,4,15,57,230,1011'],
    ]) {
        const run = spawnSync(process.execPath, [cli, '--json', 'fs', `${system}:1,4,16`, '--index', '2', '--budget', '1000000'], {
            encoding: 'utf8',
        });
        assert.equal(run.status, 0, run.stderr);
        const view = JSON.parse(run.stdout) as { status: string; result?: string };
        assert.equal(view.status, 'expanded');
        assert.equal(view.result, result);
        const figure = spawnSync(process.execPath, [cli, '--json', 'draw', '--kind', 'abyss', '--system', system, '1,4,16'], {
            encoding: 'utf8',
        });
        assert.equal(figure.status, 0, figure.stderr);
        const viewFigure = JSON.parse(figure.stdout) as { kind: string; system: string; edges: number };
        assert.equal(viewFigure.kind, 'abyss');
        assert.equal(viewFigure.system, system);
        assert.equal(viewFigure.edges, system === '1-y' ? 3 : 4);
    }
});

test('the CLI keeps wide and non-contiguous figure indices exact and rejects undefined expansion figures', () => {
    const root = repositoryRoot();
    const cli = path.join(root, 'projects', 'googology.ts', 'packages', 'googology', 'dist', 'cli.js');
    const exact = 9_007_199_254_740_993n;
    const sampled = spawnSync(
        process.execPath,
        [cli, '--json', 'draw', '--kind', 'expansion', '--system', 'cnf', 'ω', '--indices', `2,${exact}`, '--budget', '1000'],
        { encoding: 'utf8' },
    );
    assert.equal(sampled.status, 0, sampled.stderr);
    const view = JSON.parse(sampled.stdout) as {
        steps: { index: string }[];
        drawn: { from: string; to: string; count: number };
    };
    assert.deepEqual(view.steps.map((step) => step.index), ['2', String(exact)]);
    assert.deepEqual(view.drawn, { from: '2', to: String(exact), count: 2 });

    const continuous = spawnSync(
        process.execPath,
        [cli, '--json', 'draw', '--kind', 'expansion', '--mode', 'continuous', '--system', 'cnf', 'ω', '--index', String(exact), '--take', '1', '--budget', '1000'],
        { encoding: 'utf8' },
    );
    assert.equal(continuous.status, 0, continuous.stderr);
    const chain = JSON.parse(continuous.stdout) as { steps: { index: string }[]; drawn: { from: string; to: string } };
    assert.deepEqual(chain.steps.map((step) => step.index), [String(exact)]);
    assert.equal(chain.drawn.from, String(exact));
    assert.equal(chain.drawn.to, String(exact));

    const unsupported = spawnSync(
        process.execPath,
        [cli, 'draw', '--kind', 'expansion', '--system', 'goodstein', 'g[2](1)'],
        { encoding: 'utf8' },
    );
    assert.notEqual(unsupported.status, 0);
    assert.match(`${unsupported.stdout}${unsupported.stderr}`, /diagram\/unsupported/);

    const bocf = spawnSync(
        process.execPath,
        [cli, '--json', 'draw', '--kind', 'expansion', '--system', 'bocf', 'ψ_0(2)', '--take', '2', '--budget', '1000'],
        { encoding: 'utf8' },
    );
    assert.equal(bocf.status, 0, bocf.stderr);
    const bocfView = JSON.parse(bocf.stdout) as { steps: { index: string }[] };
    assert.deepEqual(bocfView.steps.map((step) => step.index), ['0', '1']);

    const rejectedMode = spawnSync(
        process.execPath,
        [cli, 'draw', '--kind', 'abyss', '--system', 'cnf', 'ω', '--mode', 'continuous'],
        { encoding: 'utf8' },
    );
    assert.notEqual(rejectedMode.status, 0);
    assert.match(`${rejectedMode.stdout}${rejectedMode.stderr}`, /diagram\/invalid-option/);
});