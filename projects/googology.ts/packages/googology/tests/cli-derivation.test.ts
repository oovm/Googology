import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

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

test('the CLI exposes one deterministic step for hydra and Goodstein', () => {
    const hydra = run(['--json', 'step', 'hydra:(()(()))', '--copies', '2']);
    assert.equal(hydra.status, 0, hydra.stderr);
    const hydraView = JSON.parse(hydra.stdout) as {
        status: string;
        system: string;
        result?: string;
        ordinalBefore?: string;
        ordinalAfter?: string;
    };
    assert.equal(hydraView.status, 'stepped');
    assert.equal(hydraView.system, 'hydra');
    assert.equal(hydraView.result, '(()()()())');
    assert.ok(hydraView.ordinalBefore !== undefined);
    assert.ok(hydraView.ordinalAfter !== undefined);

    const goodstein = run(['--json', 'step', 'goodstein:g[2](ω + 1)']);
    assert.equal(goodstein.status, 0, goodstein.stderr);
    const goodsteinView = JSON.parse(goodstein.stdout) as { status: string; system: string; result?: string };
    assert.equal(goodsteinView.status, 'stepped');
    assert.equal(goodsteinView.system, 'goodstein');
    assert.equal(goodsteinView.result, 'g[3](ω)');
});

test('the CLI reports terminal or unsupported step states without pretending to step', () => {
    const finished = run(['--json', 'step', 'goodstein:g[2](0)']);
    assert.equal(finished.status, 0, finished.stderr);
    assert.equal((JSON.parse(finished.stdout) as { status: string }).status, 'finished');

    const unsupported = run(['--json', 'step', 'cnf:1']);
    assert.equal(unsupported.status, 1, unsupported.stderr);
    assert.equal((JSON.parse(unsupported.stdout) as { status: string }).status, 'not-applicable');

    const wrongCopies = run(['step', 'goodstein:g[2](ω + 1)', '--copies', '2']);
    assert.equal(wrongCopies.status, 2);
    assert.match(wrongCopies.stderr, /cli\/invalid-option/);
});

test('the CLI exposes bounded hydra battle and Goodstein sequence traces', () => {
    const hydra = run(['--json', 'trace', 'hydra:(()(()))', '--max-steps', '3']);
    assert.equal(hydra.status, 0, hydra.stderr);
    const hydraTrace = JSON.parse(hydra.stdout) as {
        system: string;
        ruleset: string;
        steps: { index: number; text: string; from?: string; result?: string; rule?: string; status?: string }[];
        finished: boolean;
        reason: string;
    };
    assert.equal(hydraTrace.system, 'hydra');
    assert.equal(hydraTrace.ruleset, 'hydra@1');
    assert.equal(hydraTrace.steps.length, 3);
    assert.equal(hydraTrace.steps[0]?.from, '(()(()))');
    assert.equal(hydraTrace.steps[0]?.result, hydraTrace.steps[0]?.text);
    assert.equal(hydraTrace.steps[0]?.rule, 'hydra/step@1');
    assert.equal(hydraTrace.steps[0]?.status, 'expanded');
    assert.deepEqual(hydraTrace.steps.map((step) => step.index), [1, 2, 3]);
    assert.equal(hydraTrace.reason, 'step-limit');
    assert.equal(hydraTrace.finished, false);

    const goodstein = run(['--json', 'trace', 'goodstein:g[2](ω + 1)', '--max-steps', '2']);
    assert.equal(goodstein.status, 0, goodstein.stderr);
    const goodsteinTrace = JSON.parse(goodstein.stdout) as {
        system: string;
        ruleset: string;
        steps: { index: number; text: string; rule?: string }[];
        reason: string;
    };
    assert.equal(goodsteinTrace.system, 'goodstein');
    assert.equal(goodsteinTrace.ruleset, 'goodstein@1');
    assert.equal(goodsteinTrace.steps.length, 2);
    assert.equal(goodsteinTrace.steps[0]?.text, 'g[3](ω)');
    assert.equal(goodsteinTrace.steps[0]?.rule, 'goodstein/step@1');
    assert.equal(goodsteinTrace.reason, 'step-limit');

    const text = run(['trace', 'goodstein:g[2](ω + 1)', '--max-steps', '2']);
    assert.equal(text.status, 0, text.stderr);
    assert.match(text.stdout, /trace goodstein:g\[2\]\(ω \+ 1\)/);
    assert.match(text.stdout, /1\. g\[3\]\(ω\)/);
    assert.match(text.stdout, /status: step-limit after 2 steps/);
});

test('trace rejects systems without a derivation driver and invalid bounds', () => {
    const unsupported = run(['trace', 'cnf:1']);
    assert.equal(unsupported.status, 1);
    assert.match(unsupported.stderr, /rule\/not-applicable/);

    const zero = run(['trace', 'goodstein:g[2](0)', '--max-steps', '0']);
    assert.equal(zero.status, 2);
    assert.match(zero.stderr, /cli\/invalid-number/);

    const tooLarge = run(['trace', 'goodstein:g[2](0)', '--max-steps', '10001']);
    assert.equal(tooLarge.status, 2);
    assert.match(tooLarge.stderr, /cli\/invalid-number/);
});

test('the CLI draws recorded Goodstein and hydra step chains with --steps', () => {
    const goodstein = run(['--json', 'draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--steps', '2']);
    assert.equal(goodstein.status, 0, goodstein.stderr);
    const goodsteinSummary = JSON.parse(goodstein.stdout) as {
        kind: string;
        mode?: string;
        nodes: number;
        edges: number;
        stop?: unknown;
        rules: { id: string }[];
        steps: { index: string; from: string; result?: string; rule?: string; status: string }[];
    };
    assert.equal(goodsteinSummary.kind, 'expansion');
    assert.equal(goodsteinSummary.mode, 'steps');
    assert.equal(goodsteinSummary.nodes, 3);
    assert.equal(goodsteinSummary.edges, 2);
    assert.equal(goodsteinSummary.stop, undefined);
    assert.deepEqual(
        goodsteinSummary.rules.map((rule) => rule.id),
        ['goodstein/syntax@1', 'goodstein/step@1'],
    );
    assert.equal(goodsteinSummary.steps[0]?.rule, 'goodstein/step@1');
    assert.equal(goodsteinSummary.steps[0]?.from, 'g[2](ω + 1)');
    assert.equal(goodsteinSummary.steps[0]?.result, 'g[3](ω)');

    const svg = run(['draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--steps', '2']);
    assert.equal(svg.status, 0, svg.stderr);
    assert.match(svg.stdout, /#1/);
    assert.match(svg.stdout, /#2/);
    assert.doesNotMatch(svg.stdout, /\[1\]/);
    assert.doesNotMatch(svg.stdout, /chain-\d+-stop/);

    const hydra = run(['--json', 'draw', 'hydra:(()(()))', '--kind', 'expansion', '--steps', '2']);
    assert.equal(hydra.status, 0, hydra.stderr);
    const hydraSummary = JSON.parse(hydra.stdout) as { mode?: string; rules: { id: string }[] };
    assert.equal(hydraSummary.mode, 'steps');
    assert.deepEqual(
        hydraSummary.rules.map((rule) => rule.id),
        ['hydra/syntax@1', 'hydra/step@1'],
    );

    const continuous = run(['--json', 'draw', 'hydra:(()(()))', '--kind', 'expansion', '--mode', 'continuous', '--take', '2']);
    assert.equal(continuous.status, 0, continuous.stderr);
    const continuousSummary = JSON.parse(continuous.stdout) as { mode?: string; rules: { id: string }[] };
    assert.equal(continuousSummary.mode, 'continuous');
    assert.deepEqual(
        continuousSummary.rules.map((rule) => rule.id),
        ['hydra/syntax@1', 'hydra/fundamental-sequence@1'],
    );
});

test('--steps rejects systems, kinds and options outside the derivation figure', () => {
    const combined = run(['draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--steps', '2', '--mode', 'continuous']);
    assert.equal(combined.status, 2);
    assert.match(combined.stderr, /diagram\/invalid-option/);

    const zero = run(['draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--steps', '0']);
    assert.equal(zero.status, 2);
    assert.match(zero.stderr, /diagram\/invalid-option/);

    const unsupportedSystem = run(['draw', 'cnf:ω^ω', '--kind', 'expansion', '--steps', '2']);
    assert.equal(unsupportedSystem.status, 2);
    assert.match(unsupportedSystem.stderr, /diagram\/invalid-option/);

    const wrongKind = run(['draw', 'goodstein:g[2](ω + 1)', '--kind', 'abyss', '--steps', '2']);
    assert.equal(wrongKind.status, 2);
    assert.match(wrongKind.stderr, /diagram\/invalid-option/);
});

function tempDir(t: { after: (fn: () => void) => void }): string {
    const dir = mkdtempSync(path.join(tmpdir(), 'googology-trace-'));
    t.after(() => rmSync(dir, { recursive: true, force: true }));
    return dir;
}

test('the CLI saves schema-1 derivation records and replays the same step chain', (t) => {
    const dir = tempDir(t);
    const recordPath = path.join(dir, 'goodstein.json');
    const saved = run(['trace', 'goodstein:g[2](ω + 1)', '--max-steps', '2', '--out', recordPath]);
    assert.equal(saved.status, 0, saved.stderr);
    assert.match(saved.stdout, /wrote /);
    const record = JSON.parse(readFileSync(recordPath, 'utf8')) as {
        schema: number;
        system: string;
        ruleset: string;
        start: string;
        steps: Record<string, unknown>[];
        finished: boolean;
        reason: string;
    };
    assert.equal(record.schema, 1);
    assert.equal(record.system, 'goodstein');
    assert.equal(record.ruleset, 'goodstein@1');
    assert.equal(record.start, 'g[2](ω + 1)');
    assert.deepEqual(record.steps.map((step) => step.index), [1, 2]);
    for (const step of record.steps) {
        assert.equal(step.from !== undefined, true);
        assert.equal(step.result, step.text);
        assert.equal(step.rule, 'goodstein/step@1');
        assert.equal(step.status, 'expanded');
    }

    const direct = run(['--json', 'draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--steps', '2']);
    assert.equal(direct.status, 0, direct.stderr);
    const replay = run(['--json', 'draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--trace', recordPath]);
    assert.equal(replay.status, 0, replay.stderr);
    assert.deepEqual(JSON.parse(replay.stdout), JSON.parse(direct.stdout));

    const svgDirect = run(['draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--steps', '2']);
    const svgReplay = run(['draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--trace', recordPath]);
    assert.equal(svgDirect.status, 0, svgDirect.stderr);
    assert.equal(svgReplay.status, 0, svgReplay.stderr);
    assert.equal(svgReplay.stdout, svgDirect.stdout);

    const hydraRecordPath = path.join(dir, 'hydra.json');
    const hydraSaved = run(['trace', 'hydra:(()(()))', '--max-steps', '2', '--out', hydraRecordPath]);
    assert.equal(hydraSaved.status, 0, hydraSaved.stderr);
    const hydraReplay = run(['--json', 'draw', 'hydra:(()(()))', '--kind', 'expansion', '--trace', hydraRecordPath]);
    assert.equal(hydraReplay.status, 0, hydraReplay.stderr);
    const hydraSummary = JSON.parse(hydraReplay.stdout) as {
        mode?: string;
        nodes: number;
        edges: number;
        stop?: unknown;
        rules: { id: string }[];
    };
    assert.equal(hydraSummary.mode, 'steps');
    assert.equal(hydraSummary.nodes, 3);
    assert.equal(hydraSummary.edges, 2);
    assert.equal(hydraSummary.stop, undefined);
    assert.deepEqual(
        hydraSummary.rules.map((rule) => rule.id),
        ['hydra/syntax@1', 'hydra/step@1'],
    );
});

test('draw --trace renders recorded steps without rerunning the derivation and rejects tampering', (t) => {
    const dir = tempDir(t);
    const recordPath = path.join(dir, 'synthetic.json');
    const record = {
        schema: 1,
        system: 'goodstein',
        ruleset: 'goodstein@1',
        start: 'g[2](ω + 1)',
        steps: [
            {
                index: 1,
                text: 'g[99](7)',
                from: 'g[2](ω + 1)',
                result: 'g[99](7)',
                rule: 'goodstein/step@1',
                status: 'expanded',
            },
            {
                index: 2,
                text: 'g[100](6)',
                from: 'g[99](7)',
                result: 'g[100](6)',
                rule: 'goodstein/step@1',
                status: 'expanded',
            },
        ],
        finished: false,
        reason: 'step-limit',
    };
    writeFileSync(recordPath, JSON.stringify(record), 'utf8');
    const replay = run(['--json', 'draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--trace', recordPath]);
    assert.equal(replay.status, 0, replay.stderr);
    const summary = JSON.parse(replay.stdout) as {
        mode?: string;
        steps: { from: string; result?: string; rule?: string }[];
    };
    assert.equal(summary.mode, 'steps');
    assert.deepEqual(summary.steps.map((step) => step.result), ['g[99](7)', 'g[100](6)']);
    assert.equal(summary.steps[0]?.from, 'g[2](ω + 1)');
    assert.equal(summary.steps[0]?.rule, 'goodstein/step@1');

    const tampered: Array<[string, Record<string, unknown>]> = [
        ['wrong schema', { ...record, schema: 2 }],
        ['skipped index', { ...record, steps: [{ ...record.steps[1], index: 2 }] }],
        ['broken chain', { ...record, steps: [record.steps[0], { ...record.steps[1], from: 'g[98](7)' }] }],
        ['mismatched text', { ...record, steps: [{ ...record.steps[0], text: 'g[98](7)' }, record.steps[1]] }],
        ['wrong rule', { ...record, steps: [{ ...record.steps[0], rule: 'goodstein/fundamental-sequence@1' }, record.steps[1]] }],
        ['non-expanded status', { ...record, steps: [{ ...record.steps[0], status: 'not-applicable' }, record.steps[1]] }],
        ['wrong reason flag', { ...record, reason: 'finished' }],
    ];
    for (const [name, value] of tampered) {
        const tamperedPath = path.join(dir, `${name.replace(/ /g, '-')}.json`);
        writeFileSync(tamperedPath, JSON.stringify(value), 'utf8');
        const result = run(['draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--trace', tamperedPath]);
        assert.equal(result.status, 2, `${name}: ${result.stderr}`);
        assert.match(result.stderr, /diagram\/invalid-option/, name);
    }

    const wrongSystem = run(['draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--trace', recordPath, '--system', 'cnf']);
    assert.equal(wrongSystem.status, 2);
    assert.match(wrongSystem.stderr, /diagram\/invalid-option/);

    const wrongTerm = run(['draw', 'goodstein:g[3](ω)', '--kind', 'expansion', '--trace', recordPath]);
    assert.equal(wrongTerm.status, 2);
    assert.match(wrongTerm.stderr, /diagram\/invalid-option/);

    const wrongKind = run(['draw', 'goodstein:g[2](ω + 1)', '--kind', 'abyss', '--trace', recordPath]);
    assert.equal(wrongKind.status, 2);
    assert.match(wrongKind.stderr, /diagram\/invalid-option/);

    for (const args of [
        ['--steps', '1'],
        ['--record', recordPath],
        ['--mode', 'continuous'],
        ['--take', '1'],
        ['--index', '0'],
        ['--budget', '100'],
    ]) {
        const result = run(['draw', 'goodstein:g[2](ω + 1)', '--kind', 'expansion', '--trace', recordPath, ...args]);
        assert.equal(result.status, 2, args.join(' '));
        assert.match(result.stderr, /diagram\/invalid-option/, args.join(' '));
    }
});

test('the CLI converts, ranks, compares and evaluates canonical PrSS terms', () => {
    const converted = run(['--json', 'conv', 'prss:1,2,3', '--to', 'cnf']);
    assert.equal(converted.status, 0, converted.stderr);
    const conversion = JSON.parse(converted.stdout) as {
        status: string;
        term?: { system: string; text: string };
        bridge?: { id: string };
        bridges?: { id: string }[];
    };
    assert.equal(conversion.status, 'converted');
    assert.equal(conversion.term?.system, 'cnf');
    assert.equal(conversion.term?.text, 'ω^ω');
    assert.ok((conversion.bridges ?? []).some((bridge) => bridge.id === 'prss-to-cnf'));

    const reverse = run(['--json', 'conv', 'cnf:ω^ω + 1', '--to', 'prss']);
    assert.equal(reverse.status, 0, reverse.stderr);
    const reversed = JSON.parse(reverse.stdout) as { term?: { text: string } };
    assert.equal(reversed.term?.text, '1,2,3,1');

    const rank = run(['--json', 'rank', 'prss:1,2,3']);
    assert.equal(rank.status, 0, rank.stderr);
    const ranked = JSON.parse(rank.stdout) as { status: string; value?: string };
    assert.equal(ranked.status, 'exact');
    assert.equal(ranked.value, 'ω^ω');

    const compared = run(['--json', 'cmp', 'prss:1,2,3', 'cnf:ω^ω']);
    assert.equal(compared.status, 0, compared.stderr);
    const comparison = JSON.parse(compared.stdout) as { status: string; order?: string; comparedIn?: string };
    assert.equal(comparison.status, 'decided');
    assert.equal(comparison.order, 'equal');
    assert.equal(comparison.comparedIn, 'cnf');

    const growth = run(['--json', 'hardy', '--system', 'prss', '--index', '2', '1,2']);
    assert.equal(growth.status, 0, growth.stderr);
    const evaluated = JSON.parse(growth.stdout) as {
        status: string;
        ordinal?: string;
        bridges?: { id: string }[];
        rules?: { id: string }[];
    };
    assert.equal(evaluated.status, 'evaluated');
    assert.equal(evaluated.ordinal, 'ω');
    assert.ok((evaluated.bridges ?? []).some((bridge) => bridge.id === 'prss-to-cnf'));
    assert.ok((evaluated.rules ?? []).some((rule) => rule.id === 'bridge/prss-to-cnf@1'));

    const rejected = run(['--json', 'conv', 'prss:1,1,2', '--to', 'cnf']);
    assert.equal(rejected.status, 2);
    assert.match(rejected.stderr, /bridge\/out-of-domain/);
    assert.match(rejected.stderr, /canonical form is 1,2/);
});