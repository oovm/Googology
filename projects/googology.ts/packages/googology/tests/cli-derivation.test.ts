import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync } from 'node:fs';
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