import assert from 'node:assert/strict';
import test from 'node:test';

import { reduction } from '../src/diagram.js';
import { goodstein, hydra } from '../src/systems.js';

test('derivation traces preserve rules and feed step-mode Goodstein figures', () => {
    const trace = goodstein.parse('g[2](ω + 1)').sequence({ maxSteps: 2 });
    assert.equal(trace.ruleset, 'goodstein@1');
    assert.equal(trace.reason, 'step-limit');
    assert.deepEqual(
        trace.steps.map((step) => ({
            index: step.index,
            from: step.from,
            result: step.result,
            rule: step.rule,
            status: step.status,
        })),
        [
            {
                index: 1,
                from: 'g[2](ω + 1)',
                result: 'g[3](ω)',
                rule: 'goodstein/step@1',
                status: 'expanded',
            },
            {
                index: 2,
                from: 'g[3](ω)',
                result: 'g[4](3)',
                rule: 'goodstein/step@1',
                status: 'expanded',
            },
        ],
    );
    const figure = reduction(trace);
    assert.equal(figure.summary.kind, 'expansion');
    assert.equal(figure.summary.mode, 'steps');
    assert.equal(figure.summary.nodes, 3);
    assert.equal(figure.summary.edges, 2);
    assert.equal(figure.summary.stop, undefined);
    assert.deepEqual(
        figure.summary.rules.map((rule) => rule.id),
        ['goodstein/syntax@1', 'goodstein/step@1'],
    );
    assert.match(figure.svg, /#1/);
    assert.match(figure.svg, /#2/);
    assert.doesNotMatch(figure.svg, /\[1\]/);
    assert.doesNotMatch(figure.svg, /chain-2-stop/);
});

test('a step-limited derivation has no terminal stop marker', () => {
    const trace = goodstein.parse('g[2](ω + 1)').sequence({ maxSteps: 1 });
    assert.equal(trace.reason, 'step-limit');
    assert.equal(trace.finished, false);
    const figure = reduction(trace);
    assert.equal(figure.summary.mode, 'steps');
    assert.equal(figure.summary.nodes, 2);
    assert.equal(figure.summary.edges, 1);
    assert.equal(figure.summary.stop, undefined);
    assert.match(figure.svg, /#1/);
    assert.doesNotMatch(figure.svg, /chain-1-stop/);
});

test('hydra chops and fundamental sequences keep distinct modes and rules', () => {
    const battle = hydra.parse('(()(()))').battle({ maxSteps: 2 });
    assert.equal(battle.ruleset, 'hydra@1');
    assert.equal(battle.steps[0]?.rule, 'hydra/step@1');
    const chopped = reduction(battle);
    assert.equal(chopped.summary.mode, 'steps');
    assert.deepEqual(
        chopped.summary.rules.map((rule) => rule.id),
        ['hydra/syntax@1', 'hydra/step@1'],
    );
    assert.match(chopped.svg, /#1/);

    const continuous = reduction(hydra.parse('(()(()))').fundamentalSequence().reduction({ take: 2 }));
    assert.equal(continuous.summary.mode, 'continuous');
    assert.deepEqual(
        continuous.summary.rules.map((rule) => rule.id),
        ['hydra/syntax@1', 'hydra/fundamental-sequence@1'],
    );
    assert.match(continuous.svg, /\[0\]/);
});

test('an empty derivation trace is rejected instead of drawing a fake chain', () => {
    assert.throws(
        () =>
            reduction({
                system: 'goodstein',
                ruleset: 'goodstein@1',
                start: 'g[2](0)',
                steps: [],
                finished: true,
                reason: 'finished',
            }),
        (error: { code?: string }) => error.code === 'diagram/invalid-option',
    );
});