import assert from 'node:assert/strict';
import test from 'node:test';

import { reduction } from '../src/diagram.js';
import { parseDerivationTraceRecord, toDerivationTraceRecord } from '../src/operations.js';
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

test('derivation records round-trip with schema 1 and render from the saved record', () => {
    const trace = goodstein.parse('g[2](ω + 1)').sequence({ maxSteps: 2 });
    const record = toDerivationTraceRecord(trace);
    assert.equal(record.schema, 1);
    assert.deepEqual(parseDerivationTraceRecord(JSON.parse(JSON.stringify(record))), record);
    assert.deepEqual(record.steps, trace.steps);
    const figure = reduction(record);
    assert.equal(figure.summary.mode, 'steps');
    assert.match(figure.svg, /#1/);
    assert.match(figure.svg, /#2/);
});

test('derivation record validation rejects malformed or tampered chains', () => {
    const trace = goodstein.parse('g[2](ω + 1)').sequence({ maxSteps: 2 });
    const record = toDerivationTraceRecord(trace);
    const clone = () => JSON.parse(JSON.stringify(record)) as Record<string, any>;

    const cases: Array<[string, Record<string, any>]> = [
        ['missing schema', (() => { const c = clone(); delete c.schema; return c; })()],
        ['wrong schema', { ...clone(), schema: 2 }],
        ['wrong system', { ...clone(), system: 'cnf' }],
        ['wrong ruleset', { ...clone(), ruleset: 'goodstein@2' }],
        ['wrong reason flag', { ...clone(), reason: 'finished' }],
        ['empty steps', { ...clone(), steps: [] }],
        ['skipped index', { ...clone(), steps: [{ ...clone().steps[1], index: 2 }] }],
        ['broken chain', { ...clone(), steps: [{ ...clone().steps[0] }, { ...clone().steps[1], from: 'g[99](ω)' }] }],
        ['mismatched text', { ...clone(), steps: [{ ...clone().steps[0], text: 'g[4](ω)' }, clone().steps[1]] }],
        ['wrong rule', { ...clone(), steps: [{ ...clone().steps[0], rule: 'goodstein/fundamental-sequence@1' }, clone().steps[1]] }],
        ['non-expanded status', { ...clone(), steps: [{ ...clone().steps[0], status: 'not-applicable' }, clone().steps[1]] }],
    ];
    for (const [name, value] of cases) {
        assert.throws(
            () => parseDerivationTraceRecord(value),
            (error: { code?: string }) => error.code === 'diagram/invalid-option',
            name,
        );
    }
    assert.throws(
        () => reduction({ ...record, steps: [{ ...record.steps[0], from: 'g[99](ω)' }, record.steps[1]] }),
        (error: { code?: string }) => error.code === 'diagram/invalid-option',
    );
});