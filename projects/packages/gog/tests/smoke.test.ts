import assert from 'node:assert/strict';
import test from 'node:test';

import * as api from '../src/index.js';
import { bms, cnf, compare, isGoogologyError, nat } from '../src/index.js';
import { expansion, mountain, reduction } from '../src/diagram.js';
import { nativeBinding } from '../src/native.js';
import { parseOperand } from '../src/operand.js';
import type { BmsTerm, CnfTerm } from '../src/index.js';

const needsNative = { skip: nativeBinding() === undefined };

test('operand parsing requires or supplies a system', () => {
    assert.deepEqual(parseOperand('cnf:ω^2 + 1'), { system: 'cnf', term: 'ω^2 + 1' });
    assert.deepEqual(parseOperand('5', 'nat'), { system: 'nat', term: '5' });
    assert.throws(
        () => parseOperand('5'),
        (error: unknown) => error instanceof api.GoogologyError && error.code === 'input/system-required',
    );
    assert.throws(
        () => parseOperand('foo:5'),
        (error: unknown) => error instanceof api.GoogologyError && error.code === 'system/unknown',
    );
});

test('the author surface exposes no service object', () => {
    assert.equal('Googology' in api, false);
    assert.equal('rank' in api, false);
    assert.equal('convert' in api, false);
});

test('parse returns narrowed immutable terms', needsNative, () => {
    const omega = cnf.parse('ω^2 + 3');
    assert.equal(omega.system, 'cnf');
    assert.equal(omega.ruleset, 'cnf@1');
    assert.equal(omega.text, 'ω^2 + 3');
    assert.equal(omega.toString(), 'ω^2 + 3');
    assert.deepEqual(omega.toJSON(), { system: 'cnf', ruleset: 'cnf@1', text: 'ω^2 + 3' });
    assert.ok(Object.isFrozen(omega));

    const integer = nat.parse('42');
    assert.equal(integer.ruleset, 'nat@1');
    assert.equal(integer.toString(), '42');

    const matrix = bms.parse('(0)(1)');
    assert.equal(matrix.ruleset, 'bms@1');

    assert.throws(
        () => cnf.parse('ω +'),
        (error: unknown) => isGoogologyError(error) && error.code === 'cnf/invalid-term',
    );
});

test('tryParse narrows instead of throwing', needsNative, () => {
    const ok = cnf.tryParse('ω');
    assert.equal(ok.ok, true);
    if (ok.ok) {
        assert.equal(ok.value.toString(), 'ω');
    }

    const bad = cnf.tryParse('+');
    assert.equal(bad.ok, false);
    if (!bad.ok) {
        assert.equal(bad.error.code, 'cnf/invalid-term');
    }
});

test('an explicit version must match the installed build', needsNative, () => {
    assert.throws(
        () => cnf.parse('ω', { version: '2' }),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'rule/unavailable' &&
            error.params.expected === '2' &&
            error.params.actual === '1',
    );
    assert.equal(cnf.parse('ω', { version: '1' }).ruleset, 'cnf@1');
});

test('same-system comparison stays inside its terms', needsNative, () => {
    const a = cnf.parse('ω^2 + 3');
    const b = cnf.parse('ω^3');
    assert.equal(cnf.compare(a, b), 'less');
    assert.equal(cnf.compare(b, a), 'greater');
    assert.equal(cnf.compare(a, cnf.parse('ω^2 + 3')), 'equal');
    assert.equal(nat.compare(nat.parse('5'), nat.parse('100')), 'less');

    const matrix = bms.parse('(0)(1)');
    assert.throws(
        () => {
            // @ts-expect-error — a BmsTerm is not a CnfTerm.
            cnf.compare(a, matrix);
        },
        (error: unknown) => isGoogologyError(error) && error.code === 'input/out-of-domain',
    );
});

test('a stale ruleset must be re-parsed before comparison', needsNative, () => {
    const stale = new api.CnfTerm('cnf@2', 'ω');
    assert.throws(
        () => cnf.compare(stale, cnf.parse('ω')),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'rule/unavailable' &&
            error.params.expected === 'cnf@1' &&
            error.params.actual === 'cnf@2',
    );
});

test('generic compare decides only where a rule applies', needsNative, () => {
    const five = nat.parse('5');
    const omega = cnf.parse('ω');
    const bridged = compare(five, omega);
    assert.equal(bridged.status, 'decided');
    assert.equal(bridged.order, 'less');
    assert.equal(bridged.kind, 'ordinal-order');
    assert.equal(bridged.comparedIn, 'cnf');
    assert.equal(bridged.reasoning, undefined);

    const detailed = compare(five, omega, { details: true });
    assert.ok((detailed.reasoning?.length ?? 0) > 0);

    const unbridged = compare(bms.parse('(0)(1)'), omega);
    assert.equal(unbridged.status, 'undetermined');
    assert.equal(unbridged.reason?.code, 'bridge/unregistered');

    const growth = compare(omega, cnf.parse('ω^2'), { kind: 'growth-strength' });
    assert.equal(growth.status, 'undetermined');
    assert.equal(growth.reason?.code, 'rule/unavailable');

    const starved = compare(five, omega, { budget: 0 });
    assert.equal(starved.status, 'budget_exhausted');
});

test('a fundamental sequence is sampled synchronously', needsNative, () => {
    const term = cnf.parse('ω^2');
    const sequence = term.fundamentalSequence();

    assert.equal(sequence.at(2n).toString(), 'ω·3');
    assert.equal(sequence.at(5n).toString(), 'ω·6');

    const samples = sequence.take(4);
    assert.deepEqual(
        samples.map(String),
        ['ω', 'ω·2', 'ω·3', 'ω·4'],
    );

    const iterated: CnfTerm[] = [];
    for (const sample of sequence) {
        iterated.push(sample);
        if (iterated.length === 3) {
            break;
        }
    }
    assert.deepEqual(
        iterated.map(String),
        ['ω', 'ω·2', 'ω·3'],
    );
});

test('sequence stops are typed errors, not silent ends', needsNative, () => {
    const successor = cnf.parse('ω^2 + 1').fundamentalSequence();
    assert.throws(
        () => successor.at(0n),
        (error: unknown) => isGoogologyError(error) && error.code === 'rule/not-applicable',
    );
    assert.throws(
        () => successor.take(1),
        (error: unknown) => isGoogologyError(error) && error.code === 'rule/not-applicable',
    );

    const starved = cnf.parse('ω^ω').fundamentalSequence({ budget: 0 });
    assert.throws(
        () => starved.at(0n),
        (error: unknown) => isGoogologyError(error) && error.code === 'budget/exhausted',
    );
    assert.throws(
        () => starved.take(1),
        (error: unknown) => isGoogologyError(error) && error.code === 'budget/exhausted',
    );
});

test('reduction records already-computed steps', needsNative, () => {
    const trace = cnf.parse('ω^2').reduction({ take: 4 });
    assert.equal(trace.system, 'cnf');
    assert.deepEqual(
        trace.steps.map((step) => step.result),
        ['ω', '1', undefined],
    );
    assert.equal(trace.steps[2]?.status, 'not-applicable');
    assert.equal([...trace].length, 3);
});

test('the mountain figure draws a bms matrix', needsNative, () => {
    const ridge = mountain(bms.parse('(0)(1)(2)(1)'));
    assert.deepEqual(ridge.summary.parents, [null, 0, 1, 0]);
    assert.deepEqual(ridge.summary.levels, [0, 1, 2, 1]);
    assert.equal(ridge.summary.ruleset, 'bms@1');
    assert.equal(ridge.summary.nodes, 4);
    assert.equal(ridge.summary.edges, 3);
    assert.equal(ridge.summary.stop, undefined);
    assert.ok(ridge.toSvg().includes('column-3'));

    assert.throws(
        () => mountain(cnf.parse('ω^2') as unknown as BmsTerm),
        (error: unknown) => isGoogologyError(error) && error.code === 'diagram/unsupported',
    );
});

test('expansion draws supplied samples without re-expanding', needsNative, () => {
    const samples = cnf.parse('ω^2').fundamentalSequence().take(4);
    const figure = expansion(samples);
    assert.equal(figure.summary.mode, 'fundamental-sequence');
    assert.deepEqual(
        figure.summary.steps?.map((step) => step.result),
        ['ω', 'ω·2', 'ω·3', 'ω·4'],
    );
    assert.equal(figure.summary.drawn.count, 4);
    assert.ok(figure.toSvg().startsWith('<svg'));

    assert.throws(
        () => expansion([]),
        (error: unknown) => isGoogologyError(error) && error.code === 'diagram/invalid-option',
    );
});

test('reduction draws recorded steps and stop markers', needsNative, () => {
    const trace = cnf.parse('ω^2').reduction({ take: 4 });
    const figure = reduction(trace);
    assert.equal(figure.summary.mode, 'continuous');
    assert.equal(figure.summary.steps?.[0]?.result, 'ω');
    assert.equal(figure.summary.steps?.[1]?.result, '1');
    assert.equal(figure.summary.steps?.[2]?.status, 'not-applicable');
    assert.equal(figure.summary.stop?.code, 'rule/not-applicable');

    const filtered = { ...trace, steps: trace.steps.slice(0, 2) };
    const short = reduction(filtered);
    assert.equal(short.summary.steps?.length, 2);
    assert.equal(short.summary.stop, undefined);
});
