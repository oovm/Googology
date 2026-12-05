import assert from 'node:assert/strict';
import test from 'node:test';

import { Gog, GogError, parseOperand } from '../src/index.js';
import { nativeBinding } from '../src/native.js';

test('operand parsing requires or supplies a system', () => {
    assert.deepEqual(parseOperand('cnf:ω^2 + 1'), { system: 'cnf', term: 'ω^2 + 1' });
    assert.deepEqual(parseOperand('5', 'nat'), { system: 'nat', term: '5' });
    assert.throws(
        () => parseOperand('5'),
        (error: unknown) => error instanceof GogError && error.code === 'input/system-required',
    );
    assert.throws(
        () => parseOperand('foo:5'),
        (error: unknown) => error instanceof GogError && error.code === 'system/unknown',
    );
});

test('native observations keep the outcome kinds separate', { skip: nativeBinding() === undefined }, () => {
    const gog = new Gog();

    const comparison = gog.compare('nat:5', 'cnf:ω');
    assert.equal(comparison.status, 'decided');
    assert.equal(comparison.relation, 'lt');
    assert.equal(comparison.compared_in, 'cnf');

    const fs = gog.fs('cnf:ω^2', { index: 2 });
    assert.equal(fs.status, 'expanded');
    assert.equal(fs.result, 'ω·3');

    const successor = gog.fs('cnf:ω^2 + 1', { index: 0 });
    assert.equal(successor.status, 'not-applicable');

    const exhausted = gog.fs('cnf:ω^ω', { index: 0, budget: 0 });
    assert.equal(exhausted.status, 'budget-exhausted');

    const undecided = gog.compare('bms:(0)(1)', 'cnf:ω');
    assert.equal(undecided.status, 'undecided');
    assert.equal(undecided.reason?.code, 'bridge/unregistered');
});
