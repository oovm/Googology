import assert from 'node:assert/strict';
import test from 'node:test';

import * as notation from '../src/notation.js';
import * as operations from '../src/operations.js';
import { nativeBinding } from '../src/native.js';

const needsNative = { skip: nativeBinding() === undefined };

test('notation alone yields executable terms with methods', needsNative, () => {
    const a = notation.cnf.parse('ω');
    const b = notation.bocf.parse('ψ_0(1)');

    const order = a.compare(b);
    assert.equal(order.status, 'decided');
    assert.equal(order.order, 'equal');
    assert.equal(order.kind, 'ordinal-order');

    const rank = a.rank();
    assert.equal(rank.status, 'exact');
    if (rank.status === 'exact') {
        assert.equal(rank.scale, 'cnf');
        assert.equal(rank.term.toString(), 'ω');
    }

    const converted = a.convert('bocf');
    assert.equal(converted.status, 'converted');
    if (converted.status === 'converted') {
        assert.equal(converted.term.system, 'bocf');
        assert.equal(converted.relation, 'ordinal');
        const back = converted.term.compare(b);
        assert.equal(back.status, 'decided');
        if (back.status === 'decided') {
            assert.equal(back.order, 'equal');
        }
    }

    const sequence = notation.cnf.parse('ω^2').fundamentalSequence();
    assert.deepEqual(
        sequence.take(3).map((term) => term.text),
        ['ω', 'ω·2', 'ω·3'],
    );
});

test('operations decide only where a rule applies', needsNative, () => {
    const a = notation.cnf.parse('ω');
    const b = notation.bocf.parse('ψ_0(1)');

    assert.equal(operations.compare(a, b).status, 'decided');
    const rank = operations.rank(a);
    assert.equal(rank.status, 'exact');
    if (rank.status === 'exact') {
        assert.equal(rank.value, 'ω');
    }

    const run = operations.run(notation.cnf.parse('ω^2'), { op: 'fs', indices: [0n, 1n, 2n] });
    assert.equal(run.status, 'not-applicable');
    assert.equal(run.advanced, 2);
    assert.equal(run.offset, 2);
    assert.equal(run.ruleset, 'cnf@1');
    assert.deepEqual(run.plan, { op: 'fs', indices: [0n, 1n, 2n] });
    assert.equal(run.current.toString(), '2');

    const rest = operations.run(run.current as notation.CnfTerm, { op: 'fs', indices: [] });
    assert.equal(rest.status, 'completed');

    assert.throws(
        () => operations.compare(a, 'ω' as unknown as notation.AnyTerm),
        (error: unknown) => error instanceof notation.GoogologyError && error.code === 'input/out-of-domain',
    );
});

test('a bounded growth evaluation resumes to the same value', needsNative, () => {
    const omega = notation.bocf.parse('ψ_0(1)');
    const direct = operations.hardy(omega, 2n);
    assert.equal(direct.status, 'evaluated');
    assert.equal(direct.value, 5n);

    let report = operations.hardy(omega, 2n, { steps: 1 });
    assert.equal(report.status, 'running');
    assert.ok(report.state !== undefined);
    let state = report.state;
    let attempts = 0;
    while (report.status === 'running' && state !== undefined) {
        report = operations.resumeGrowth(state, { steps: 1 });
        if (report.state !== undefined) {
            state = report.state;
        }
        attempts += 1;
        assert.ok(attempts < 10_000, 'the resumable evaluation did not finish');
    }
    assert.equal(report.status, 'evaluated');
    assert.equal(report.value, 5n);

    const stopped = operations.hardy(omega, 2n, { budget: 0 });
    assert.equal(stopped.status, 'budget_exhausted');
    assert.ok(stopped.state !== undefined);
});

test('the two public entries stay separate', () => {
    // @ts-expect-error operations does not export a notation reader
    operations.cnf;
    // @ts-expect-error notation does not export a driving entry
    notation.run;
    // @ts-expect-error notation does not export the rule registry
    notation.rules;
});

test('a comparison result narrows before its order is read', needsNative, () => {
    const result = operations.compare(notation.cnf.parse('ω'), notation.bocf.parse('ψ_0(1)'));
    // @ts-expect-error decide the comparison before reading an order
    result.order;
    if (result.status === 'decided') {
        assert.equal(result.order, 'equal');
        // @ts-expect-error a decided comparison carries no reason
        result.reason;
    } else {
        assert.equal(typeof result.reason.code, 'string');
    }
});

test('the 0-Y reader narrows its own term type', needsNative, () => {
    const word = notation.zeroY.parse('1,3,5');
    assert.equal(word.system, '0-y');
    assert.equal(word.fundamentalSequence().at(1n).text, '1,3,4,6');

    // @ts-expect-error a 0-Y reader does not accept a Cantor normal form
    assert.throws(() => notation.zeroY.compare(word, notation.cnf.parse('ω')));
    // @ts-expect-error a 0-Y term has no step action
    assert.equal(word.step, undefined);

    const compared = operations.compare(word, notation.zeroY.parse('1,2'));
    assert.equal(compared.status, 'decided');
    assert.equal(compared.kind, 'notation-order');
    assert.equal(compared.status === 'decided' ? compared.order : undefined, 'greater');
});
