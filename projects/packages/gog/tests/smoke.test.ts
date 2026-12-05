import assert from 'node:assert/strict';
import test from 'node:test';

import { Googology, GoogologyError, isGoogologyError } from '../src/index.js';
import { nativeBinding } from '../src/native.js';
import { parseOperand } from '../src/operand.js';
import type { SequenceItem } from '../src/types.js';

test('operand parsing requires or supplies a system', () => {
    assert.deepEqual(parseOperand('cnf:ω^2 + 1'), { system: 'cnf', term: 'ω^2 + 1' });
    assert.deepEqual(parseOperand('5', 'nat'), { system: 'nat', term: '5' });
    assert.throws(
        () => parseOperand('5'),
        (error: unknown) => error instanceof GoogologyError && error.code === 'input/system-required',
    );
    assert.throws(
        () => parseOperand('foo:5'),
        (error: unknown) => error instanceof GoogologyError && error.code === 'system/unknown',
    );
});

test('the session rejects unknown and disabled systems without the native addon', async () => {
    assert.throws(
        () => new Googology({ systems: ['nope' as 'nat'] }),
        (error: unknown) => error instanceof GoogologyError && error.code === 'system/unknown',
    );

    const cnfOnly = new Googology({ systems: ['cnf'] });
    await assert.rejects(
        cnfOnly.parse('5', { system: 'nat' }),
        (error: unknown) => error instanceof GoogologyError && error.code === 'system/disabled',
    );
});

test('native operations keep the outcome kinds separate', { skip: nativeBinding() === undefined }, async () => {
    const gog = new Googology();

    const five = await gog.parse('5', { system: 'nat' });
    assert.equal(five.system, 'nat');
    assert.equal(five.ruleset, 'nat@1');
    assert.equal(five.text, '5');

    const omega = await gog.parse('ω', { system: 'cnf' });
    const comparison = await gog.compare(five, omega);
    assert.equal(comparison.status, 'decided');
    assert.equal(comparison.order, 'less');
    assert.equal(comparison.comparedIn, 'cnf');
    assert.equal(comparison.reasoning, undefined);

    const detailed = await gog.compare(five, omega, { details: true });
    assert.ok((detailed.reasoning?.length ?? 0) > 0);

    const omegaSquared = await gog.parse('ω^2', { system: 'cnf' });
    const step = await gog.fundamentalTerm(omegaSquared, 2n);
    assert.equal(step.status, 'decided');
    assert.equal(step.term?.text, 'ω·3');
    assert.equal(step.index, 2n);

    const samples: SequenceItem[] = [];
    for await (const sample of gog.fundamentalSequence(omegaSquared, { take: 3 })) {
        samples.push(sample);
    }
    assert.deepEqual(
        samples.map((sample) => sample.index),
        [0n, 1n, 2n],
    );
    assert.equal(samples[2]?.term.text, 'ω·3');

    const successor = await gog.parse('ω^2 + 1', { system: 'cnf' });
    const notApplicable = await gog.fundamentalTerm(successor, 0n);
    assert.equal(notApplicable.status, 'undetermined');
    assert.equal(notApplicable.reason?.code, 'rule/not-applicable');
    await assert.rejects(
        async () => {
            for await (const _sample of gog.fundamentalSequence(successor)) {
                // The first sample must throw instead of ending silently.
            }
        },
        (error: unknown) => isGoogologyError(error) && error.code === 'rule/not-applicable',
    );

    const omegaOmega = await gog.parse('ω^ω', { system: 'cnf' });
    const exhausted = await gog.fundamentalTerm(omegaOmega, 0n, { budget: 0 });
    assert.equal(exhausted.status, 'budget_exhausted');
    await assert.rejects(
        async () => {
            for await (const _sample of gog.fundamentalSequence(omegaOmega, { budget: 0 })) {
                // The stream must throw on budget exhaustion.
            }
        },
        (error: unknown) => isGoogologyError(error) && error.code === 'budget/exhausted',
    );

    const bms = await gog.parse('(0)(1)', { system: 'bms' });
    const undetermined = await gog.compare(bms, omega);
    assert.equal(undetermined.status, 'undetermined');
    assert.equal(undetermined.reason?.code, 'bridge/unregistered');

    const rank = await gog.rank(omegaSquared);
    assert.equal(rank.status, 'exact');
    assert.equal(rank.value, 'ω^2');

    const growth = await gog.rank(omegaSquared, { scale: 'fast-growing' });
    assert.equal(growth.status, 'undetermined');
    assert.equal(growth.reason?.code, 'rule/unavailable');

    const converted = await gog.convert(five, { to: 'cnf' });
    assert.equal(converted.status, 'converted');
    assert.equal(converted.term?.text, '5');

    const disabled = new Googology({ systems: ['cnf'] });
    await assert.rejects(
        disabled.parse('5', { system: 'nat' }),
        (error: unknown) => isGoogologyError(error) && error.code === 'system/disabled',
    );

    const pinned = new Googology({ rulesets: { cnf: '2' } });
    await assert.rejects(
        pinned.parse('ω', { system: 'cnf' }),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'rule/unavailable' &&
            error.params.expected === '2' &&
            error.params.actual === '1',
    );
});

test('diagrams pair SVG with a rule-backed summary', { skip: nativeBinding() === undefined }, async () => {
    const gog = new Googology();

    const matrix = await gog.parse('(0)(1)(2)(1)', { system: 'bms' });
    const mountain = await gog.diagram(matrix, { kind: 'mountain' });
    assert.deepEqual(mountain.summary.parents, [null, 0, 1, 0]);
    assert.deepEqual(mountain.summary.levels, [0, 1, 2, 1]);
    assert.equal(mountain.summary.ruleset, 'bms@1');
    assert.equal(mountain.summary.nodes, 4);
    assert.equal(mountain.summary.edges, 3);
    assert.equal(mountain.summary.stop, undefined);
    assert.ok(mountain.svg.includes('column-3'));

    await assert.rejects(
        gog.diagram(await gog.parse('ω^2', { system: 'cnf' }), { kind: 'mountain' }),
        (error: unknown) => isGoogologyError(error) && error.code === 'diagram/unsupported',
    );

    const omegaSquared = await gog.parse('ω^2', { system: 'cnf' });
    const samples = await gog.diagram(omegaSquared, { kind: 'expansion', take: 4 });
    assert.equal(samples.summary.mode, 'fundamental-sequence');
    assert.deepEqual(
        samples.summary.steps?.map((step) => step.result),
        ['ω', 'ω·2', 'ω·3', 'ω·4'],
    );
    assert.equal(samples.summary.drawn.count, 4);

    const chain = await gog.diagram(omegaSquared, { kind: 'expansion', mode: 'continuous', take: 4 });
    assert.equal(chain.summary.steps?.[0]?.result, 'ω');
    assert.equal(chain.summary.steps?.[1]?.result, '1');
    assert.equal(chain.summary.steps?.[2]?.status, 'not-applicable');
    assert.equal(chain.summary.stop?.code, 'rule/not-applicable');

    await assert.rejects(
        gog.diagram(omegaSquared, { kind: 'expansion', take: 0 }),
        (error: unknown) => isGoogologyError(error) && error.code === 'diagram/invalid-option',
    );
});
