import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import test from 'node:test';

import * as notation from '../src/notation.js';
import * as operations from '../src/operations.js';
import { bms, bocf, cnf, isGoogologyError, nat, veblen } from '../src/notation.js';
import { compare } from '../src/operations.js';
import { abyss, expansion, reduction } from '../src/diagram.js';
import { nativeBinding } from '../src/native.js';
import { parseOperand } from '../src/operand.js';
import { convert } from '../src/service.js';
import type { BmsTerm, CnfTerm } from '../src/notation.js';

const api = { ...notation, ...operations };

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

test('the package root exposes no flattened surface', async () => {
    const root: Record<string, unknown> = await import('../src/index.js');
    assert.equal('Googology' in root, false);
    assert.equal('rank' in root, false);
    assert.equal('convert' in root, false);
    assert.equal('cnf' in root, false);
    assert.equal('compare' in root, false);
    assert.equal(typeof root.version, 'function');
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

    const epsilon = veblen.parse('φ(0,φ(1,0))');
    assert.equal(epsilon.system, 'veblen');
    assert.equal(epsilon.ruleset, 'veblen@1');
    assert.equal(epsilon.toString(), 'φ_1(0)');

    assert.throws(
        () => cnf.parse('ω +'),
        (error: unknown) => isGoogologyError(error) && error.code === 'cnf/invalid-term',
    );
});

test('an out-of-domain matrix carries its structured reason', needsNative, () => {
    assert.throws(
        () => bms.parse('(0)(1)(3)'),
        (error: unknown) =>
            isGoogologyError(error) && error.code === 'bms/out-of-domain' && error.params.reason === 'non-standard',
    );
});

test('a typed BMS failure carries its code and structured parameters', needsNative, () => {
    const tall = `(0${',0'.repeat(16)})`;
    assert.throws(
        () => bms.parse(tall),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'bms/unsupported-height' &&
            error.params.actual === 17 &&
            Array.isArray(error.params.supported) &&
            error.params.supported[0] === 1,
    );
});

test('a typed PSS failure carries its code and structured parameters', needsNative, () => {
    assert.throws(
        () => api.pss.parse('(0,0)(2,0)'),
        (error: unknown) => {
            if (!isGoogologyError(error) || error.code !== 'pss/out-of-domain') {
                return false;
            }
            const reason = error.params.reason as Record<string, Record<string, unknown>> | undefined;
            return reason?.['row-zero-step']?.column === 1 && reason['row-zero-step'].found === 2;
        },
    );
    assert.throws(
        () => api.pss.parse('(0,0,0)'),
        (error: unknown) => isGoogologyError(error) && error.code === 'pss/invalid-term' && error.params.found === 3,
    );
    assert.throws(
        () => api.pss.parse('(0,0)(1,4294967296)'),
        (error: unknown) =>
            isGoogologyError(error) && error.code === 'pss/value-out-of-range' && error.params.entry === '4294967296',
    );
});

test('a typed finite-integer failure carries its code and structured parameters', needsNative, () => {
    assert.throws(
        () => nat.parse('1.5'),
        (error: unknown) => isGoogologyError(error) && error.code === 'nat/invalid-integer' && error.params.text === '1.5',
    );
});

test('a typed bridge failure carries its code and structured parameters', needsNative, () => {
    assert.throws(
        () => convert({ system: 'cnf', term: 'ω + 1' }, 'nat'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'bridge/out-of-domain' &&
            typeof error.params.reason === 'string' &&
            typeof error.params.term === 'string',
    );
});

test('a typed diagram failure carries its code and structured parameters', needsNative, () => {
    const one = nat.parse('1');
    assert.throws(
        () => expansion([one], one),
        (error: unknown) =>
            isGoogologyError(error) && error.code === 'diagram/unsupported' && error.params.system === 'nat',
    );
});

test('a typed Cantor failure carries its code and structured parameters', needsNative, () => {
    assert.throws(
        () => cnf.parse('ω +'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'cnf/invalid-term' &&
            error.params.expected === 'a term' &&
            error.params.position === 3 &&
            error.params.found === null,
    );
    assert.throws(
        () => cnf.parse('ω + 1)'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'cnf/invalid-term' &&
            error.params.expected === 'end of input' &&
            error.params.position === 6 &&
            error.params.found === ')',
    );
    assert.throws(
        () => cnf.parse('ω*18446744073709551616'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'cnf/coefficient-overflow' &&
            error.params.coefficient === '18446744073709551616',
    );
});

test('a typed hydra failure carries its code and structured parameters', needsNative, () => {
    assert.throws(
        () => api.hydra.parse('(x)'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'hydra/invalid-term' &&
            error.params.expected === '`(` or `)`' &&
            error.params.position === 2 &&
            error.params.found === 'x',
    );
});

test('a typed Goodstein failure carries its code and structured parameters', needsNative, () => {
    assert.throws(
        () => api.goodstein.parse('g[3](ω·3)'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'goodstein/invalid-term' &&
            error.params.base === 3 &&
            error.params.coefficient === 3,
    );
    assert.throws(
        () => api.goodstein.parse('g[1](ω)'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'goodstein/invalid-term' &&
            error.params.base === 1 &&
            error.params.min === 2 &&
            error.params.max === 1_000_000,
    );
});

test('the BMS capability declares its partial ordinal value', needsNative, () => {
    const info = api.systems().find((system) => system.id === 'bms');
    assert.ok(info);
    assert.equal(info.ordinalValue, 'partial');
    assert.ok(info.operations.includes('rank'));
    const ids = info.rules.map((rule) => rule.id);
    assert.ok(ids.includes('bms/ordinal-value@1'));
    assert.ok(ids.includes('bms/ordinal-value@2'));
});

test('a typed Veblen failure carries its code and structured parameters', needsNative, () => {
    assert.throws(
        () => veblen.parse('φ(0,0) x'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'veblen/invalid-term' &&
            error.params.expected === '`+` or the end of the term' &&
            error.params.position === 8 &&
            error.params.found === 'x',
    );
});

test('a typed Buchholz failure carries its code and structured parameters', needsNative, () => {
    assert.throws(
        () => api.bocf.parse('ψ_0(0'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'bocf/invalid-term' &&
            error.params.expected === '`)`' &&
            error.params.position === 5 &&
            error.params.found === null,
    );
    assert.throws(
        () => api.bocf.parse('ψ_0(ψ_0(ψ_1(0)))'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'bocf/non-standard-term' &&
            typeof error.params.term === 'string',
    );
});

test('a typed Madore failure carries its code and structured parameters', needsNative, () => {
    assert.throws(
        () => api.mocf.parse('ω^(Ω+Ω)'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'mocf/non-standard-term' &&
            error.params.term === 'ω^(Ω + Ω)',
    );
    assert.throws(
        () => api.mocf.parse('Ω^ω'),
        (error: unknown) => isGoogologyError(error) && error.code === 'mocf/out-of-domain',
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

    assert.equal(veblen.compare(veblen.parse('ω'), veblen.parse('φ(1,0)')), 'less');
});

test('buchholz terms parse, compare and expand below epsilon-zero', needsNative, () => {
    const epsilonZero = api.bocf.parse('psi_0(psi_1(0))');
    assert.equal(epsilonZero.system, 'bocf');
    assert.equal(epsilonZero.ruleset, 'bocf@1');
    assert.equal(epsilonZero.text, 'ψ_0(ψ_1(0))');
    assert.equal(epsilonZero.toTex(), '\\psi_{0}(\\psi_{1}(0))');

    assert.equal(api.bocf.compare(epsilonZero, api.bocf.parse('ψ_0(ψ_1(0)+1)')), 'less');
    assert.equal(api.bocf.compare(epsilonZero, api.bocf.parse('ψ_1(0)')), 'less');
    assert.equal(api.bocf.compare(epsilonZero, api.bocf.parse('Omega')), 'less');

    assert.equal(api.bocf.parse('ψ_0(2)').fundamentalSequence().at(2n).toString(), 'ψ_0(1) + ψ_0(1)');
    assert.equal(api.bocf.parse('ψ_0(ψ_0(1))').fundamentalSequence().at(2n).toString(), 'ψ_0(2)');
    assert.equal(epsilonZero.fundamentalSequence().at(0n).toString(), 'ψ_0(1)');
    assert.equal(epsilonZero.fundamentalSequence().at(2n).toString(), 'ψ_0(ψ_0(ψ_0(1)))');
    assert.throws(
        () => api.bocf.parse('ψ_1(0)').fundamentalSequence().at(0n),
        (error: unknown) => isGoogologyError(error) && error.code === 'rule/not-applicable',
    );

    const cross = compare(cnf.parse('ω^2'), api.bocf.parse('ψ_0(2)'));
    assert.equal(cross.status, 'decided');
    assert.equal(cross.order, 'equal');
    assert.equal(cross.bridge?.id, 'cnf-to-bocf');

    const rejected = api.bocf.tryParse('ψ_0(ψ_0(ψ_1(0)))');
    assert.equal(rejected.ok, false);
    if (!rejected.ok) {
        assert.equal(rejected.error.code, 'bocf/non-standard-term');
    }
    assert.equal(api.bocf.parse('Ω_2').text, 'ψ_2(0)');
    assert.equal(api.bocf.compare(api.bocf.parse('Ω'), api.bocf.parse('Ω_2')), 'less');
    assert.equal(api.bocf.compare(api.bocf.parse('ψ_2(0)'), api.bocf.parse('ψ_2(0)+1')), 'less');

    assert.equal(api.bocf.parse('Omega_omega').text, 'ψ_ω(0)');
    assert.equal(api.bocf.compare(api.bocf.parse('ψ_3(0)'), api.bocf.parse('Ω_ω')), 'less');
    assert.equal(api.bocf.parse('ψ_ω(0)').fundamentalSequence().at(2n).toString(), 'ψ_2(0)');
    assert.equal(
        api.bocf.parse('ψ_0(ψ_ω(0))').fundamentalSequence().at(2n).toString(),
        'ψ_0(ψ_2(0))',
    );

    const epsilonComparison = compare(epsilonZero, veblen.parse('φ(1,0)'));
    assert.equal(epsilonComparison.status, 'decided');
    assert.equal(epsilonComparison.order, 'equal');
    assert.equal(epsilonComparison.bridge?.id, 'bocf-to-veblen');

    const zetaComparison = compare(api.bocf.parse('ψ_0(ψ_1(ψ_1(0)))'), veblen.parse('φ(2,0)'));
    assert.equal(zetaComparison.status, 'decided');
    assert.equal(zetaComparison.order, 'equal');

    const epsilonOmegaComparison = compare(veblen.parse('φ(1,ω)'), api.bocf.parse('ψ_0(ψ_1(1))'));
    assert.equal(epsilonOmegaComparison.status, 'decided');
    assert.equal(epsilonOmegaComparison.order, 'equal');

    const unrelated = compare(api.bocf.parse('ψ_0(ψ_1(0)+1)'), veblen.parse('φ(ω,0)'));
    assert.equal(unrelated.status, 'undetermined');
    assert.equal(unrelated.reason?.code, 'bridge/out-of-domain');

    const composed = compare(nat.parse('3'), api.bocf.parse('3'));
    assert.equal(composed.status, 'decided');
    assert.equal(composed.order, 'equal');
    assert.equal(composed.comparedIn, 'bocf');
    assert.equal(composed.bridges?.length, 2);
    assert.equal(composed.bridge, undefined);

    const veblenToBocf = compare(veblen.parse('φ(0,1)'), api.bocf.parse('ψ_0(1)'));
    assert.equal(veblenToBocf.status, 'decided');
    assert.equal(veblenToBocf.order, 'equal');
    assert.equal(veblenToBocf.bridges?.length, 1);
    assert.equal(veblenToBocf.bridge?.id, 'veblen-to-bocf');

    const info = api.systems().find((system) => system.id === 'bocf');
    assert.equal(info?.fundamentalSequence, true);
    assert.deepEqual(info?.operations, ['cmp', 'rank', 'fs', 'conv']);
});

test('madore terms parse, compare and report their capability', needsNative, () => {
    const zeta = api.mocf.parse('ψ(Ω)');
    assert.equal(zeta.system, 'mocf');
    assert.equal(zeta.ruleset, 'mocf@1');
    assert.equal(zeta.text, 'ψ(Ω)');
    assert.equal(api.mocf.compare(zeta, api.mocf.parse('ψ(Ω+1)')), 'less');
    assert.equal(api.mocf.compare(api.mocf.parse('Ω^2'), api.mocf.parse('Ω')), 'greater');

    const cross = compare(api.mocf.parse('ω + 1'), cnf.parse('ω + 1'));
    assert.equal(cross.status, 'decided');
    assert.equal(cross.order, 'equal');
    assert.equal(cross.bridge?.id, 'mocf-to-cnf');

    const rejected = api.mocf.tryParse('ψ(ψ(Ω))');
    assert.equal(rejected.ok, false);
    if (!rejected.ok) {
        assert.equal(rejected.error.code, 'mocf/non-standard-term');
    }

    const info = api.systems().find((system) => system.id === 'mocf');
    assert.equal(info?.fundamentalSequence, true);
    assert.deepEqual(info?.operations, ['cmp', 'rank', 'fs', 'conv']);

    const sequence = api.mocf.parse('ψ(Ω)').fundamentalSequence({ budget: 100 });
    assert.equal(sequence.at(2n).text, 'ψ(ψ(1))');
    assert.throws(
        () => api.mocf.parse('Ω^2').fundamentalSequence({ budget: 100 }).at(2n),
        (error: unknown) => isGoogologyError(error) && error.code === 'rule/not-applicable',
    );
});

test('kirby–paris hydras parse, compare, expand and bridge to cnf', needsNative, () => {
    const omega = api.hydra.parse('((()))');
    assert.equal(omega.system, 'hydra');
    assert.equal(omega.ruleset, 'hydra@1');
    assert.equal(omega.text, '((()))');
    assert.equal(api.hydra.parse('(()(()))').text, '(()(()))');
    assert.equal(api.hydra.parse('(()(()))').step(2n)?.text, '(()()()())');
    assert.equal(api.hydra.compare(omega, api.hydra.parse('((()()))')), 'less');

    const cross = compare(api.hydra.parse('(((())))'), cnf.parse('ω^ω'));
    assert.equal(cross.status, 'decided');
    assert.equal(cross.order, 'equal');
    assert.equal(cross.bridge?.id, 'hydra-to-cnf');

    const info = api.systems().find((system) => system.id === 'hydra');
    assert.equal(info?.fundamentalSequence, true);
    assert.deepEqual(info?.operations, ['cmp', 'rank', 'fs', 'step', 'conv']);

    const sequence = api.hydra.parse('((()))').fundamentalSequence({ budget: 100 });
    assert.equal(sequence.at(2n).text, '(()()())');
    assert.throws(
        () => api.hydra.parse('(())').fundamentalSequence({ budget: 100 }).at(0n),
        (error: unknown) => isGoogologyError(error) && error.code === 'rule/not-applicable',
    );
    assert.equal(api.hydra.parse('((()))').step(2n)?.text, '(()()())');
    assert.equal(api.hydra.parse('()').step(), null);

    const battle = api.hydra.parse('((()))').battle();
    assert.equal(battle.finished, true);
    assert.equal(battle.reason, 'finished');
    assert.deepEqual(
        battle.steps.map((step) => step.text),
        ['(()())', '(())', '()'],
    );
    assert.equal(battle.steps[0]?.ordinalBefore, 'ω');
    assert.equal(battle.steps[0]?.ordinalAfter, '2');
    assert.equal(battle.steps.at(-1)?.ordinalAfter, '0');
    const clipped = api.hydra.parse('((()))').battle({ maxSteps: 1 });
    assert.equal(clipped.finished, false);
    assert.equal(clipped.reason, 'step-limit');
    assert.equal(clipped.steps.length, 1);
    assert.equal(api.hydra.tryParse('(()').ok, false);
});

test('goodstein hereditary terms parse, compare, bridge and step', needsNative, () => {
    const source = api.goodstein.parse('g[2](ω^ω + ω + 1)');
    assert.equal(source.system, 'goodstein');
    assert.equal(source.ruleset, 'goodstein@1');
    assert.equal(source.text, 'g[2](ω^ω + ω + 1)');
    assert.equal(api.goodstein.compare(api.goodstein.parse('g[2](ω + 1)'), api.goodstein.parse('g[3](ω)')), 'greater');

    const cross = compare(api.goodstein.parse('g[3](ω)'), cnf.parse('ω'));
    assert.equal(cross.status, 'decided');
    assert.equal(cross.order, 'equal');
    assert.equal(cross.bridge?.id, 'goodstein-to-cnf');

    const info = api.systems().find((system) => system.id === 'goodstein');
    assert.equal(info?.fundamentalSequence, false);
    assert.deepEqual(info?.operations, ['cmp', 'rank', 'step', 'conv']);

    assert.equal(source.step()?.text, 'g[3](ω^ω + ω)');
    assert.equal(api.goodstein.parse('g[4](3)').step()?.text, 'g[5](2)');
    assert.equal(api.goodstein.parse('g[2](0)').step(), null);

    const sequence = api.goodstein.parse('g[2](ω + 1)').sequence();
    assert.equal(sequence.finished, true);
    assert.equal(sequence.reason, 'finished');
    assert.deepEqual(
        sequence.steps.map((step) => step.text),
        ['g[3](ω)', 'g[4](3)', 'g[5](2)', 'g[6](1)', 'g[7](0)'],
    );
    assert.equal(sequence.steps[0]?.ordinalBefore, 'ω + 1');
    assert.equal(sequence.steps[0]?.ordinalAfter, 'ω');
    assert.equal(sequence.steps.at(-1)?.ordinalAfter, '0');
    const limited = api.goodstein.parse('g[2](ω + 1)').sequence({ maxSteps: 2 });
    assert.equal(limited.finished, false);
    assert.equal(limited.reason, 'step-limit');
    assert.equal(limited.steps.length, 2);
    assert.equal(api.goodstein.tryParse('g[2](2)').ok, false);
});

test('pss terms parse, compare, expand and convert on the shared fragment', needsNative, () => {
    const source = api.pss.parse('(0,0)(1,1)');
    assert.equal(source.system, 'pss');
    assert.equal(source.ruleset, 'pss@1');
    assert.equal(source.text, '(0,0)(1,1)');
    assert.equal(api.pss.compare(api.pss.parse('(0,0)(1,0)'), source), 'less');

    assert.equal(source.fundamentalSequence().at(2n).text, '(0,0)(1,0)(2,0)');
    assert.throws(
        () => api.pss.parse('(0,0)').fundamentalSequence().at(0n),
        (error: unknown) => isGoogologyError(error) && error.code === 'rule/not-applicable',
    );

    const info = api.systems().find((system) => system.id === 'pss');
    assert.equal(info?.fundamentalSequence, true);
    assert.deepEqual(info?.operations, ['cmp', 'fs', 'conv']);
    assert.deepEqual(info?.comparisonKinds, ['notation-order']);

    const native = compare(api.pss.parse('(0,0)(1,0)'), source);
    assert.equal(native.status, 'decided');
    assert.equal(native.kind, 'notation-order');
    assert.equal(native.order, 'less');

    assert.throws(
        () => compare(api.pss.parse('(0,0)(1,0)'), source, { kind: 'ordinal-order' }),
        (error: unknown) => isGoogologyError(error) && error.code === 'compare/kind-not-supported',
    );

    const shared = compare(api.pss.parse('(0,0)(1,0)'), cnf.parse('ω'));
    assert.equal(shared.status, 'undetermined');
    assert.equal(shared.reason?.code, 'bridge/out-of-domain');

    assert.throws(
        () => compare(api.pss.parse('(0,0)(1,0)'), cnf.parse('ω'), { kind: 'notation-order' }),
        (error: unknown) => isGoogologyError(error) && error.code === 'compare/kind-not-supported',
    );

    const cross = compare(source, cnf.parse('ω^ω'));
    assert.equal(cross.status, 'undetermined');
    assert.equal(cross.reason?.code, 'bridge/out-of-domain');

    assert.equal(api.pss.tryParse('(0,0)(2,0)').ok, false);
});

test('0-Y words parse, compare and expand without a rank', needsNative, () => {
    const source = api.zeroY.parse('1, 3, 5');
    assert.equal(source.system, '0-y');
    assert.equal(source.ruleset, '0-y@1');
    assert.equal(source.text, '1,3,5');
    assert.equal(api.zeroY.compare(api.zeroY.parse('1,2'), source), 'less');

    assert.equal(source.fundamentalSequence().at(0n).text, '1,3');
    assert.deepEqual(
        source.fundamentalSequence().take(3).map((term) => term.text),
        ['1,3', '1,3,4,6', '1,3,4,6,7,9'],
    );
    assert.throws(
        () => api.zeroY.parse('0').fundamentalSequence().at(0n),
        (error: unknown) => isGoogologyError(error) && error.code === 'rule/not-applicable',
    );

    const rank = source.rank();
    assert.equal(rank.status, 'undetermined');
    assert.equal(rank.reason?.code, 'rule/unavailable');

    const cross = compare(source, cnf.parse('ω'));
    assert.equal(cross.status, 'undetermined');
    assert.equal(cross.reason?.code, 'bridge/unregistered');

    const info = api.systems().find((system) => system.id === '0-y');
    assert.equal(info?.fundamentalSequence, true);
    assert.deepEqual(info?.operations, ['cmp', 'fs']);
    assert.deepEqual(info?.comparisonKinds, ['notation-order']);

    assert.equal(api.zeroY.tryParse('2,3').ok, false);
    assert.throws(
        () => api.zeroY.parse('1,0'),
        (error: unknown) => isGoogologyError(error) && error.code === '0-y/out-of-domain',
    );
});

test('a stale ruleset is rejected before an executable term exists', needsNative, () => {
    assert.throws(
        () => new api.CnfTerm('cnf@2', 'ω'),
        (error: unknown) =>
            isGoogologyError(error) &&
            error.code === 'rule/unavailable' &&
            error.params.expected === 'cnf@1' &&
            error.params.actual === 'cnf@2',
    );
    const record = JSON.parse(JSON.stringify(cnf.parse('ω'))) as { system: 'cnf'; ruleset: string; text: string };
    assert.equal(api.isTerm(record), false);
    assert.equal(api.termFromRecord(record).toString(), 'ω');
});

test('conversions declare the weakest preservation relation', needsNative, () => {
    const ordinal = convert({ system: 'bms', term: '(0)(1)(2)' }, 'veblen');
    assert.equal(ordinal.status, 'converted');
    assert.equal(ordinal.relation, 'ordinal');
    assert.equal(ordinal.steps?.length, 2);
    assert.equal(ordinal.steps?.[0]?.output, 'ω^ω');

    const image = convert({ system: 'pss', term: '(0,0)(1,0)' }, 'bocf');
    assert.equal(image.status, 'undecided');
    assert.equal(image.reason?.code, 'bridge/image-only');

    const accepted = convert({ system: 'pss', term: '(0,0)(1,0)' }, 'bocf', 'image');
    assert.equal(accepted.status, 'converted');
    assert.equal(accepted.relation, 'image');
    assert.equal(accepted.result?.normalized, 'ψ_0(1)');

    const prss = api.prss.parse('1,2,3');
    const prssToCnf = convert({ system: 'prss', term: '1,2,3' }, 'cnf');
    assert.equal(prssToCnf.status, 'converted');
    assert.equal(prssToCnf.relation, 'ordinal');
    assert.equal(prssToCnf.result?.normalized, 'ω^ω');
    assert.equal(prssToCnf.bridge?.id, 'prss-to-cnf');
    assert.equal(convert({ system: 'cnf', term: 'ω^ω + 1' }, 'prss').result?.normalized, '1,2,3,1');

    const rank = api.rank(prss);
    assert.equal(rank.status, 'exact');
    assert.equal(rank.value, 'ω^ω');

    const notation = api.prss.parse('1,1,2');
    assert.throws(
        () => convert({ system: 'prss', term: '1,1,2' }, 'cnf'),
        (error: unknown) => isGoogologyError(error) && error.code === 'bridge/out-of-domain',
    );
    const undetermined = compare(notation, cnf.parse('ω'));
    assert.equal(undetermined.status, 'undetermined');
    assert.equal(undetermined.reason?.code, 'bridge/out-of-domain');
});

test('growth names the basis that actually ran', needsNative, () => {
    const omega = api.bocf.parse('ψ_0(1)');
    const defaulted = api.hardy(omega, 2n);
    assert.equal(defaulted.value, 5n);
    assert.equal(defaulted.basis, 'cnf');
    const native = api.hardy(omega, 2n, { basis: 'native' });
    assert.equal(native.value, 4n);
    assert.equal(native.basis, 'bocf');
    const explicit = api.hardy(omega, 2n, { basis: 'cnf' });
    assert.equal(explicit.value, 5n);
    assert.equal(explicit.basis, 'cnf');
});

test('exact integers cross the Node boundary as bigint', needsNative, () => {
    // H_0(n) = n is the independent witness: no growth rule changes the value.
    const report = api.hardy(cnf.parse('0'), 9_007_199_254_740_993n, { details: true });
    assert.equal(report.index, 9_007_199_254_740_993n);
    assert.equal(report.value, 9_007_199_254_740_993n);
    const last = report.reasoning?.at(-1);
    // Reasoning parameters carry exact integers as decimal strings on both ends.
    assert.equal(typeof last?.params.value, 'string');
    assert.equal(last?.params.value, `${9_007_199_254_740_993n}`);
    assert.equal(last?.params.index, `${9_007_199_254_740_993n}`);

    const resumed = api.hardy(cnf.parse('ω^2'), 2n, { steps: 1 });
    assert.equal(resumed.status, 'running');
    assert.equal(resumed.state?.index, 2n);

    const sample = cnf.parse('ω').fundamentalSequence().sample({ take: 1 });
    assert.equal(typeof sample.entries[0]?.index, 'bigint');
    const matrix = bms.parse('(0)(1)(2)').fundamentalSequence().sample({ take: 1 });
    assert.equal(typeof matrix.entries[0]?.bms?.copies, 'bigint');
});

test('a large reduction plan stops before allocating', needsNative, () => {
    const trace = cnf.parse('ω').fundamentalSequence().reduction({ take: 1_000_000, budget: 0 });
    assert.equal(trace.steps.length, 1);
    assert.equal(trace.steps[0]?.status, 'budget-exhausted');
});

test('the executed plan is copied into an immutable report', needsNative, () => {
    const plan: { op: 'fs'; indices: bigint[] } = { op: 'fs', indices: [0n, 1n] };
    const result = api.run(cnf.parse('ω^2'), plan);
    plan.indices[0] = 42n;
    assert.ok(Object.isFrozen(result.plan));
    assert.deepEqual(result.plan, { op: 'fs', indices: [0n, 1n] });
    assert.equal(result.steps[0]?.input, '0');
});

test('a run record replays exactly in a fresh process', needsNative, () => {
    const result = api.run(cnf.parse('ω^2'), { op: 'fs', indices: [0n, 1n] });
    const record = api.toRunRecord(result);
    assert.equal(record.schema, 1);
    assert.deepEqual(record.plan, { op: 'fs', indices: ['0', '1'] });
    const persisted = JSON.parse(JSON.stringify(record)) as typeof record;
    (result.budget as { limit: number }).limit = 1;
    assert.equal(record.budget.limit, persisted.budget.limit);

    const replay = api.replayRunRecord(persisted);
    assert.equal(replay.matches, true, replay.mismatches.join('\n'));
    assert.equal(replay.result.advanced, result.advanced);
    assert.deepEqual(replay.result.plan, result.plan);

    const moduleUrl = new URL('../src/operations.js', import.meta.url).href;
    const script = `import { replayRunRecord } from ${JSON.stringify(moduleUrl)};
let text = '';
for await (const chunk of process.stdin) text += chunk;
const replay = replayRunRecord(JSON.parse(text));
process.stdout.write(JSON.stringify({ matches: replay.matches, mismatches: replay.mismatches }));`;
    const output = execFileSync(process.execPath, ['--input-type=module', '-e', script], {
        input: JSON.stringify(persisted),
        encoding: 'utf8',
    });
    assert.deepEqual(JSON.parse(output), { matches: true, mismatches: [] });
});

test('a run record rejects stale rulesets and malformed plans', needsNative, () => {
    const record = api.toRunRecord(api.run(cnf.parse('ω'), { op: 'fs', indices: [0n] }));
    const stale = { ...record, source: { ...record.source, ruleset: 'cnf@0' } };
    assert.throws(
        () => api.replayRunRecord(stale),
        (error: unknown) => error instanceof api.GoogologyError && error.code === 'rule/unavailable',
    );
    assert.throws(() => api.replayRunRecord({ ...record, schema: 2 as 1 }), /schema 1/);
    assert.throws(
        () => api.replayRunRecord({ ...record, plan: { op: 'fs', indices: ['01x'] } as typeof record.plan }),
        /decimal integer string/,
    );
});

test('a run record keeps a stopped run and its reason', needsNative, () => {
    const result = api.run(cnf.parse('0'), { op: 'fs', indices: [0n] });
    const record = api.toRunRecord(result);
    assert.equal(record.reason?.code, result.reason?.code);
    const replay = api.replayRunRecord(JSON.parse(JSON.stringify(record)) as typeof record);
    assert.equal(replay.matches, true, replay.mismatches.join('\n'));
    assert.equal(replay.result.reason?.code, result.reason?.code);
});

test('Goodstein batches and hydra chops replay step by step', needsNative, () => {
    const batch = api.run(api.goodstein.parse('g[2](ω + 1)'), { op: 'step', count: 2 });
    const batchRecord = api.toRunRecord(batch);
    const batchReplay = api.replayRunRecord(JSON.parse(JSON.stringify(batchRecord)) as typeof batchRecord);
    assert.equal(batchReplay.matches, true, batchReplay.mismatches.join('\n'));
    assert.equal(batchReplay.result.status, batch.status);

    const chop = api.run(api.hydra.parse('((()))'), { op: 'chop', copies: [2n] });
    const chopRecord = api.toRunRecord(chop);
    assert.deepEqual(chopRecord.plan, { op: 'chop', copies: ['2'] });
    const chopReplay = api.replayRunRecord(JSON.parse(JSON.stringify(chopRecord)) as typeof chopRecord);
    assert.equal(chopReplay.matches, true, chopReplay.mismatches.join('\n'));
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

    const cross = compare(cnf.parse('ω^2'), veblen.parse('φ(0,3)'));
    assert.equal(cross.status, 'decided');
    assert.equal(cross.order, 'less');
    assert.equal(cross.comparedIn, 'veblen');

    const primitive = compare(bms.parse('(0)(1)'), omega);
    assert.equal(primitive.status, 'decided');
    assert.equal(primitive.order, 'equal');
    assert.equal(primitive.comparedIn, 'cnf');

    const tower = compare(bms.parse('(0)(1)(2)'), cnf.parse('ω^ω'));
    assert.equal(tower.status, 'decided');
    assert.equal(tower.order, 'equal');

    const unbridged = compare(veblen.parse('φ(2,ω)'), api.bocf.parse('ψ_0(ψ_1(0) + 1)'));
    assert.equal(unbridged.status, 'undetermined');
    assert.equal(unbridged.reason?.code, 'bridge/out-of-domain');

    const finiteMatrix = compare(bms.parse('()()()'), cnf.parse('3'));
    assert.equal(finiteMatrix.status, 'decided');
    assert.equal(finiteMatrix.order, 'equal');
    assert.equal(finiteMatrix.comparedIn, 'cnf');

    const growth = compare(omega, cnf.parse('ω^2'), { kind: 'growth-strength' });
    assert.equal(growth.status, 'undetermined');
    assert.equal(growth.reason?.code, 'rule/unavailable');

    const starved = compare(five, omega, { budget: 0 });
    assert.equal(starved.status, 'budget_exhausted');
});

test('the fast-growing hierarchy consumes each term ordinal value', needsNative, () => {
    const finite = api.fgh(cnf.parse('2'), 2n, { details: true });
    assert.equal(finite.status, 'evaluated');
    assert.equal(finite.hierarchy, 'fgh');
    assert.equal(finite.ordinal, '2');
    assert.equal(finite.value, 23n);
    assert.ok((finite.reasoning?.length ?? 0) > 0);
    assert.ok(finite.rules.some((rule) => rule.id === 'fgh/definition@1'));

    const bridged = api.fgh(nat.parse('1'), 2n);
    assert.equal(bridged.status, 'evaluated');
    assert.equal(bridged.value, 5n);
    assert.equal(bridged.bridge?.id, 'nat-to-cnf');

    const primitive = api.fgh(bms.parse('(0)(1)'), 1n);
    assert.equal(primitive.status, 'evaluated');
    assert.equal(primitive.ordinal, 'ω');
    assert.equal(primitive.value, 7n);

    const hydra = api.fgh(api.hydra.parse('(())'), 1n);
    assert.equal(hydra.status, 'evaluated');
    assert.equal(hydra.value, 3n);

    const prss = api.hardy(api.prss.parse('1,2'), 2n);
    assert.equal(prss.status, 'evaluated');
    assert.equal(prss.value, 5n);
    assert.equal(prss.ordinal, 'ω');
    assert.ok((prss.bridges ?? []).some((bridge) => bridge.id === 'prss-to-cnf'));

    const pssBridged = api.fgh(api.pss.parse('(0,0)(1,0)'), 0n);
    assert.equal(pssBridged.status, 'undetermined');
    assert.equal(pssBridged.reason?.code, 'bridge/out-of-domain');

    const unbridged = api.fgh(api.pss.parse('(0,0)(1,1)'), 0n);
    assert.equal(unbridged.status, 'undetermined');
    assert.equal(unbridged.reason?.code, 'bridge/out-of-domain');

    const starved = api.fgh(cnf.parse('ω'), 5n, { budget: 2 });
    assert.equal(starved.status, 'budget_exhausted');
    assert.equal(starved.reason?.code, 'budget/exhausted');

    const overflow = api.fgh(cnf.parse('0'), 0xffff_ffff_ffff_ffffn);
    assert.equal(overflow.status, 'undetermined');
    assert.equal(overflow.reason?.code, 'growth/value-overflow');
    assert.equal(overflow.reason?.params?.hierarchy, 'F');
    assert.equal(overflow.reason?.params?.rule, 'zero');

    const hardyOmega = api.hardy(cnf.parse('ω'), 2n);
    assert.equal(hardyOmega.status, 'evaluated');
    assert.equal(hardyOmega.hierarchy, 'hardy');
    assert.equal(hardyOmega.ordinal, 'ω');
    assert.equal(hardyOmega.value, 5n);
    assert.ok(hardyOmega.rules.some((rule) => rule.id === 'hardy/definition@1'));

    const hardyBms = api.hardy(bms.parse('(0)(1)'), 1n);
    assert.equal(hardyBms.status, 'evaluated');
    assert.equal(hardyBms.value, 3n);
    assert.equal(hardyBms.bridge?.id, 'bms-to-cnf');

    const slowOmega = api.sgh(cnf.parse('ω'), 2n);
    assert.equal(slowOmega.status, 'evaluated');
    assert.equal(slowOmega.hierarchy, 'sgh');
    assert.equal(slowOmega.ordinal, 'ω');
    assert.equal(slowOmega.value, 3n);
    assert.ok(slowOmega.rules.some((rule) => rule.id === 'sgh/definition@1'));

    const epsilonZero = api.fgh(api.bocf.parse('ψ_0(ψ_1(0))'), 0n);
    assert.equal(epsilonZero.status, 'evaluated');
    assert.equal(epsilonZero.ordinal, 'ψ_0(ψ_1(0))');
    assert.equal(epsilonZero.value, 1n);

    const uncountable = api.fgh(api.bocf.parse('ψ_1(0)'), 0n);
    assert.equal(uncountable.status, 'undetermined');
    assert.equal(uncountable.reason?.code, 'growth/no-fundamental-sequence');
    assert.equal(uncountable.reason?.params?.term, 'ψ_1(0)');
    assert.equal(uncountable.reason?.params?.index, 0);

    const madore = api.fgh(api.mocf.parse('ψ(Ω)'), 0n);
    assert.equal(madore.status, 'evaluated');
    assert.equal(madore.ordinal, 'ψ(Ω)');
    assert.equal(madore.value, 1n);

    const madoreUncountable = api.fgh(api.mocf.parse('Ω'), 3n);
    assert.equal(madoreUncountable.status, 'undetermined');
    assert.equal(madoreUncountable.reason?.code, 'growth/no-fundamental-sequence');

    const veblen = api.fgh(api.veblen.parse('φ(ω,0)'), 0n);
    assert.equal(veblen.status, 'evaluated');
    assert.equal(veblen.value, 1n);
    assert.equal(veblen.bridges?.length ?? 0, 0);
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

test('terms render TeX fragments', needsNative, () => {
    assert.equal(cnf.parse('ω^2 + ω').toTex(), '\\omega^{2} + \\omega');
    assert.equal(nat.parse('42').toTex(), '42');
    assert.equal(bms.parse('(0)(1)(2)').toTex(), '\\begin{pmatrix}0 & 1 & 2\\end{pmatrix}');
});

test('sample records indices, rules and truncation', needsNative, () => {
    const sampling = cnf.parse('ω^2 + ω').fundamentalSequence().sample({ take: 4 });
    assert.equal(sampling.truncated, false);
    assert.equal(sampling.stop, undefined);
    assert.deepEqual(
        sampling.entries.map((entry) => ({ index: entry.index, text: entry.term.text, ruleset: entry.ruleset })),
        [
            { index: 0n, text: 'ω^2 + 1', ruleset: 'cnf@1' },
            { index: 1n, text: 'ω^2 + 2', ruleset: 'cnf@1' },
            { index: 2n, text: 'ω^2 + 3', ruleset: 'cnf@1' },
            { index: 3n, text: 'ω^2 + 4', ruleset: 'cnf@1' },
        ],
    );
    assert.match(sampling.toTex(), /\\left\(\\omega\^\{2\} \+ \\omega\\right\)\[0\] &= \\omega\^\{2\} \+ 1/);
});

test('sample records a stop and the figure marks it', needsNative, () => {
    const sampling = cnf.parse('ω + 1').fundamentalSequence().sample({ take: 4 });
    assert.equal(sampling.entries.length, 0);
    assert.equal(sampling.truncated, true);
    assert.equal(sampling.stop?.code, 'rule/not-applicable');
    assert.equal(sampling.stop?.atIndex, 0n);
    const figure = expansion(sampling);
    assert.equal(figure.summary.stop?.code, 'rule/not-applicable');
    assert.equal(figure.summary.truncated, false);
    assert.ok(figure.toSvg().includes('sample-0-stop'));
});

test('the unified driver samples, runs and reduces omega squared', needsNative, () => {
    const seed = cnf.parse('ω^2');
    const sequence = seed.fundamentalSequence();
    assert.deepEqual(
        sequence.sample({ take: 3 }).entries.map((entry) => entry.term.text),
        ['ω', 'ω·2', 'ω·3'],
    );
    assert.deepEqual(
        sequence.take(3).map((term) => term.text),
        ['ω', 'ω·2', 'ω·3'],
    );
    const trace = seed.reduction({ take: 3 });
    assert.deepEqual(
        trace.steps.map((step) => step.result),
        ['ω', '1', undefined],
    );
    assert.equal(trace.steps[2]?.status, 'not-applicable');
});

test('goodstein batches keep the base annotation', needsNative, () => {
    const first = api.goodstein.parse('g[2](ω)').step();
    assert.equal(first?.text, 'g[3](2)');
    const rest = first?.sequence();
    assert.equal(rest?.finished, true);
    assert.equal(rest?.steps.at(-1)?.text, 'g[5](0)');
});

test('cancellation and zero budgets stop before any work', needsNative, () => {
    const controller = new AbortController();
    controller.abort();
    const cancelled = cnf.parse('ω').fundamentalSequence({ signal: controller.signal });
    assert.throws(
        () => cancelled.take(1),
        (error: unknown) => isGoogologyError(error) && error.code === 'operation/aborted',
    );
    assert.throws(
        () => cnf.parse('ω').fundamentalSequence().at(0n, { budget: 0 }),
        (error: unknown) => isGoogologyError(error) && error.code === 'budget/exhausted',
    );
    const trace = cnf.parse('ω^2').reduction({ take: 1, budget: 0 });
    assert.equal(trace.steps.length, 1);
    assert.equal(trace.steps[0]?.status, 'budget-exhausted');
    assert.equal(trace.steps[0]?.result, undefined);
});

test('a budget-stopped sample keeps its entries and stop', needsNative, () => {    const sampling = cnf.parse('ω^2').fundamentalSequence().sample({ take: 4, budget: 2 });
    assert.equal(sampling.entries.length, 1);
    assert.equal(sampling.entries[0]?.index, 0n);
    assert.equal(sampling.stop?.code, 'budget/exhausted');
    assert.equal(sampling.stop?.atIndex, 1n);
    const figure = expansion(sampling);
    assert.equal(figure.summary.stop?.code, 'budget/exhausted');
    assert.equal(figure.summary.truncated, false);
    assert.ok(figure.toSvg().includes('sample-1-stop'));
});

test('a bms sample carries its good and bad columns', needsNative, () => {
    const sampling = bms.parse('(0)(1)(2)').fundamentalSequence().sample({ take: 2 });
    const record = sampling.entries[1]?.bms;
    assert.deepEqual(record, {
        root: 1,
        good: ['(0)'],
        bad: ['(1)'],
        copies: 2n,
        added: ['(1)', '(1)'],
        result: '(0)(1)(1)',
        ascended: [],
    });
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
    assert.match(trace.toTex(), /\\left\(\\omega\^\{2\}\\right\)\[0\] &= \\omega/);
});

test('the abyss figure draws a bms matrix', needsNative, () => {
    const ridge = abyss(bms.parse('(0)(1)(2)(1)'));
    assert.deepEqual(ridge.summary.parents, [null, 0, 1, 0]);
    assert.deepEqual(ridge.summary.levels, ['0', '1', '2', '1']);
    assert.equal(ridge.summary.ruleset, 'bms@1');
    assert.equal(ridge.summary.nodes, 4);
    assert.equal(ridge.summary.edges, 3);
    assert.equal(ridge.summary.stop, undefined);
    assert.ok(ridge.toSvg().includes('abyss-cell-0-3'));

    assert.throws(
        () => abyss(cnf.parse('ω^2') as unknown as BmsTerm),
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
