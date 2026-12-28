import assert from 'node:assert/strict';
import test from 'node:test';

import { GoogologyError } from '../src/errors.js';
import { nativeBinding } from '../src/native.js';
import * as service from '../src/service.js';
import type { ComparisonKind, SystemId } from '../src/types.js';

// These assertions do not compare the two bindings. They state the expected
// report and the expected error code directly, so a shared mistake on both ends
// still fails here.
const needsNative = { skip: nativeBinding() === undefined };

test('parse states the normalized form, the version and the rule', needsNative, () => {
    const report = service.parse('cnf', '1+ω');
    assert.equal(report.system, 'cnf');
    assert.equal(report.version, '1');
    assert.equal(report.input, '1+ω');
    assert.equal(report.normalized, 'ω + 1');
    assert.deepEqual(report.rules.map((rule) => rule.id), ['cnf/syntax@1']);
});

test('parseTree keeps the literal written form', needsNative, () => {
    const report = service.parseTree('hydra', '(())');
    assert.equal(report.system, 'hydra');
    assert.equal(report.normalized, '(())');
    assert.deepEqual(report.rules.map((rule) => rule.id), ['hydra/syntax@1']);
});

test('compare states the order, the deciding system and the rules', needsNative, () => {
    const report = service.compare({ system: 'nat', term: '1' }, { system: 'nat', term: '2' });
    assert.equal(report.status, 'decided');
    assert.equal(report.kind, 'finite-size');
    assert.equal(report.relation, 'lt');
    assert.equal(report.compared_in, 'nat');
    assert.equal(report.left.normalized, '1');
    assert.equal(report.right.normalized, '2');
    assert.deepEqual(report.rules.map((rule) => rule.id), ['nat/decimal@1', 'nat/size-order@1']);
    assert.deepEqual(report.reasoning.map((step) => step.kind), ['parse', 'parse', 'compare']);
    assert.equal(report.reason, undefined);

    const equal = service.compare({ system: 'nat', term: '2' }, { system: 'nat', term: '2' });
    assert.equal(equal.relation, 'eq');
    const reversed = service.compare({ system: 'nat', term: '2' }, { system: 'nat', term: '1' });
    assert.equal(reversed.relation, 'gt');
});

test('rank states the exact value with the rules that produced it', needsNative, () => {
    const report = service.rank('cnf', 'ω');
    assert.equal(report.status, 'exact');
    assert.equal(report.kind, 'ordinal-order');
    assert.equal(report.value, 'ω');
    assert.equal(report.lower, undefined);
    assert.equal(report.upper, undefined);
    assert.deepEqual(report.rules.map((rule) => rule.id), ['cnf/syntax@1', 'cnf/ordinal-value@1']);
    assert.deepEqual(report.reasoning.map((step) => step.kind), ['parse', 'value']);
});

test('convert states the target system, the relation and the bridge path', needsNative, () => {
    const report = service.convert({ system: 'nat', term: '5' }, 'cnf');
    assert.equal(report.status, 'converted');
    assert.equal(report.to_system, 'cnf');
    assert.equal(report.relation, 'ordinal');
    assert.equal(report.result?.system, 'cnf');
    assert.equal(report.result?.normalized, '5');
    assert.deepEqual(report.steps.map((step) => step.bridge.id), ['nat-to-cnf']);
    assert.equal(report.steps[0]?.from, 'nat');
    assert.equal(report.steps[0]?.to, 'cnf');
    assert.equal(report.steps[0]?.output, '5');
    assert.deepEqual(report.rules.map((rule) => rule.id), ['nat/decimal@1', 'bridge/nat-to-cnf@1']);
});

test('tex renders the parsed term', needsNative, () => {
    assert.equal(service.tex('cnf', 'ω^2'), '\\omega^{2}');
});

test('the figure report is typed end to end', needsNative, () => {
    const ridge = service.diagramMountain('bms', '(0)(1)(2)');
    assert.equal(ridge.summary.kind, 'mountain');
    assert.equal(ridge.summary.system, 'bms');
    assert.equal(ridge.summary.ruleset, 'bms@1');
    assert.equal(typeof ridge.summary.drawn.from, 'bigint');
    assert.equal(typeof ridge.summary.drawn.to, 'bigint');
    assert.equal(ridge.summary.nodes, 3);
    assert.ok(ridge.svg.startsWith('<svg'));
    // The expansion figure draws the caller's samples; a recorded stop keeps
    // its exact observation index across the boundary.
    const stopped = service.diagramExpansion('cnf', ['ω'], undefined, {
        code: 'budget/exhausted',
        message: 'stopped',
        at_index: 9_007_199_254_740_993n,
    });
    assert.equal(stopped.summary.stop?.at_index, 9_007_199_254_740_993n);
    assert.equal(stopped.summary.mode, 'fundamental-sequence');
});

test('the registries arrive as typed arrays', needsNative, () => {
    const systems = service.systems();
    const cnf = systems.find((info) => info.id === 'cnf');
    assert.ok(cnf !== undefined);
    assert.equal(cnf.version, '1');
    assert.ok(cnf.comparison_kinds.includes('ordinal-order'));
    assert.equal(cnf.fundamental_sequence, true);
    assert.equal(cnf.ordinal_value, 'exact');
    assert.ok(cnf.rules.every((rule) => rule.id.startsWith('cnf/')));

    const rules = service.rules();
    assert.ok(rules.some((rule) => rule.id === 'cnf/syntax@1' && rule.system === 'cnf'));

    const bridges = service.bridges();
    const natCnf = bridges.find((bridge) => bridge.id === 'nat-to-cnf');
    assert.ok(natCnf !== undefined);
    assert.equal(natCnf.from, 'nat');
    assert.equal(natCnf.to, 'cnf');
});

test('argument and domain failures keep their stable codes', needsNative, () => {
    const cases: readonly (readonly [string, () => unknown, string])[] = [
        ['unknown system', () => service.parse('zzz' as SystemId, '1'), 'native/argument-invalid'],
        [
            'unknown kind',
            () =>
                service.compare(
                    { system: 'nat', term: '1' },
                    { system: 'nat', term: '2' },
                    'nope' as ComparisonKind,
                ),
            'native/argument-invalid',
        ],
        ['invalid term', () => service.parse('cnf', '1+'), 'cnf/invalid-term'],
    ];
    for (const [label, run, code] of cases) {
        assert.throws(
            run,
            (error: unknown) => error instanceof GoogologyError && error.code === code,
            `${label}: expected ${code}`,
        );
    }
});

test('the typed boundary rejects null for an optional field', needsNative, () => {
    const binding = nativeBinding();
    assert.ok(binding !== undefined);
    // `kind` is `Option<String>` on the Rust side: omit it or pass a string.
    // An explicit `null` is a different JS value and must not be folded into
    // "absent" silently.
    assert.throws(
        () => binding.compare({ left: { system: 'nat', term: '1' }, right: { system: 'nat', term: '2' }, kind: null } as never),
        /field `kind`/,
    );
});
