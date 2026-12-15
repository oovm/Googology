// The frozen WAE object edge contract, shared by every googology host.
//
// WAE freezes how a request object is read on both bindings: a non-object
// request, a missing field, an explicit `undefined` versus `null`, a
// prototype-inherited property, an unknown field, a nested object and an array
// element must reach the same decision and the same field path on the Node
// addon, the Node WASM host and the browser. Each host passes an adapter with
// its rejection prefix; the normalized text after the prefix is compared
// across hosts by `parity.mjs`, and the browser page runs the same list.
//
// The helpers are tiny on purpose: the browser host has no bundler and cannot
// import `node:assert`.
//
// Googology requests carry no free-form dictionary inputs, so the dictionary
// edge (own enumerable string keys, the reserved `__proto__` key) lives on the
// output side instead: the `params` and `event` maps are compared field by
// field in `parity.mjs`.

const cases = [
    {
        label: 'non-object request',
        method: 'fs',
        request: () => 'nope',
        pattern: /^expected object, got string$/,
    },
    {
        label: 'missing term',
        method: 'fs',
        request: () => ({ system: 'cnf' }),
        pattern: /^field `term`: expected string, got undefined$/,
    },
    {
        label: 'null operand',
        method: 'parse',
        request: () => ({ operand: null }),
        pattern: /^field `operand`: expected object, got null$/,
    },
    {
        label: 'null optional',
        method: 'fs',
        request: () => ({ system: 'cnf', term: 'ω', budget: null }),
        pattern: /^field `budget`: expected undefined or an omitted field, got null; use Nullable<T> for explicit null$/,
    },
    {
        label: 'undefined optional',
        method: 'fs',
        request: () => ({ system: 'cnf', term: 'ω', index: undefined }),
        detail: (report) => `index=${String(report.index)}`,
    },
    {
        label: 'nested field path',
        method: 'parse',
        request: () => ({ operand: { system: 'cnf', term: 42 } }),
        pattern: /^field `operand`: field `term`: expected string, got number$/,
    },
    {
        label: 'array index context',
        method: 'drive',
        request: () => ({ system: 'cnf', term: 'ω^2', op: 'fs', indices: [0n, 2] }),
        pattern: /^field `indices`: index 1: expected bigint, got number$/,
    },
    {
        label: 'array string element',
        method: 'drive',
        request: () => ({ system: 'cnf', term: 'ω^2', op: 'fs', indices: ['0'] }),
        pattern: /^field `indices`: index 0: expected bigint, got string$/,
    },
    {
        label: 'deep frame path',
        method: 'growthResume',
        request: () => ({
            state: {
                hierarchy: 'hardy',
                system: 'cnf',
                input: 'ω',
                index: 0n,
                basis: 'cnf',
                stack: [{ kind: 'add-one', index: 2 }],
            },
        }),
        pattern: /^field `state`: field `stack`: index 0: field `index`: expected bigint, got number$/,
    },
    {
        label: 'unknown fields',
        method: 'fs',
        request: () => ({ system: 'cnf', term: 'ω', extra: { nested: true } }),
        detail: (report) => `result=${report.result}`,
    },
    {
        label: 'prototype-inherited fields',
        method: 'fs',
        request: () => Object.create({ system: 'cnf', term: 'ω', index: 3n }),
        detail: (report) => `index=${String(report.index)}`,
    },
    {
        label: 'null-prototype request',
        method: 'fs',
        request: () => Object.assign(Object.create(null), { system: 'cnf', term: 'ω', index: 1n }),
        detail: (report) => `index=${String(report.index)}`,
    },
];

function messageOf(error) {
    return error instanceof Error ? error.message : String(error);
}

/**
 * Run the frozen edge cases against one initialized host.
 *
 * @param {{ fs(request): unknown, parse(request): unknown, drive(request): unknown,
 *   growthResume(request): unknown, rejectPrefix: string }} host
 * @returns {Promise<Array<{ label: string, decision: string, detail: string }>>}
 *   one decision per case; the harness throws when a decision or a field path
 *   drifts from the frozen expectation.
 */
export async function runEdgeContract(host) {
    const decisions = [];
    for (const testCase of cases) {
        let outcome;
        try {
            const report = await host[testCase.method](testCase.request());
            outcome = { decision: 'accepted', detail: testCase.detail === undefined ? '' : testCase.detail(report) };
        } catch (error) {
            const text = messageOf(error);
            if (!text.startsWith(host.rejectPrefix)) {
                throw new Error(`${testCase.label}: wrong prefix in ${text}`);
            }
            outcome = { decision: 'rejected', detail: text.slice(host.rejectPrefix.length) };
        }
        if (testCase.pattern !== undefined) {
            if (outcome.decision !== 'rejected') throw new Error(`${testCase.label}: the call was accepted`);
            if (!testCase.pattern.test(outcome.detail)) {
                throw new Error(`${testCase.label}: ${outcome.detail} does not match ${testCase.pattern}`);
            }
        }
        else if (outcome.decision !== 'accepted') {
            throw new Error(`${testCase.label}: the call was rejected with ${outcome.detail}`);
        }
        decisions.push({ label: testCase.label, ...outcome });
    }
    return decisions;
}
