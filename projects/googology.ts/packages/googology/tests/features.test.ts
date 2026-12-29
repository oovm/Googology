// The frozen feature ledger must agree with the live native registry and with
// the advertised capability matrix. A ledger row that drifts from `systems()`,
// `rules()` or `bridges()` fails this test, so documentation cannot claim more
// than the engine executes.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import { nativeBinding } from '../src/native.js';
import { CAPABILITY_ROWS, DIAGRAM_AVAILABILITY } from '../src/capabilities.js';

interface LedgerSystem {
    readonly id: string;
    readonly version: string;
    readonly domain: string;
    readonly comparisonKinds: string[];
    readonly operations: string[];
    readonly ordinalValue: string;
    readonly rules: string[];
    readonly hosts: string[];
}

interface LedgerBridge {
    readonly id: string;
    readonly version: string;
    readonly from: string;
    readonly to: string;
    readonly preservation: string;
}

const here = path.dirname(fileURLToPath(import.meta.url));
// Walk up from the compiled test location until the repository root that owns
// `documentation/features.json` appears; this keeps the check valid whether the
// test runs from `src` or from `dist-test`.
function findRoot(start: string): string {
    let current = start;
    for (let depth = 0; depth < 8; depth += 1) {
        if (readFileSyncExists(path.join(current, 'documentation', 'features.json'))) {
            return current;
        }
        current = path.dirname(current);
    }
    throw new Error('could not locate the repository root that owns documentation/features.json');
}

function readFileSyncExists(candidate: string): boolean {
    try {
        readFileSync(candidate);
        return true;
    } catch {
        return false;
    }
}

const root = findRoot(here);
const ledger = JSON.parse(readFileSync(path.join(root, 'documentation', 'features.json'), 'utf8')) as {
    registry: { systems: number; rules: number; bridges: number };
    consumerPin: { waeCargoRev: string; waeNpm: string };
    diagrams: Record<string, { abyss: string; mountain: string; expansion: string; block: string }>;
    systems: LedgerSystem[];
    bridges: LedgerBridge[];
};

const addon = nativeBinding();
const needsNative = { skip: addon === undefined };

test('the ledger counts match the live native registry', needsNative, () => {
    assert.equal(ledger.registry.systems, addon!.systems().length);
    assert.equal(ledger.registry.rules, addon!.rules().length);
    assert.equal(ledger.registry.bridges, addon!.bridges().length);
    assert.equal(ledger.systems.length, addon!.systems().length);
    assert.equal(ledger.bridges.length, addon!.bridges().length);
});

test('every ledger system matches the live capability matrix', needsNative, () => {
    for (const row of ledger.systems) {
        const info = addon!.systems().find((item) => item.id === row.id);
        assert.ok(info, `the ledger system \`${row.id}\` is not registered`);
        assert.equal(row.version, info!.version, `${row.id} version`);
        assert.equal(row.domain, info!.domain, `${row.id} domain`);
        assert.equal(row.ordinalValue, info!.ordinal_value, `${row.id} ordinal value`);
        assert.deepEqual(row.comparisonKinds, info!.comparison_kinds, `${row.id} kinds`);
        assert.deepEqual(row.operations, info!.operations, `${row.id} operations`);
        assert.deepEqual(row.rules, info!.rules.map((rule) => rule.id), `${row.id} rules`);
        assert.ok(row.hosts.includes('rust') && row.hosts.includes('node'), `${row.id} host coverage`);
    }
});

test('every ledger bridge matches the live bridge table', needsNative, () => {
    for (const row of ledger.bridges) {
        const meta = addon!.bridges().find((bridge) => bridge.id === row.id);
        assert.ok(meta, `the ledger bridge \`${row.id}\` is not registered`);
        assert.equal(row.version, meta!.version, `${row.id} version`);
        assert.equal(row.from, meta!.from, `${row.id} source`);
        assert.equal(row.to, meta!.to, `${row.id} target`);
        const image = meta!.preserves.includes('no ordinal-order comparison');
        assert.equal(row.preservation === 'image', image, `${row.id} preservation`);
    }
});

test('the capability matrix advertises exactly the ledger systems', () => {
    const ledgerIds = new Set(ledger.systems.map((row) => row.id));
    for (const row of CAPABILITY_ROWS) {
        const executable = row.operations.parse.status !== 'planned';
        assert.equal(executable, ledgerIds.has(row.id), `${row.id} capability versus ledger`);
        if (ledgerIds.has(row.id)) {
            const entry = ledger.systems.find((item) => item.id === row.id);
            assert.ok(row.version.startsWith(`${row.id}@${entry!.version}`), `${row.id} version wording`);
        }
    }
});

test('the diagram availability matrix matches the support rows', () => {
    assert.deepEqual(Object.keys(ledger.diagrams).sort(), [...ledger.systems.map((row) => row.id)].sort());
    for (const row of ledger.systems) {
        assert.deepEqual(ledger.diagrams[row.id], DIAGRAM_AVAILABILITY[row.id], `${row.id} diagrams`);
        const capability = CAPABILITY_ROWS.find((item) => item.id === row.id);
        assert.ok(capability, `${row.id} missing from capability rows`);
    }
    for (const row of CAPABILITY_ROWS) {
        const executable = row.operations.parse.status !== 'planned';
        assert.equal(DIAGRAM_AVAILABILITY[row.id] !== undefined, executable, `${row.id} diagram rows`);
    }
});

test('the ledger freezes the consumer pin used by the build', () => {
    const manifest = readFileSync(path.join(root, 'Cargo.toml'), 'utf8');
    assert.ok(manifest.includes(ledger.consumerPin.waeCargoRev), 'the Cargo pin must match the ledger');
    const packageJson = JSON.parse(readFileSync(path.join(root, 'package.json'), 'utf8')) as {
        devDependencies: Record<string, string>;
    };
    assert.equal(packageJson.devDependencies['@wae/wae'], ledger.consumerPin.waeNpm);
    const workflow = readFileSync(path.join(root, '.github', 'workflows', 'publish-npm.yml'), 'utf8');
    assert.ok(workflow.includes('pnpm exec wae native build'), 'the publish workflow must build through the workspace-frozen WAE tool');
    assert.ok(!workflow.includes('@wae/wae@0.0.6'), 'the publish workflow must not drift below the ledger pin');
});

test('every ledger corpus pointer resolves to a frozen corpus', () => {
    const raw = JSON.parse(readFileSync(path.join(root, 'documentation', 'features.json'), 'utf8')) as {
        systems: { corpus?: string }[];
        growth: { corpus?: string };
    };
    const pointers = raw.systems.map((row) => row.corpus).filter((value): value is string => value !== undefined);
    if (raw.growth.corpus !== undefined) pointers.push(raw.growth.corpus);
    assert.ok(pointers.length >= 9, 'every expanded system must ship a corpus pointer');
    for (const pointer of pointers) {
        const corpus = JSON.parse(readFileSync(path.join(root, pointer), 'utf8')) as { schema: string; cases: unknown[] };
        assert.equal('googology-fixture/1', corpus.schema, `${pointer} schema`);
        assert.ok(corpus.cases.length > 0, `${pointer} carries cases`);
    }
});
