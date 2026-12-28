// The per-system behaviour corpora must decide identically on the raw addon
// and on the TypeScript SDK surface. Expected values are frozen in
// documentation/fixtures/<system>.json and shared with the Rust tests and the
// cross-binding parity script.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import { nativeBinding } from '../src/native.js';

interface CorpusCase {
    readonly name: string;
    readonly op: string;
    readonly system?: string;
    readonly term?: string;
    readonly normalized?: string;
    readonly index?: number;
    readonly budget?: number;
    readonly right?: string | { system?: string; term: string };
    readonly from?: string | { system?: string; term: string };
    readonly to?: string;
    readonly require?: string;
    readonly copies?: number;
    readonly hierarchy?: string;
    readonly basis?: string;
    readonly splits?: readonly number[];
    readonly result?: string;
    readonly relation?: string;
    readonly value?: string;
    readonly status?: string;
    readonly code?: string;
    readonly bridge?: string;
    readonly selectedBasis?: string;
    readonly error?: string;
}

const here = path.dirname(fileURLToPath(import.meta.url));
function findRoot(start: string): string {
    let current = start;
    for (let depth = 0; depth < 8; depth += 1) {
        try {
            readFileSync(path.join(current, 'documentation', 'fixtures', 'veblen.json'));
            return current;
        } catch {
            current = path.dirname(current);
        }
    }
    throw new Error('could not locate the repository root that owns documentation/fixtures');
}

const root = findRoot(here);
const addon = nativeBinding();
const needsNative = { skip: addon === undefined };

const systems = ['veblen', 'bocf', 'mocf', 'hydra', 'goodstein', 'pss', 'prss', '1y', 'wy', 'growth'];

function loadCorpus(name: string): { system: string; cases: CorpusCase[] } {
    return JSON.parse(readFileSync(path.join(root, 'documentation', 'fixtures', `${name}.json`), 'utf8')) as {
        system: string;
        cases: CorpusCase[];
    };
}

const statusDefaults: Record<string, string> = {
    fs: 'expanded',
    compare: 'decided',
    rank: 'exact',
    step: 'stepped',
    convert: 'converted',
    growth: 'evaluated',
    resume: 'evaluated',
};

function operand(defaultSystem: string, value: string | { system?: string; term: string }): { system: string; term: string } {
    return typeof value === 'string' ? { system: defaultSystem, term: value } : { system: value.system ?? defaultSystem, term: value.term };
}

function runCase(defaultSystem: string, caseSpec: CorpusCase): Record<string, unknown> {
    const system = caseSpec.system ?? defaultSystem;
    switch (caseSpec.op) {
        case 'parse':
            return { normalized: addon!.parse({ operand: { system, term: caseSpec.term! } }).normalized };
        case 'parseTree':
            return { normalized: addon!.parse_tree({ operand: { system, term: caseSpec.term! } }).normalized };
        case 'fs': {
            const report = addon!.fs({ system, term: caseSpec.term!, index: BigInt(caseSpec.index!), budget: BigInt(caseSpec.budget ?? 1_000_000) });
            return { status: report.status, result: report.result, code: report.reason?.code };
        }
        case 'compare': {
            const report = addon!.compare({ left: { system, term: caseSpec.term! }, right: operand(system, caseSpec.right!) });
            return { status: report.status, relation: report.relation, code: report.reason?.code, bridge: report.bridge?.id };
        }
        case 'rank': {
            const report = addon!.rank({ system, term: caseSpec.term! });
            return { status: report.status, value: report.value, code: report.reason?.code };
        }
        case 'step': {
            const report = addon!.step({ system, term: caseSpec.term!, copies: caseSpec.copies === undefined ? undefined : BigInt(caseSpec.copies) });
            return { status: report.status, result: report.result };
        }
        case 'convert': {
            const report = addon!.convert({ from: operand(system, caseSpec.from ?? caseSpec.term!), to: caseSpec.to!, require: caseSpec.require });
            return { status: report.status, result: report.result?.normalized, relation: report.relation, bridge: report.bridge?.id };
        }
        case 'growth': {
            const report = addon!.growth({ system, term: caseSpec.term!, hierarchy: caseSpec.hierarchy!, index: BigInt(caseSpec.index!), budget: BigInt(caseSpec.budget ?? 100_000), basis: caseSpec.basis });
            return { status: report.status, value: report.value, code: report.reason?.code, basis: report.basis };
        }
        case 'resume': {
            const request = { system, term: caseSpec.term!, hierarchy: caseSpec.hierarchy!, index: BigInt(caseSpec.index!), budget: BigInt(caseSpec.budget ?? 100_000) };
            const splits = caseSpec.splits!.map((split) => (split === 0 ? undefined : BigInt(split)));
            let report = addon!.growth({ ...request, steps: splits[0] });
            for (const split of splits.slice(1)) {
                assert.ok(report.state, `${caseSpec.name}: a running report carries a resume state`);
                report = addon!.growth_resume({ state: report.state, budget: request.budget, steps: split });
            }
            const oneShot = addon!.growth(request);
            assert.equal(oneShot.status, report.status, `${caseSpec.name}: the split chain must match the one-shot status`);
            assert.equal(String(oneShot.value), String(report.value), `${caseSpec.name}: the split chain must match the one-shot value`);
            return { status: report.status, value: report.value };
        }
        default:
            throw new Error(`unknown corpus op ${caseSpec.op}`);
    }
}

function checkCase(caseSpec: CorpusCase, decision: Record<string, unknown>): void {
    if (caseSpec.error !== undefined) {
        assert.fail(`${caseSpec.name}: must be rejected`);
    }
    assert.equal(caseSpec.status ?? statusDefaults[caseSpec.op], decision.status, `${caseSpec.name}: status`);
    if (caseSpec.normalized !== undefined) assert.equal(caseSpec.normalized, decision.normalized, `${caseSpec.name}: normalized`);
    if (caseSpec.code !== undefined) assert.equal(caseSpec.code, decision.code, `${caseSpec.name}: reason code`);
    if (caseSpec.result !== undefined) assert.equal(caseSpec.result, decision.result, `${caseSpec.name}: result`);
    if (caseSpec.relation !== undefined) assert.equal(caseSpec.relation, decision.relation, `${caseSpec.name}: relation`);
    if (caseSpec.value !== undefined) assert.equal(caseSpec.value, String(decision.value), `${caseSpec.name}: value`);
    if (caseSpec.bridge !== undefined) assert.equal(caseSpec.bridge, decision.bridge, `${caseSpec.name}: bridge`);
    if (caseSpec.selectedBasis !== undefined) assert.equal(caseSpec.selectedBasis, decision.basis, `${caseSpec.name}: basis`);
}

for (const system of systems) {
    test(`the addon decides every shared ${system} case`, needsNative, () => {
        const corpus = loadCorpus(system);
        let normal = 0;
        let stopped = 0;
        let rejected = 0;
        for (const caseSpec of corpus.cases) {
            if (caseSpec.error !== undefined) {
                assert.throws(
                    () => runCase(corpus.system, caseSpec),
                    (error: { code: string }) => error.code === caseSpec.error,
                    caseSpec.name,
                );
                rejected += 1;
                continue;
            }
            const decision = runCase(corpus.system, caseSpec);
            checkCase(caseSpec, decision);
            if (caseSpec.status !== undefined || caseSpec.code !== undefined) stopped += 1;
            else normal += 1;
        }
        assert.ok(normal >= 1, `${system}: at least one normal case`);
        assert.ok(stopped >= 1, `${system}: at least one boundary or stopped case`);
        assert.ok(rejected >= 1, `${system}: at least one rejection`);
    });
}
