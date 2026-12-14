import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';

import { EXAMPLE_IDS, exampleArtifacts, runExample, type ExampleId } from '../src/examples.js';
import { nativeBinding } from '../src/native.js';

const needsNative = { skip: nativeBinding() === undefined };

function expected(id: ExampleId): unknown {
    const url = new URL(`../../examples/${id}.expected.json`, import.meta.url);
    return JSON.parse(readFileSync(url, 'utf8')) as unknown;
}

/** Serializes a run result the way the published record writes exact integers. */
function asJson(value: unknown): unknown {
    return JSON.parse(JSON.stringify(value, (_key, item: unknown) => (typeof item === 'bigint' ? item.toString() : item))) as unknown;
}

for (const id of EXAMPLE_IDS) {
    test(`example ${id} matches its independent expectation`, needsNative, () => {
        const result = asJson(runExample(id));
        assert.deepEqual(result, expected(id));
    });

    test(`example ${id} publishes TeX and SVG from the same run`, needsNative, () => {
        const artifacts = exampleArtifacts(id);
        assert.deepEqual(asJson(artifacts.result), expected(id));
        assert.ok(artifacts.tex.includes('\\begin{aligned}'));
        assert.ok(artifacts.figures.length > 0);
        for (const figure of artifacts.figures) {
            assert.ok(figure.svg.startsWith('<svg'), `${figure.name} should be an SVG`);
        }
        assert.ok(artifacts.figures.some((figure) => figure.name === 'expansion'));
    });
}
