import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync } from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

import { block } from '../src/diagram.js';
import { oneY, omegaY } from '../src/systems.js';

function repositoryRoot(): string {
    let current = path.dirname(fileURLToPath(import.meta.url));
    for (let depth = 0; depth < 8; depth += 1) {
        if (existsSync(path.join(current, 'documentation', 'features.json'))) return current;
        current = path.dirname(current);
    }
    throw new Error('could not locate the repository root');
}

function cliPath(): string {
    return path.join(repositoryRoot(), 'projects', 'googology.ts', 'packages', 'googology', 'dist', 'cli.js');
}

function run(args: readonly string[]) {
    return spawnSync(process.execPath, [cliPath(), ...args], { encoding: 'utf8' });
}

test('1-y samples carry the real input copy output block record', () => {
    const sampling = oneY.parse('1,3,5').fundamentalSequence().sample({ take: 2 });
    const entry = sampling.entries[1]!;
    assert.equal(entry.index, 1n);
    assert.equal(entry.term.text, '1,3,4,7');
    const record = entry.block;
    assert.ok(record, '1-y sample carries a block record');
    assert.equal(record.rule, '1-y/fundamental-sequence@1');
    assert.equal(record.root, 0);
    assert.equal(record.activeRow, 0);
    assert.equal(record.width, 2);
    assert.deepEqual(record.good, []);
    assert.deepEqual(record.bad, ['1', '3']);
    assert.equal(record.copies, 1n);
    assert.equal(record.removed, '5');
    assert.deepEqual(record.added, ['4', '7']);
    assert.equal(record.result, '1,3,4,7');

    const figure = block('1-y', '1,3,5', record);
    assert.equal(figure.summary.kind, 'block');
    assert.equal(figure.summary.system, '1-y');
    assert.equal(figure.summary.block?.copies, 1n);
    assert.match(figure.svg, /id="block-row-0"[^>]*>input</);
    assert.match(figure.svg, /id="block-row-1"[^>]*>copy</);
    assert.match(figure.svg, /id="block-row-2"[^>]*>output</);
});

test('w-y block records and explicit legBasedAscension variant use separate rule versions', () => {
    const defaultEntry = omegaY.parse('1,4,16').fundamentalSequence().sample({ indices: [1n] }).entries[0]!;
    assert.equal(defaultEntry.term.text, '1,4,15,57');
    const defaultRecord = defaultEntry.block!;
    assert.equal(defaultRecord.rule, 'w-y/fundamental-sequence@1');
    assert.equal(defaultRecord.root, 0);
    assert.equal(defaultRecord.width, 2);
    assert.deepEqual(defaultRecord.good, []);
    assert.deepEqual(defaultRecord.bad, ['1', '4']);
    assert.equal(defaultRecord.copies, 1n);
    assert.equal(defaultRecord.removed, '16');
    assert.deepEqual(defaultRecord.added, ['15', '57']);
    assert.equal(defaultRecord.result, '1,4,15,57');

    const variant = omegaY.parse('1,2,4,5,4').fundamentalSequence({ legBasedAscension: true }).sample({ indices: [1n] });
    const variantEntry = variant.entries[0]!;
    assert.equal(variantEntry.term.text, '1,2,4,5,3,5,6');
    const variantRecord = variantEntry.block!;
    assert.equal(variantRecord.rule, 'w-y/fundamental-sequence@2');
    assert.equal(variantRecord.root, 1);
    assert.equal(variantRecord.width, 3);
    assert.deepEqual(variantRecord.good, ['1']);
    assert.deepEqual(variantRecord.bad, ['2', '4', '5']);
    assert.equal(variantRecord.copies, 1n);
    assert.equal(variantRecord.removed, '4');
    assert.deepEqual(variantRecord.added, ['3', '5', '6']);
    assert.equal(variantRecord.result, '1,2,4,5,3,5,6');

    const figure = block('w-y', '1,2,4,5,4', variantRecord);
    assert.equal(figure.summary.kind, 'block');
    assert.equal(figure.summary.system, 'w-y');
    assert.ok(
        figure.summary.rules.some((rule) => rule.id === 'w-y/fundamental-sequence@2'),
        'the block figure cites the variant rule version',
    );
    assert.ok(!figure.summary.rules.some((rule) => rule.id === 'w-y/fundamental-sequence@1'));
});

test('legBasedAscension is rejected outside w-y and the official variant corpus matches', () => {
    assert.throws(
        () => oneY.parse('1,3,5').fundamentalSequence({ legBasedAscension: true }),
        (error: unknown) => (error as { code?: string }).code === 'input/out-of-domain',
    );
    const corpus: readonly [string, bigint, string][] = [
        ['1,4,16', 1n, '1,4,15,57'],
        ['1,4,16', 2n, '1,4,15,57,230,1011'],
        ['1,2,4,5,4', 1n, '1,2,4,5,3,5,6'],
        ['1,2,4,5,4,4', 1n, '1,2,4,5,4,3,5,6,5'],
        ['1,1,2,4,5,4', 1n, '1,1,2,4,5,3,5,6'],
        ['1,4,16,18,17,16,18', 1n, '1,4,16,18,17,16,17,21,37,55,72,88'],
    ];
    // Independent sources checked so far agree on this corpus; no differing value
    // has been found yet, so this test reports the shared-value range only.
    for (const [text, index, expected] of corpus) {
        const base = omegaY.parse(text);
        assert.equal(base.fundamentalSequence().at(index).text, expected, `${text}[${index}] default`);
        const variant = omegaY.parse(text).fundamentalSequence({ legBasedAscension: true });
        assert.equal(variant.at(index).text, expected, `${text}[${index}] legBasedAscension=true`);
    }
});

test('CLI fs and draw expose the variant and direct block figures', () => {
    const fs = run(['--json', 'fs', 'w-y:1,2,4,5,4', '--index', '1', '--leg-based-ascension']);
    assert.equal(fs.status, 0, fs.stderr);
    const view = JSON.parse(fs.stdout) as { result?: string; rules: { id: string }[] };
    assert.equal(view.result, '1,2,4,5,3,5,6');
    assert.ok(view.rules.some((rule) => rule.id === 'w-y/fundamental-sequence@2'));
    assert.ok(!view.rules.some((rule) => rule.id === 'w-y/fundamental-sequence@1'));

    const wrongSystem = run(['fs', '1-y:1,3,5', '--leg-based-ascension']);
    assert.equal(wrongSystem.status, 2);
    assert.match(wrongSystem.stderr, /cli\/invalid-option/);

    const oneYBlock = run(['--json', 'draw', '1-y:1,3,5', '--kind', 'block', '--index', '1']);
    assert.equal(oneYBlock.status, 0, oneYBlock.stderr);
    const oneYFigure = JSON.parse(oneYBlock.stdout) as {
        block?: { root?: number; copies?: string; removed?: string; added?: string[] };
    };
    assert.equal(oneYFigure.block?.root, 0);
    assert.equal(oneYFigure.block?.copies, '1');
    assert.equal(oneYFigure.block?.removed, '5');
    assert.deepEqual(oneYFigure.block?.added, ['4', '7']);

    const variantBlock = run([
        '--json',
        'draw',
        'w-y:1,2,4,5,4',
        '--kind',
        'block',
        '--index',
        '1',
        '--leg-based-ascension',
    ]);
    assert.equal(variantBlock.status, 0, variantBlock.stderr);
    const variantFigure = JSON.parse(variantBlock.stdout) as {
        block?: { removed?: string; added?: string[] };
        rules: { id: string }[];
    };
    assert.equal(variantFigure.block?.removed, '4');
    assert.deepEqual(variantFigure.block?.added, ['3', '5', '6']);
    assert.ok(variantFigure.rules.some((rule) => rule.id === 'w-y/fundamental-sequence@2'));
});