import assert from 'node:assert/strict';
import test from 'node:test';

import { abyss, block, expansion, reduction } from '../src/diagram.js';
import { bms, cnf, pss, prss, zeroY } from '../src/systems.js';
import { ExpansionTrace } from '../src/terms.js';
import * as service from '../src/service.js';

test('prss parses, compares, expands and keeps its own block record', () => {
    const term = prss.parse('1,2,3,3');
    assert.equal(term.system, 'prss');
    const order = prss.parse('1,2,1').compare(prss.parse('1,2,3'));
    assert.equal(order.status, 'decided');
    assert.equal(order.order, 'less');
    const sampling = term.fundamentalSequence().sample({ take: 2 });
    assert.equal(sampling.entries[0]?.term.text, '1,2,3');
    assert.equal(sampling.entries[1]?.term.text, '1,2,3,2,3');
    const record = sampling.entries[0]?.block;
    assert.ok(record, 'the prss sample entry carries its own block record');
    assert.equal(record.root, 1);
    assert.equal(record.activeRow, 0);
    assert.equal(record.width, 2);
    assert.deepEqual(record.bad, ['2', '3']);
    assert.equal(record.copies, 1n);
    assert.equal(record.removed, '3');
    assert.equal(record.result, '1,2,3');
    assert.throws(() => prss.parse('1,3'), (error: unknown) => {
        return (error as { code?: string }).code === 'prss/out-of-domain';
    });
    assert.throws(() => prss.parse('2,3'), (error: unknown) => {
        return (error as { code?: string }).code === 'prss/out-of-domain';
    });
    const rank = service.rank('prss', '1,2,3');
    assert.equal(rank.status, 'exact');
    assert.equal(rank.value, 'ω^ω');
    const noncanonical = service.rank('prss', '1,1,2');
    assert.equal(noncanonical.status, 'undecided');
    assert.equal(noncanonical.reason?.code, 'rule/unavailable');
});

test('prss block figure draws the aligned input, copy and output rows', () => {
    const sampling = prss.parse('1,2,3,3').fundamentalSequence().sample({ take: 1 });
    const entry = sampling.entries[0]!;
    const record = entry.block!;
    const figure = block('prss', sampling.source.text, record);
    assert.equal(figure.summary.kind, 'block');
    assert.equal(figure.summary.system, 'prss');
    assert.equal(figure.summary.block?.root, 1);
    assert.match(figure.svg, /id="block-row-0"[^>]*>input</);
    assert.match(figure.svg, /id="block-row-1"[^>]*>copy</);
    assert.match(figure.svg, /id="block-row-2"[^>]*>output</);
    assert.match(figure.svg, /id="block-output-2"[^>]*>3</);
    assert.doesNotMatch(figure.svg, /final read-back:|root-divider|boundary-root/);
});

test('a prss mountain points out the nearest-smaller parent row', () => {
    const figure = abyss(prss.parse('1,2,3,3'));
    assert.equal(figure.summary.system, 'prss');
    assert.deepEqual(figure.summary.parentRows?.map((line) => line[0]), [null, 0, 1, 1]);
    assert.deepEqual(figure.summary.cells, [['1'], ['2'], ['3'], ['3']]);
    assert.equal(figure.summary.abyss?.view, 'positions');
    assert.match(figure.svg, /id="abyss-leg-0-3"/);
    assert.doesNotMatch(figure.svg, /column-3-parent|each row is a lane|legend-/);
});

test('a pss mountain shows both parent rows and a non-zero shift on the active row', () => {
    const term = pss.parse('(0,0)(1,1)(2,1)');
    const figure = abyss(term);
    assert.equal(figure.summary.system, 'pss');
    assert.deepEqual(figure.summary.cells?.[2], ['2', '1']);
    assert.deepEqual(figure.summary.parentRows?.[2], [1, 0]);
    assert.match(figure.svg, /id="abyss-leg-0-2"/);
    assert.match(figure.svg, /id="abyss-leg-1-2"/);
    assert.match(figure.svg, /id="abyss-depth-0"[^>]*>0</);
    assert.match(figure.svg, /id="abyss-depth-1"[^>]*>1</);
    assert.doesNotMatch(figure.svg, /r0:p=1 r1:p=0|legend-/);
    const entry = term.fundamentalSequence().sample({ take: 1 }).entries[0]!;
    const record = entry.block!;
    assert.equal(record.activeRow, 1);
    assert.equal(record.root, 0);
    assert.deepEqual(record.delta, ['2', '0']);
    const blockFigure = block('pss', term.text, record);
    assert.equal(blockFigure.summary.activeRow, 1);
    assert.match(blockFigure.svg, /id="block-row-1"[^>]*>copy</);
    assert.doesNotMatch(blockFigure.svg, /Delta per row/);
});

test('a zero-y mountain labels the executable numeric word separately from standard-domain membership', () => {
    const figure = abyss(zeroY.parse('1,3,5'));
    assert.equal(figure.summary.system, '0-y');
    assert.equal(figure.summary.cells?.[2]?.[0], '5');
    assert.deepEqual(figure.summary.parentRows?.[2], [1, 0]);
    assert.doesNotMatch(figure.svg, /does not assert standard generative-domain/);
});

test('a multi-row BM4 mountain has one lane per row and per-row parents', () => {
    const figure = abyss(bms.parse('(0,0)(1,1)(2,2)'));
    assert.equal(figure.summary.system, 'bms');
    assert.ok(figure.summary.rules.some((rule) => rule.id === 'bms/syntax@2'), 'multi-row figures cite the @2 rule');
    assert.deepEqual(
        figure.summary.rules.map((rule) => rule.id).sort(),
        ['bms/fundamental-sequence@2', 'bms/order@2', 'bms/syntax@2'],
    );
    assert.equal(figure.summary.activeRow, 1);
    assert.equal(figure.summary.nodes, 6);
    assert.equal(figure.summary.edges, 4);
    assert.deepEqual(figure.summary.cells, [
        ['0', '0'],
        ['1', '1'],
        ['2', '2'],
    ]);
    assert.deepEqual(figure.summary.parentRows?.map((line) => line[1]), [null, 0, 1]);
    assert.match(figure.svg, /abyss-cell-1-2/);
    assert.match(figure.svg, /id="abyss-active-row"/);
    assert.doesNotMatch(figure.svg, /active row [0-9]/);
});

test('a multi-row BM4 sample and block figure carry the actual @2 fundamental-sequence rule', () => {
    const sampling = bms.parse('(0,0)(1,1)(2,2)').fundamentalSequence().sample({ indices: [2n] });
    const entry = sampling.entries[0]!;
    assert.equal(entry.rule, 'bms/fundamental-sequence@2');
    const expansionFigure = expansion(sampling);
    assert.deepEqual(
        expansionFigure.summary.rules.map((rule) => rule.id).sort(),
        ['bms/fundamental-sequence@2', 'bms/order@2', 'bms/syntax@2'],
    );
    assert.equal(expansionFigure.summary.steps?.[0]?.rule, 'bms/fundamental-sequence@2');
    const split = entry.bms!;
    assert.ok(split, 'the sample entry carries the BM4 split');
    assert.equal(split.root, 1);
    assert.equal(split.activeRow, 1);
    assert.equal(split.copies, 3n);
    assert.ok((split.ascended?.length ?? 0) > 0, 'the block record carries the ascension cells');
    const record = {
        rule: entry.rule,
        root: split.root,
        ...(split.activeRow === undefined ? {} : { activeRow: split.activeRow }),
        good: [...split.good],
        bad: [...split.bad],
        copies: split.copies,
        added: [...split.added],
        delta: [...(split.delta ?? [])],
        ascended: [...(split.ascended ?? [])],
        result: split.result,
        candidates: [],
    };
    const blockFigure = block('bms', sampling.source.text, record);
    assert.deepEqual(
        blockFigure.summary.rules.map((rule) => rule.id).sort(),
        ['bms/fundamental-sequence@2', 'bms/order@2', 'bms/syntax@2'],
    );
    assert.equal(blockFigure.summary.activeRow, 1);
    assert.equal(blockFigure.summary.block?.rule, 'bms/fundamental-sequence@2');
    assert.equal(blockFigure.summary.block?.activeRow, 1);
    assert.equal(blockFigure.summary.block?.copies, 3n);
    assert.deepEqual(blockFigure.summary.block?.ascended, record.ascended);
    assert.match(blockFigure.svg, /id="block-row-1"[^>]*>copy</);
    assert.doesNotMatch(blockFigure.svg, /rule:|final read-back:|Delta per row/);
});

test('sample figure keeps original non-contiguous and wide observation indices through the public entry', () => {
    const exact = 9_007_199_254_740_993n;
    const sampled = zeroY.parse('1,3,5').fundamentalSequence().sample({ indices: [2n, 7n] });
    assert.deepEqual(sampled.entries.map((entry) => entry.index), [2n, 7n]);
    const figure = expansion(sampled);
    assert.deepEqual(figure.summary.steps?.map((step) => step.index), [2n, 7n]);
    assert.equal(figure.summary.drawn.from, 2n);
    assert.equal(figure.summary.drawn.to, 7n);
    assert.equal(figure.summary.drawn.count, 2);
    assert.match(figure.svg, /\[2\]/);
    assert.match(figure.svg, /\[7\]/);
    assert.doesNotMatch(figure.svg, /\[1\]/);

    const wide = expansion(cnf.parse('ω^2').fundamentalSequence().sample({ indices: [exact] }));
    assert.equal(wide.summary.steps?.[0]?.index, exact);
    assert.equal(wide.summary.drawn.from, exact);
    assert.match(wide.svg, new RegExp(`\\[${exact}\\]`));
});

test('cancelled and resource-limit stops stay distinct and TeX names them', () => {
    const trace = new ExpansionTrace('cnf', 'cnf@1', 'ω^2', [
        { index: 4n, from: 'ω^2', result: 'ω', rule: 'cnf/fundamental-sequence@1', status: 'expanded' },
        { index: 4n, from: 'ω', status: 'cancelled' },
    ]);
    const figure = reduction(trace);
    assert.equal(figure.summary.truncated, false);
    assert.equal(figure.summary.stop?.code, 'operation/aborted');
    assert.equal(figure.summary.steps?.[(figure.summary.steps?.length ?? 0) - 1]?.status, 'cancelled');
    assert.match(figure.svg, /× cancelled/);
    assert.match(trace.toTex(), /cancelled/);

    const limited = reduction(
        new ExpansionTrace('cnf', 'cnf@1', 'ω^2', [
            { index: 0n, from: 'ω^2', status: 'resource-limit' },
        ]),
    );
    assert.equal(limited.summary.stop?.code, 'resource/output-limit');
    assert.match(limited.svg, /× limit/);
    assert.doesNotMatch(limited.svg, /legend-|truncated-note/);
});

test('undefined expansion figures are rejected for systems without a fundamental sequence', () => {
    for (const system of ['nat', 'goodstein'] as const) {
        assert.throws(
            () => service.diagramExpansion(system, ['1'], '1', undefined, []),
            (error: { code?: string }) => error.code === 'diagram/unsupported',
        );
    }
    assert.throws(
        () => service.diagramReduction('nat', '1', []),
        (error: { code?: string }) => error.code === 'diagram/unsupported',
    );
});

test('a 0-y abyss keeps the height-zero first column as a node', () => {
    const figure = abyss(zeroY.parse('1,2'));
    assert.deepEqual(figure.summary.cells, [['1', '1'], ['2', '1']]);
    assert.deepEqual(figure.summary.parentRows, [[null], [0]]);
    assert.equal(figure.summary.nodes, 4);
    assert.equal(figure.summary.edges, 1);
    assert.match(figure.svg, /id="abyss-cell-0-0"/);
    assert.match(figure.svg, /id="abyss-cell-0-1"/);
    assert.match(figure.svg, /id="abyss-depth-0"/);
    assert.equal(figure.summary.kind, 'abyss');
    assert.equal(figure.summary.abyss?.view, 'numbers');
});

test('a 0-y block figure separates candidate relation and tape moments', () => {
    const sampling = zeroY.parse('1,2,5,3').fundamentalSequence().sample({ indices: [1n] });
    const entry = sampling.entries[0]!;
    assert.deepEqual(entry.block?.candidates, [
        { column: 4, value: '5', accepted: false, relation: 'greater' },
        { column: 3, value: '2', accepted: true, relation: 'less' },
    ]);
    const figure = block('0-y', sampling.source.text, entry.block!);
    assert.equal(figure.summary.kind, 'block');
    assert.deepEqual(figure.summary.block?.candidates, entry.block?.candidates);
    assert.match(figure.svg, /id="block-row-0"[^>]*>input</);
    assert.match(figure.svg, /id="block-row-1"[^>]*>copy</);
    assert.match(figure.svg, /id="block-row-2"[^>]*>output</);
    assert.match(figure.svg, /id="block-output-4"[^>]*>5</);
    assert.match(figure.svg, /id="block-input-0"[^>]*>1</);
    assert.match(figure.svg, /id="block-input-3"[^>]*>3</);
    assert.match(figure.svg, /id="block-copy-0"[^>]*>2</);
    assert.match(figure.svg, /id="block-copy-1"[^>]*>5</);
    assert.match(figure.svg, /id="block-removed-pending"/);
    assert.doesNotMatch(figure.svg, /id="block-removed-3"/);
    assert.doesNotMatch(figure.svg, /greater than target|smaller than target|post-copy tape|before the last copy|evaluated before/);
    assert.doesNotMatch(figure.svg, /legend-|candidate-|rule-card|final read-back:/);
});

test('0-y reads the final pending tail separately from the input and validates the head', () => {
    const source = zeroY.parse('1,3,5');
    const record = source.fundamentalSequence().sample({ indices: [2n] }).entries[0]!.block!;
    const figure = block('0-y', source.text, record);
    assert.equal(figure.summary.edges, 0);
    assert.match(figure.svg, /id="block-input-2"[^>]*>5</);
    assert.match(figure.svg, /id="block-pending"[^>]*>11</);
    assert.match(figure.svg, /id="block-copy-2"[^>]*>7</);
    assert.match(figure.svg, /id="block-copy-3"[^>]*>9</);
    assert.doesNotMatch(figure.svg, /equal to target|candidate-|not drawn as a parent edge|final read-back:/);
    assert.throws(() => block('0-y', source.text, { ...record, head: '(42)' }), /tape contradicts/);
    assert.throws(() => block('0-y', record.result, record), /output length/);
});

test('zero-y sampling record carries its block record and continuous reduction stops visibly', () => {
    const sampling = zeroY.parse('1,3,5').fundamentalSequence().sample({ take: 3 });
    assert.equal(sampling.entries[0]?.term.text, '1,3');
    assert.equal(sampling.entries[1]?.term.text, '1,3,4,6');
    assert.equal(sampling.entries[2]?.term.text, '1,3,4,6,7,9');
    const entry = sampling.entries[1]!;
    assert.equal(entry.block?.root, 0);
    assert.equal(entry.block?.activeRow, 1);
    assert.deepEqual(entry.block?.candidates, [
        { column: 3, value: '2', accepted: false, relation: 'equal' },
        { column: 2, value: '1', accepted: true, relation: 'less' },
    ]);
    const blockFigure = block('0-y', sampling.source.text, entry.block!);
    assert.equal(blockFigure.summary.edges, 0, 'block diagrams do not draw candidate lists as edges');
    assert.deepEqual(blockFigure.summary.block?.candidates, entry.block?.candidates);
    assert.match(blockFigure.svg, /id="block-output-3"[^>]*>6</);
    assert.doesNotMatch(blockFigure.svg, /equal to target|candidate-|not drawn as a parent edge|final read-back:/);
    const trace = zeroY.parse('1,3,5').reduction({ take: 1 });
    const figure = reduction(trace);
    assert.equal(figure.summary.mode, 'continuous');
});