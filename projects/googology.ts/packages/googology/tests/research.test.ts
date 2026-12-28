import assert from 'node:assert/strict';
import test from 'node:test';

import { RESEARCH_CASES, RESEARCH_NOTICE, researchCase } from '../src/research.js';
import { researchFigure } from '../src/research-figure.js';

test('every research record names its source, claim and open obligations', () => {
    assert.ok(RESEARCH_NOTICE.includes('not counterexamples'));
    for (const record of RESEARCH_CASES) {
        assert.ok(record.id.length > 0);
        assert.ok(record.sources.length > 0, `${record.id} needs a public source`);
        assert.ok(
            record.sources.some((source) => source.label === record.claim.source),
            `${record.id} needs the claim source in its source list`,
        );
        assert.ok(record.proofGaps.length > 0, `${record.id} needs at least one proof gap`);
        assert.ok(record.checklist.length > 0, `${record.id} needs a reproduction checklist`);
        assert.ok(record.notes.length > 0, `${record.id} needs a reading note`);
        if (record.firstDivergence !== undefined) {
            assert.ok(record.firstDivergence.evidence.length > 0, `${record.id} needs evidence for a divergence`);
        }
    }
});

test('a source-marked or blocked case does not claim a counterexample', () => {
    const lifting = researchCase('bms-three-row-lifting');
    assert.ok(lifting);
    assert.equal(lifting?.state, 'community-claim-unverified');
    assert.equal(lifting?.reproduction.status, 'computed-finite');
    assert.equal(lifting?.reproduction.blocker, undefined);
    assert.equal(lifting?.firstDivergence, undefined);
    assert.match(lifting?.claim.text ?? '', /Ω_ω/);

    for (const id of ['bms4-part6', 'bms4-part7']) {
        const record = researchCase(id);
        assert.ok(record);
        assert.equal(record?.state, 'source-marked-erroneous');
        assert.equal(record?.firstDivergence, undefined);
    }
});

test('the three-row copy model records the first constant-fold difference', () => {
    const record = researchCase('bms-three-row-lifting');
    assert.ok(record?.copyModel);
    const model = record.copyModel;
    assert.ok(model);
    assert.equal(model.column, '(2,1,0)');
    assert.deepEqual(
        model.copies.map((copy) => copy.column),
        ['(2,1,0)', '(3,2,0)', '(4,3,0)'],
    );
    assert.equal(model.constantFold.firstDifference.k, 1);
    assert.equal(model.constantFold.firstDifference.predicted, 1);
    assert.equal(model.constantFold.firstDifference.observed, 2);
    assert.equal(model.parentChain.status, 'exported-finite');
    assert.equal(model.ordinalParameter.status, 'open');

    const svg = researchFigure(record);
    assert.ok(svg);
    assert.ok(svg.startsWith('<svg'));
    assert.ok(svg.includes('(3,2,0)'));
    assert.ok(svg.includes('first difference at k=1, row 2'));
    assert.ok(svg.includes('The ordinal claim remains unproved.'));
    assert.ok(svg.includes('community claim (unverified)'));
    assert.ok(svg.includes('Finite BM4 engine exports the copy columns'));
});

test('implementation retractions stay separate from mathematical claims', () => {
    const implementation = researchCase('bms4-retraction');
    assert.ok(implementation);
    assert.equal(implementation?.state, 'implementation-retracted');
    assert.equal(implementation?.firstDivergence, undefined);
    assert.match(implementation?.reproduction.note ?? '', /does not establish/);

    const yseq = researchCase('yseq-parent-1212');
    assert.ok(yseq);
    assert.equal(yseq?.state, 'implementation-divergence-unreproduced');
    assert.equal(yseq?.input, '1, 2, 1, 2');
    assert.equal(yseq?.firstDivergence, undefined);
});
