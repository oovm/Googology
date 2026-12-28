import assert from 'node:assert/strict';
import test from 'node:test';

import { CATALOG, CATALOG_LAYERS, NotationCatalog } from '../src/catalog.js';

test('the catalog covers all requested families and schemes', () => {
    assert.equal(CATALOG.families().length, 9);
    assert.ok(CATALOG.schemes().length >= 75);
    const families = new Set(CATALOG.families().map((item) => item.id));
    for (const id of [
        'basic-ordinal',
        'ocf',
        'sequence-hydra',
        'matrix',
        'y-sequence',
        'reflection',
        'projection',
        'worm-cutting',
        'large-number',
    ]) {
        assert.ok(families.has(id), `missing family ${id}`);
    }
    for (const scheme of CATALOG.schemes()) {
        assert.ok(scheme.version.length > 0, `${scheme.id} needs a version`);
        assert.ok(scheme.scope.length > 0, `${scheme.id} needs a scope`);
        assert.ok(scheme.sources.length > 0, `${scheme.id} needs a source`);
        assert.equal(Object.keys(scheme.layers).length, CATALOG_LAYERS.length);
    }
});

test('planned and partial schemes do not claim executable expansion', () => {
    for (const scheme of CATALOG.schemes()) {
        if (!['cnf', 'veblen', 'hydra', 'bms', 'prss'].includes(scheme.id)) {
            assert.notEqual(scheme.layers.expand, 'supported', `${scheme.id} must not claim expansion`);
        }
    }
    const veblen = CATALOG.scheme('veblen');
    assert.ok(veblen);
    assert.equal(veblen.layers.expand, 'supported');
    assert.equal(veblen.layers.termination, 'evidence-gap');
    const bms = CATALOG.scheme('bms');
    assert.ok(bms);
    assert.equal(bms.layers.expand, 'supported');
    assert.equal(bms.layers.termination, 'evidence-gap');
    assert.equal(bms.layers.ordinal, 'partial');
    assert.equal(bms.layers.convert, 'partial');
    assert.equal(CATALOG.scheme('bm33')?.family, 'matrix');
    assert.equal(CATALOG.scheme('pss')?.family, 'matrix');
    assert.equal(CATALOG.scheme('pss')?.layers.compare, 'partial');
    assert.equal(CATALOG.scheme('pss')?.layers.expand, 'partial');
    assert.equal(CATALOG.scheme('pss')?.layers.ordinal, 'not-supported');
    assert.equal(CATALOG.scheme('pss')?.layers.convert, 'partial');
    assert.equal(CATALOG.scheme('0-y')?.family, 'y-sequence');
    assert.equal(CATALOG.scheme('1-y')?.family, 'y-sequence');
    assert.equal(CATALOG.scheme('1-y')?.layers.expand, 'partial');
    assert.equal(CATALOG.scheme('w-y')?.family, 'y-sequence');
    assert.equal(CATALOG.scheme('w-y')?.layers.expand, 'partial');
    assert.equal(CATALOG.scheme('bocf')?.family, 'ocf');
    assert.equal(CATALOG.scheme('bocf')?.layers.compare, 'supported');
    assert.equal(CATALOG.scheme('bocf')?.layers.expand, 'partial');
    assert.equal(CATALOG.scheme('mocf')?.family, 'ocf');
    assert.equal(CATALOG.scheme('mocf')?.layers.compare, 'supported');
    assert.equal(CATALOG.scheme('mocf')?.layers.expand, 'partial');
    assert.equal(CATALOG.scheme('mocf')?.layers.convert, 'partial');
    assert.equal(CATALOG.scheme('hydra')?.family, 'sequence-hydra');
    assert.equal(CATALOG.scheme('hydra')?.layers.compare, 'supported');
    assert.equal(CATALOG.scheme('hydra')?.layers.expand, 'supported');
    assert.equal(CATALOG.scheme('hydra')?.layers.convert, 'supported');
    assert.equal(CATALOG.scheme('hydra')?.layers.diagram, 'supported');
    assert.equal(CATALOG.scheme('prss')?.layers.expand, 'supported');
    assert.equal(CATALOG.scheme('prss')?.layers.ordinal, 'partial');
    assert.equal(CATALOG.scheme('prss')?.layers.convert, 'partial');
    assert.equal(CATALOG.scheme('prss')?.layers.diagram, 'supported');
    assert.equal(CATALOG.scheme('pss')?.layers.diagram, 'supported');
    assert.equal(CATALOG.scheme('0-y')?.layers.diagram, 'supported');
    assert.equal(CATALOG.scheme('bms')?.layers.diagram, 'supported');
    assert.equal(CATALOG.scheme('bms')?.layers.export, 'supported');
    assert.equal(CATALOG.scheme('bocf')?.layers.diagram, 'partial');
    assert.equal(CATALOG.scheme('mocf')?.layers.diagram, 'partial');
    assert.equal(CATALOG.scheme('fgh')?.layers.syntax, 'supported');
    assert.equal(CATALOG.scheme('hardy')?.family, 'large-number');
    assert.equal(CATALOG.scheme('hardy')?.layers.syntax, 'supported');
    assert.equal(CATALOG.scheme('hardy')?.layers.compare, 'not-supported');
    assert.equal(CATALOG.scheme('sgh')?.layers.syntax, 'supported');
    assert.equal(CATALOG.scheme('goodstein')?.layers.compare, 'supported');
    assert.equal(CATALOG.scheme('goodstein')?.layers.expand, 'not-supported');
    assert.equal(CATALOG.scheme('goodstein')?.layers.convert, 'supported');
});

test('the registry rejects duplicate family and scheme ids', () => {
    const catalog = new NotationCatalog([]);
    const family = CATALOG.families()[0];
    assert.ok(family);
    catalog.register(family);
    assert.throws(() => catalog.register(family), /duplicate notation family/);
});
