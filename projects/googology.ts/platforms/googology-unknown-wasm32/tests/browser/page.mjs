// Browser host for the WASM HTTP contract.
//
// The page imports the built package over HTTP, so the glue fetches
// `pkg/gog_wasm_bg.wasm` itself; a Node-only byte load would hide a broken
// MIME type or a missing payload. The status element carries the result for a
// human or a browser-driven check.
import {
    diagramBlock,
    diagramExpansion,
    diagramAbyss,
    diagramMountain,
    diagramReduction,
    drive,
    fs,
    growth,
    growthResume,
    loadGoogologyWasm,
    parse,
} from '../../src/index.js';
import { runEdgeContract } from '../contract-cases.mjs';

const status = document.querySelector('#status');
const detail = document.querySelector('#detail');

try {
    await loadGoogologyWasm();
    // 2^53 + 1 is not representable as a JS number, so a float round trip fails here.
    const exact = 9_007_199_254_740_993n;
    const observed = await fs({ system: 'cnf', term: 'ω', index: exact, budget: 1000n });
    if (observed.index !== exact) {
        throw new Error(`fs index came back as ${typeof observed.index} ${String(observed.index)}`);
    }
    const evaluated = await growth({ system: 'nat', term: '0', hierarchy: 'hardy', index: exact, budget: 1000n, steps: 100n });
    if (evaluated.status !== 'evaluated' || evaluated.value !== exact) {
        throw new Error(`growth returned ${String(evaluated.status)} ${String(evaluated.value)}`);
    }
    // The frozen object edge contract runs on this host too: the browser engine
    // must reach the same decisions and field paths as the Node bindings.
    const edgeResult = await runEdgeContract({
        rejectPrefix: 'wasm/argument-invalid: ',
        fs,
        parse,
        drive,
        growthResume,
    });
    // The whole figure family crosses the HTTP-loaded WASM boundary with the
    // same shapes as the Node addon: small, multi-row, wide-index, stop and block.
    const at = (summary, column, row) =>
        summary.cells.find((cell) => cell.column === column && cell.row === row)?.value;
    const parentAt = (summary, column, row) =>
        summary.parentRows.find((cell) => cell.column === column && cell.row === row)?.parent;
    const oneY = await diagramAbyss({ system: '1-y', term: '1,4,16' });
    if (
        oneY.summary.system !== '1-y' ||
        oneY.summary.cells.length !== 9 ||
        at(oneY.summary, 0, 2) !== '9' ||
        at(oneY.summary, 1, 1) !== '12' ||
        at(oneY.summary, 2, 0) !== '16' ||
        parentAt(oneY.summary, 1, 1) !== 0 ||
        !oneY.svg.includes('id="abyss-cell-2-0"') ||
        !oneY.svg.includes('>9</text>')
    ) {
        throw new Error(`1-y abyss came back malformed: ${JSON.stringify(oneY.summary.cells)}`);
    }
    const wy = await diagramAbyss({ system: 'w-y', term: '1,4,16' });
    const mountain = await diagramMountain({ system: 'w-y', term: '1,4,16' });
    if (mountain.summary.kind !== 'mountain' || mountain.summary.abyss.lanes.rows[3].label !== 'ω' ||
        !mountain.svg.includes('>ω²</text>') || !wy.svg.includes('>ω×2</text>') || mountain.svg === wy.svg) {
        throw new Error('the two orientations lost the ω-Y contour labels or used the same layout');
    }
    const wyColumn = wy.summary.cells
        .filter((cell) => cell.column === 2)
        .sort((a, b) => a.row - b.row)
        .map((cell) => cell.value)
        .join(',');
    if (
        wy.summary.system !== 'w-y' ||
        wyColumn !== '16,12,9,6,4,2,1' ||
        parentAt(wy.summary, 2, 3) !== 1 ||
        !wy.svg.includes('id="abyss-cell-3-2"') ||
        !wy.svg.includes('>6</text>')
    ) {
        throw new Error(`w-y abyss came back malformed: ${JSON.stringify(wy.summary.cells)}`);
    }
    const multi = await diagramAbyss({ system: 'bms', term: '(0,0)(1,1)(2,2)' });
    if (
        multi.summary.cells.length !== 6 ||
        at(multi.summary, 0, 1) !== '0' ||
        at(multi.summary, 1, 1) !== '1' ||
        at(multi.summary, 2, 1) !== '2' ||
        parentAt(multi.summary, 1, 0) !== 0 ||
        parentAt(multi.summary, 2, 0) !== 1 ||
        !/id="abyss-cell-1-2"[^>]*>2<\/text>/.test(multi.svg) ||
        !multi.svg.includes('id="abyss-leg-0-2"')
    ) {
        throw new Error('multi-row BM4 abyss is missing a row lane or parent cell');
    }
    const sampled = await diagramExpansion({
        system: 'cnf',
        samples: ['ω', 'ω·2'],
        source: 'ω^2',
        indices: [2n, exact],
        rules: [],
        stop: { code: 'budget/exhausted', message: 'stopped after the drawn samples', at_index: exact },
    });
    if (
        sampled.summary.steps[0].index !== 2n ||
        sampled.summary.steps[1].index !== exact ||
        sampled.summary.steps[2]?.status !== 'budget-exhausted' ||
        sampled.summary.truncated !== false ||
        sampled.summary.stop?.code !== 'budget/exhausted' ||
        !sampled.svg.includes(`[${exact}]`)
    ) {
        throw new Error('expansion figure lost a wide index, stop marker or range flag');
    }
    const trace = await diagramReduction({
        system: 'cnf',
        source: 'ω^2',
        steps: [
            { index: exact, from: 'ω^2', result: 'ω', rule: 'cnf/fundamental-sequence@1', status: 'expanded' },
            { index: exact, from: 'ω', status: 'cancelled' },
        ],
    });
    if (trace.summary.stop?.code !== 'operation/aborted' || trace.summary.steps.at(-1)?.status !== 'cancelled' || !trace.svg.includes('cancelled')) {
        throw new Error('continuous expansion lost the cancelled stop marker');
    }
    const blockFigure = await diagramBlock({
        system: 'prss',
        input: '1,2,3,3',
        record: {
            root: 1,
            activeRow: 0,
            width: 2,
            good: ['1'],
            bad: ['2', '3'],
            copies: 2n,
            removed: '3',
            added: ['2', '3', '2', '3'],
            delta: [],
            result: '1,2,3,2,3',
            candidates: [{ column: 1, value: '1', accepted: true, relation: 'less' }],
            ascended: [],
        },
    });
    if (
        blockFigure.summary.kind !== 'block' ||
        blockFigure.summary.edges !== 0 ||
        !blockFigure.svg.includes('>k=0</text>') ||
        !blockFigure.svg.includes('>k=1</text>') ||
        !/id="block-copy-1"[^>]*>3<\/text>/.test(blockFigure.svg) ||
        !/id="block-copy-3"[^>]*>3<\/text>/.test(blockFigure.svg) ||
        !/id="block-output-0"[^>]*>1<\/text>/.test(blockFigure.svg) ||
        !/id="block-output-2"[^>]*>3<\/text>/.test(blockFigure.svg) ||
        !/id="block-output-4"[^>]*>3<\/text>/.test(blockFigure.svg) ||
        blockFigure.svg.includes('block-delta-')
    ) {
        throw new Error('block figure lost the real copy or output columns, or invented a delta');
    }
    status.textContent = `wasm http contract ok ${String(observed.index)} (${edgeResult.length} edge cases, diagrams ok)`;
    status.dataset.status = 'ok';
} catch (error) {
    status.textContent = String(error);
    status.dataset.status = 'error';
    detail.textContent = error?.stack ?? '';
}
