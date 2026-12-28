/**
 * Deterministic research figure.
 *
 * This is a schematic of a transcribed copy model, not a rule-derived
 * expansion figure. It keeps the selected column, the copy family and the open
 * ordinal question on one canvas so a reader can see where the evidence stops.
 */

import type { ResearchCase } from './research.js';

const width = 980;
const height = 600;
const ink = '#171717';
const muted = '#666666';
const line = '#c9c4ba';
const paper = '#fbfaf6';
const accent = '#b42318';
const panel = '#ffffff';
const mono = 'ui-monospace, SFMono-Regular, Consolas, monospace';
const sans = 'ui-sans-serif, Segoe UI, sans-serif';

function escapeText(value: string): string {
    return value
        .replaceAll('&', '&amp;')
        .replaceAll('<', '&lt;')
        .replaceAll('>', '&gt;')
        .replaceAll('"', '&quot;');
}

function text(x: number, y: number, value: string, size = 12, fill = ink, family = sans, weight = 400): string {
    return `<text x="${x}" y="${y}" font-family="${family}" font-size="${size}" font-weight="${weight}" fill="${fill}">${escapeText(value)}</text>`;
}

function box(x: number, y: number, w: number, h: number, fill = panel, stroke = line, radius = 0): string {
    return `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${radius}" fill="${fill}" stroke="${stroke}"/>`;
}

/** SVG for a research copy model, or undefined when the record has none. */
export function researchFigure(record: ResearchCase): string | undefined {
    const model = record.copyModel;
    if (model === undefined) {
        return undefined;
    }
    const difference = model.constantFold.firstDifference;
    const parts: string[] = [];
    parts.push(
        `<svg xmlns="http://www.w3.org/2000/svg" width="${width}" height="${height}" viewBox="0 0 ${width} ${height}" role="img" aria-label="Research copy model for ${escapeText(record.input)}">`,
    );
    parts.push(box(0, 0, width, height, paper, paper));
    parts.push(text(32, 38, 'Three-row lifting: one copied bad-part column', 22, ink, sans, 650));
    parts.push(text(32, 62, record.input, 13, muted, mono));
    parts.push(text(656, 38, 'research record · not a proof', 11, accent, mono, 600));
    parts.push(text(656, 56, record.state, 11, muted, mono));

    parts.push(box(32, 82, 270, 250));
    parts.push(text(48, 108, '1 · original matrix', 13, ink, sans, 650));
    parts.push(text(48, 128, 'select the column from B', 10, muted, mono));
    const columns = ['(0,0,0)', '(1,1,1)', model.column, '(1,1,1)'];
    columns.forEach((column, index) => {
        const x = 46 + index * 61;
        const selected = index === model.columnIndex;
        parts.push(box(x, 148, 55, 40, selected ? '#fef3f2' : panel, selected ? accent : line));
        parts.push(text(x + 5, 173, column, 9.5, selected ? accent : ink, mono, selected ? 700 : 400));
    });
    parts.push(text(48, 214, `column index ${model.columnIndex}`, 10, muted, mono));
    parts.push(text(48, 236, 'parent chain for row 2:', 10, muted, mono));
    parts.push(text(48, 254, model.parentChain.status, 11, accent, mono, 700));
    parts.push(text(48, 282, 'Finite BM4 engine exports the copy columns', 9.5, muted, sans));
    parts.push(text(48, 298, 'and ascension cells; ordinal reading stays open.', 9.5, muted, sans));

    parts.push(box(318, 82, 310, 250));
    parts.push(text(334, 108, '2 · copy family F(k)', 13, ink, sans, 650));
    parts.push(text(334, 128, `F(k) = ${model.closure}`, 11, ink, mono, 600));
    parts.push(text(334, 154, 'k', 10, muted, mono, 600));
    parts.push(text(370, 154, 'column', 10, muted, mono, 600));
    parts.push(text(470, 154, 'row 1', 10, muted, mono, 600));
    parts.push(text(528, 154, 'row 2', 10, muted, mono, 600));
    parts.push(text(586, 154, 'row 3', 10, muted, mono, 600));
    model.copies.forEach((copy, index) => {
        const y = 178 + index * 38;
        const values = copy.column.replaceAll('(', '').replaceAll(')', '').split(',');
        parts.push(text(334, y, String(copy.k), 11, ink, mono));
        parts.push(text(370, y, copy.column, 11, ink, mono, 600));
        parts.push(text(470, y, values[0] ?? '', 11, muted, mono));
        parts.push(text(528, y, values[1] ?? '', 11, difference.k === copy.k ? accent : muted, mono, difference.k === copy.k ? 700 : 400));
        parts.push(text(586, y, values[2] ?? '', 11, muted, mono));
    });
    parts.push(text(334, 306, 'only rows 1 and 2 receive the offset;', 9.5, muted, sans));
    parts.push(text(334, 322, 'row 3 stays zero in this example.', 9.5, muted, sans));

    parts.push(box(32, 348, 600, 210));
    parts.push(text(48, 374, '3 · constant fold vs parameterized copy', 13, ink, sans, 650));
    parts.push(text(48, 400, 'naive', 10, muted, mono, 700));
    parts.push(text(120, 400, 'F(0), F(0), F(0), ...', 12, ink, mono));
    parts.push(text(48, 420, model.constantFold.prediction, 10.5, muted, mono));
    parts.push(text(48, 452, 'closure', 10, muted, mono, 700));
    parts.push(text(120, 452, 'F(0), F(1), F(2), ...', 12, ink, mono));
    parts.push(text(48, 472, model.copies.map((copy) => copy.column).join('  '), 10.5, ink, mono, 600));
    parts.push(box(356, 386, 256, 94, '#fef3f2', accent));
    parts.push(text(370, 410, `first difference at k=${difference.k}, row ${difference.row + 1}`, 11, accent, mono, 700));
    parts.push(text(370, 430, `predicted ${difference.predicted}, observed ${difference.observed}`, 11, ink, mono));
    parts.push(text(370, 450, 'row 2 feeds the later parent search', 9.5, muted, sans));
    parts.push(text(370, 466, 'so the difference is not inert.', 9.5, muted, sans));
    parts.push(text(48, 510, `closure: ${model.closure}`, 10, muted, mono));
    parts.push(text(48, 530, 'Each copy captures its own k; they do not share one counter.', 9.5, muted, sans));

    parts.push(box(648, 348, 300, 210));
    parts.push(text(664, 374, '4 · ordinal side (open)', 13, ink, sans, 650));
    parts.push(text(664, 398, 'naive', 9.5, muted, mono, 700));
    parts.push(text(664, 416, model.ordinalParameter.naive, 11, ink, mono));
    parts.push(text(664, 442, 'community claim (unverified)', 9.5, muted, mono, 700));
    parts.push(text(664, 460, model.ordinalParameter.community, 11, ink, mono, 600));
    parts.push(text(664, 488, `observed: ${model.ordinalParameter.observed}`, 9.5, ink, mono));
    parts.push(text(664, 506, model.ordinalParameter.question, 9.5, muted, sans));
    parts.push(text(664, 522, 'status: open', 10, accent, mono, 700));

    parts.push(text(32, 580, 'Finite copy family computed by the BM4 engine at index 2. The ordinal claim remains unproved.', 9.5, muted, mono));
    parts.push('</svg>');
    return parts.join('\n');
}
