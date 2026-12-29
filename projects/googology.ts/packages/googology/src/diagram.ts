/**
 * Figures for `@sxo/googology/diagram`.
 *
 * Every function consumes facts the caller already holds: a parsed term, the
 * samples of one fundamental sequence, or recorded expansion/reduction steps.
 * Nothing here re-runs an expansion; layout and SVG output still come from
 * Boost Plotter through the native core.
 */

import { GoogologyError } from './errors.js';
import * as service from './service.js';
import type {
    AnyTerm,
    DerivationTrace,
    DerivationTraceRecord,
    ExpansionTraceRecord,
    OrdinalTerm,
    ReductionTrace,
    Sampling,
    SamplingRecord,
} from './terms.js';
import { isTerm, parseExpansionTraceRecord, parseSamplingRecord, validateDerivationTrace } from './terms.js';
import type {
    AbyssDifferenceEndpoint,
    AbyssLaneCell,
    AbyssLaneRow,
    AbyssLanes,
    AbyssNumber,
    AbyssParent,
    AbyssSummary,
    AbyssTrackedLeg,
    AbyssValue,
    AbyssView,
    BlockCandidate,
    CandidateRelation,
    DiagramBlock,
    DiagramKind,
    DiagramResult,
    DiagramStep,
    DiagramSummary,
    Figure,
    SystemId,
    WireAbyssLanes,
    WireAbyssNumber,
    WireAbyssSummary,
    WireBlockExpansion,
    WireDiagramReport,
    WireDiagramStep,
} from './types.js';

function mapStep(step: WireDiagramStep): DiagramStep {
    return {
        index: step.index,
        from: step.from,
        result: step.result,
        rule: step.rule,
        status: step.status as DiagramStep['status'],
    };
}

function isRelation(value: string | undefined): value is CandidateRelation {
    return value === 'less' || value === 'equal' || value === 'greater' || value === 'unknown';
}

function mapBlock(source: WireBlockExpansion): DiagramBlock {
    return {
        ...(source.rule === undefined ? {} : { rule: source.rule }),
        root: source.root,
        activeRow: source.activeRow,
        width: source.width,
        good: [...source.good],
        bad: [...source.bad],
        copies: source.copies,
        head: source.head,
        removed: source.removed,
        added: [...source.added],
        delta: [...source.delta],
        ascended: source.ascended.map((cell) => ({ column: cell.column, row: cell.row })),
        result: source.result,
        candidates: source.candidates.map((candidate): BlockCandidate => ({
            column: candidate.column,
            value: candidate.value,
            accepted: candidate.accepted,
            ...(isRelation(candidate.relation) ? { relation: candidate.relation } : {}),
        })),
    };
}

function mapAbyssNumber(source: WireAbyssNumber): AbyssNumber {
    return { row: source.row, column: source.column, value: source.value };
}

function mapAbyssDifferenceEndpoint(source: {
    slice: number;
    leaf: number;
    position: number;
    column?: number;
    value: string;
}): AbyssDifferenceEndpoint {
    return {
        slice: source.slice,
        leaf: source.leaf,
        position: source.position,
        ...(source.column === undefined ? {} : { column: source.column }),
        value: source.value,
    };
}

function mapAbyssLanes(source: WireAbyssLanes): AbyssLanes {
    return {
        columns: source.columns,
        totalRows: source.totalRows,
        sparse: source.sparse,
        rows: source.rows.map(
            (row): AbyssLaneRow => ({
                index: row.index,
                label: row.label,
                kind: row.kind as AbyssLaneRow['kind'],
                cells: row.cells.map(
                    (cell): AbyssLaneCell => ({
                        position: cell.position,
                        column: cell.column,
                        value: cell.value,
                        ...(cell.parent === undefined ? {} : { parent: cell.parent }),
                        ...(cell.difference === undefined
                            ? {}
                            : {
                                  difference: {
                                      minuend: mapAbyssDifferenceEndpoint(cell.difference.minuend),
                                      subtrahend: mapAbyssDifferenceEndpoint(cell.difference.subtrahend),
                                  },
                              }),
                    }),
                ),
            }),
        ),
    };
}

function mapAbyss(source: WireAbyssSummary): AbyssSummary {
    const structure = source.structure;
    return {
        view: source.view as AbyssView,
        structure: {
            columns: structure.columns,
            depths: structure.depths,
            pairable: structure.pairable,
            ...(structure.matrix === undefined ? {} : { matrix: structure.matrix }),
            ...(structure.pairBlock === undefined ? {} : { pairBlock: structure.pairBlock }),
            ...(structure.values === undefined
                ? {}
                : {
                      values: structure.values.map(
                          (value): AbyssValue => ({
                              row: value.row,
                              column: value.column,
                              value: value.value,
                              kind: value.kind as AbyssValue['kind'],
                          }),
                      ),
                  }),
            levels: structure.levels.map(mapAbyssNumber),
            parents: structure.parents.map(
                (parent): AbyssParent => ({
                    depth: parent.depth,
                    column: parent.column,
                    ...(parent.parent === undefined ? {} : { parent: parent.parent }),
                }),
            ),
        },
        ...(source.lanes === undefined ? {} : { lanes: mapAbyssLanes(source.lanes) }),
        cells: source.cells.map(mapAbyssNumber),
        rowSlots: source.rowSlots,
        ...(source.tracked === undefined ? {} : { tracked: source.tracked }),
        trackedLegs: source.trackedLegs.map(
            (leg): AbyssTrackedLeg => ({
                depth: leg.depth,
                child: leg.child,
                parent: leg.parent,
                ...(leg.difference === undefined ? {} : { difference: leg.difference }),
            }),
        ),
        trackedCells: source.trackedCells.map((cell) => ({
            row: cell.row,
            column: cell.column,
        })),
        ...(source.differenceLegs.length === 0
            ? {}
            : {
                  differenceLegs: source.differenceLegs.map((leg) => ({
                      depth: leg.depth,
                      column: leg.column,
                      value: leg.value,
                      minuend: mapAbyssDifferenceEndpoint(leg.minuend),
                      subtrahend: mapAbyssDifferenceEndpoint(leg.subtrahend),
                  })),
              }),
        drawnNumbers: source.drawnNumbers,
        matrixCells: source.matrixCells,
        legs: source.legs,
    };
}

function mapSummary(source: WireDiagramReport['summary']): DiagramSummary {
    const columns = source.cells.reduce((count, cell) => Math.max(count, cell.column + 1), 0);
    const cells =
        columns === 0
            ? undefined
            : Array.from({ length: columns }, (_, column) => {
                  const rows = source.cells.filter((cell) => cell.column === column).sort((a, b) => a.row - b.row);
                  const length = rows.reduce((count, cell) => Math.max(count, cell.row + 1), 0);
                  return Array.from({ length }, (_, row) => rows.find((cell) => cell.row === row)?.value ?? '');
              });
    const parentColumns = source.parentRows.reduce((count, cell) => Math.max(count, cell.column + 1), 0);
    const parentRows =
        parentColumns === 0
            ? undefined
            : Array.from({ length: parentColumns }, (_, column) => {
                  const rows = source.parentRows.filter((cell) => cell.column === column).sort((a, b) => a.row - b.row);
                  const length = rows.reduce((count, cell) => Math.max(count, cell.row + 1), 0);
                  return Array.from({ length }, (_, row) => {
                      const found = rows.find((cell) => cell.row === row);
                      return found?.parent ?? null;
                  });
              });
    return {
        kind: source.kind as DiagramKind,
        mode: source.mode as DiagramSummary['mode'],
        system: source.system as SystemId,
        ruleset: source.ruleset,
        input: source.input,
        normalized: source.normalized,
        nodes: source.nodes,
        edges: source.edges,
        drawn: source.drawn,
        truncated: source.truncated,
        stop:
            source.stop === undefined
                ? undefined
                : { code: source.stop.code, message: source.stop.message, atIndex: source.stop.at_index },
        rules: source.rules,
        levels: source.levels,
        parents: source.parents.map((parent) => parent ?? null),
        steps: source.steps.map(mapStep),
        ...(cells === undefined ? {} : { cells }),
        ...(parentRows === undefined ? {} : { parentRows }),
        ...(source.activeRow === undefined ? {} : { activeRow: source.activeRow }),
        ...(source.block === undefined ? {} : { block: mapBlock(source.block) }),
        ...(source.abyss === undefined ? {} : { abyss: mapAbyss(source.abyss) }),
    };
}

class RenderedFigure implements Figure {
    readonly svg: string;
    readonly summary: DiagramSummary;

    constructor(report: WireDiagramReport) {
        this.svg = report.svg;
        this.summary = mapSummary(report.summary);
        Object.freeze(this);
    }

    toSvg(): string {
        return this.svg;
    }
}

const ABYSS_SYSTEMS: readonly SystemId[] = ['bms', 'pss', 'prss', '0-y', '1-y', 'w-y'];

/** Options shared by `abyss` and `mountain`. */
export interface AbyssOptions {
    /** `numbers` for value differences or `matrix` for sequence levels; defaults by system. */
    readonly view?: AbyssView;
    /** Column whose parent chain is highlighted; omitted for normal colours. */
    readonly track?: number;
}

/**
 * Draws the abyss diagram of a parsed term.
 *
 * The original sequence runs left to right with differences below it. Each
 * leg descends from a node and returns diagonally up-left to its parent.
 * Switching `view` between `numbers` and `matrix` keeps every cell address and
 * leg unchanged. 0-Y defaults to the numbers view and BMS to the matrix view;
 * both are defined through the same rule layer. 1-Y, w-Y, PSS and PrSS use
 * sparse rows with their original positions; `view` is refused for those
 * systems because they have one abyss reading.
 */
export function abyss(term: AnyTerm, options: AbyssOptions = {}): Figure {
    return layered('abyss', term, options);
}

/** Draws the original term at the bottom. Addresses and tracking stay in source order. */
export function mountain(term: AnyTerm, options: AbyssOptions = {}): Figure {
    return layered('mountain', term, options);
}

function layered(kind: 'abyss' | 'mountain', term: AnyTerm, options: AbyssOptions): Figure {
    if (!isTerm(term) || !ABYSS_SYSTEMS.includes(term.system)) {
        throw new GoogologyError('diagram/unsupported', 'a layered figure requires a term parsed by bms, pss, prss, 0-y, 1-y or w-y', {
            params: { expected: ABYSS_SYSTEMS.join(',') },
        });
    }
    return new RenderedFigure(service.diagramAbyss(term.system, term.text, options.view, options.track, kind));
}

function isSampling(value: unknown): value is Sampling<OrdinalTerm> {
    return (
        typeof value === 'object' &&
        value !== null &&
        Array.isArray((value as { entries?: unknown }).entries) &&
        isTerm((value as { source?: unknown }).source)
    );
}

function isSamplingRecord(value: unknown): value is SamplingRecord {
    return (
        typeof value === 'object' &&
        value !== null &&
        (typeof (value as { source?: unknown }).source === 'string' || 'schema' in value)
    );
}

function renderExpansion(
    samples: readonly AnyTerm[],
    source: AnyTerm | undefined,
    stop: { code: string; message: string; at_index?: bigint } | undefined,
    indices?: readonly bigint[],
    rules: readonly string[] = [],
): Figure {
    if (samples.length === 0 && stop === undefined) {
        throw new GoogologyError('diagram/invalid-option', '`expansion` needs at least one computed sample', {
            params: { count: 0 },
        });
    }
    const system = source?.system ?? samples[0]?.system;
    if (system === undefined) {
        throw new GoogologyError('diagram/invalid-option', '`expansion` expects parsed terms');
    }
    for (const sample of samples) {
        if (!isTerm(sample) || sample.system !== system) {
            throw new GoogologyError('diagram/invalid-option', 'every sample must come from the same system', {
                params: { expected: system },
            });
        }
    }
    if (source !== undefined && (!isTerm(source) || source.system !== system)) {
        throw new GoogologyError('diagram/invalid-option', 'the source term must come from the same system', {
            params: { expected: system },
        });
    }
    return new RenderedFigure(
        service.diagramExpansion(
            system,
            samples.map((sample) => sample.text),
            source?.text,
            stop,
            indices,
            rules,
        ),
    );
}

function sampleRules(entries: readonly { readonly rule?: string }[]): readonly string[] {
    return entries.map((entry) => entry.rule ?? '');
}

/**
 * Draws fundamental-sequence samples of one term.
 *
 * Accepts a sample record (`term.fundamentalSequence().sample({ take: 4 })`)
 * or an already-computed array (`take(4)`). Each element is drawn with its
 * original observation index `alpha[i]` — non-contiguous sample indices keep
 * their recorded values instead of being renumbered by array position. A
 * recorded stop is drawn as a dashed node. Nothing is expanded again.
 */
export function expansion(samples: Sampling<OrdinalTerm>): Figure;
export function expansion(samples: SamplingRecord): Figure;
export function expansion(samples: readonly AnyTerm[], source?: AnyTerm): Figure;
export function expansion(
    input: readonly AnyTerm[] | Sampling<OrdinalTerm> | SamplingRecord,
    source?: AnyTerm,
): Figure {
    if (Array.isArray(input)) {
        return renderExpansion(input, source, undefined);
    }
    if (isSampling(input)) {
        const stop =
            input.stop === undefined ? undefined : { code: input.stop.code, message: input.stop.message, at_index: input.stop.atIndex };
        return renderExpansion(
            input.entries.map((entry) => entry.term),
            input.source,
            stop,
            input.entries.map((entry) => entry.index),
            sampleRules(input.entries),
        );
    }
    if (isSamplingRecord(input)) {
        const record = parseSamplingRecord(input);
        const stop =
            record.stop === undefined
                ? undefined
                : {
                      code: record.stop.code,
                      message: record.stop.message,
                      ...(record.stop.atIndex === undefined ? {} : { at_index: BigInt(record.stop.atIndex) }),
                  };
        return new RenderedFigure(
            service.diagramExpansion(
                record.system,
                record.entries.map((entry) => entry.term),
                record.source,
                stop,
                record.entries.map((entry) => BigInt(entry.index)),
                sampleRules(record.entries),
            ),
        );
    }
    throw new GoogologyError('diagram/invalid-option', '`expansion` expects a parsed term array, sampling result or sampling record');
}

/**
 * Draws a recorded block expansion (`DiagramBlock` from a fundamental-sequence
 * report, a sample entry or a run step). The figure reads the record only; it
 * never re-executes the expansion. Pass the original word as input for Y
 * systems. A 0-Y pending tail is removed after the final growth round.
 */
export function block(system: SystemId, input: string | undefined, record: DiagramBlock): Figure {
    return new RenderedFigure(service.diagramBlock(system, input, record));
}

/**
 * Draws a recorded continuous expansion.
 *
 * A trace records stops instead of throwing, so rule-not-applicable and budget
 * exhaustion are visible on the figure. Already-recorded steps are never
 * expanded again.
 */
export function reduction(
    trace: ReductionTrace | DerivationTrace | DerivationTraceRecord | ExpansionTraceRecord,
): Figure {
    if (trace === null || typeof trace !== 'object' || typeof trace.system !== 'string') {
        throw new GoogologyError('diagram/invalid-option', '`reduction` expects a recorded expansion trace');
    }
    if ('start' in trace) {
        const validated = validateDerivationTrace(trace);
        const steps: WireDiagramStep[] = validated.steps.map((step) => ({
            index: BigInt(step.index),
            from: step.from!,
            result: step.result!,
            rule: step.rule!,
            status: step.status!,
        }));
        return new RenderedFigure(service.diagramReduction(validated.system, validated.start, steps));
    }
    if ('schema' in trace) {
        const record = parseExpansionTraceRecord(trace);
        const steps: WireDiagramStep[] = record.steps.map((step) => ({
            index: BigInt(step.index),
            from: step.from,
            ...(step.result === undefined ? {} : { result: step.result }),
            ...(step.rule === undefined ? {} : { rule: step.rule }),
            status: step.status,
        }));
        return new RenderedFigure(service.diagramReduction(record.system, record.source, steps));
    }
    const steps: WireDiagramStep[] = trace.steps.map((step) => {
        if (step.index < 0n) {
            throw new GoogologyError('diagram/invalid-option', 'a trace index must be a non-negative observation index', {
                params: { index: String(step.index) },
            });
        }
        return {
            index: step.index,
            from: step.from,
            result: step.result,
            rule: step.rule,
            status: step.status,
        };
    });
    return new RenderedFigure(service.diagramReduction(trace.system, trace.source, steps));
}

/** Re-export the figure result shape for callers that annotate values. */
export type { DiagramResult, Figure };