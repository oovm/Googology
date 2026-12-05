/**
 * Figures for `@sxo/googology/diagram`.
 *
 * Every function consumes facts the caller already holds: a parsed matrix, the
 * samples of one fundamental sequence, or recorded reduction steps. Nothing
 * here re-runs an expansion; layout and SVG output still come from Boost
 * Plotter through the native core.
 */

import { GoogologyError } from './errors.js';
import * as service from './service.js';
import type { BmsTerm, AnyTerm, ReductionTrace } from './terms.js';
import { isTerm } from './terms.js';
import type {
    DiagramResult,
    DiagramStep,
    DiagramSummary,
    Figure,
    SystemId,
    WireDiagramReport,
    WireDiagramStep,
} from './types.js';

function mapStep(step: WireDiagramStep): DiagramStep {
    return {
        index: step.index,
        from: step.from,
        result: step.result,
        rule: step.rule,
        status: step.status,
    };
}

function mapSummary(source: WireDiagramReport['summary']): DiagramSummary {
    return {
        kind: source.kind,
        mode: source.mode,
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
        parents: source.parents,
        steps: source.steps?.map(mapStep),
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

/**
 * Draws the mountain view of a BM4 height-one matrix.
 *
 * The native core derives the column entries and parent references from the
 * declared rules. A system without a mountain rule is rejected.
 */
export function mountain(term: BmsTerm): Figure {
    if (!isTerm(term) || term.system !== 'bms') {
        throw new GoogologyError('diagram/unsupported', 'a mountain figure requires a term parsed by `bms.parse`', {
            params: { expected: 'bms' },
        });
    }
    return new RenderedFigure(service.diagramMountain(term.text));
}

/**
 * Draws fundamental-sequence samples of one term.
 *
 * `samples` must already be computed, for example with
 * `term.fundamentalSequence().take(4)`. Each element is drawn as `alpha[i]`.
 * An optional `source` supplies the root label; it is never re-expanded.
 */
export function expansion(samples: readonly AnyTerm[], source?: AnyTerm): Figure {
    if (samples.length === 0) {
        throw new GoogologyError('diagram/invalid-option', '`expansion` needs at least one computed sample', {
            params: { count: 0 },
        });
    }
    const first = samples[0];
    if (first === undefined || !isTerm(first)) {
        throw new GoogologyError('diagram/invalid-option', '`expansion` expects parsed terms');
    }
    const system = first.system;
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
        ),
    );
}

/**
 * Draws a recorded continuous expansion.
 *
 * A trace records stops instead of throwing, so rule-not-applicable and budget
 * exhaustion are visible on the figure. Already-recorded steps are never
 * expanded again.
 */
export function reduction(trace: ReductionTrace): Figure {
    if (trace === null || typeof trace !== 'object' || typeof trace.system !== 'string') {
        throw new GoogologyError('diagram/invalid-option', '`reduction` expects a recorded expansion trace');
    }
    const steps: WireDiagramStep[] = trace.steps.map((step) => {
        if (!Number.isSafeInteger(Number(step.index)) || step.index < 0n) {
            throw new GoogologyError('diagram/invalid-option', 'a trace index must fit a non-negative safe integer', {
                params: { index: String(step.index) },
            });
        }
        return {
            index: Number(step.index),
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
