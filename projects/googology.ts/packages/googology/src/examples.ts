/**
 * Reproducible community examples.
 *
 * Each example is one executable script over the public SDK, one independent
 * expectation and one CLI reproduction command. The homepage publishes the
 * same TeX, SVGs and explanation.
 */

import { expansion, mountain } from './diagram.js';
import { bms, cnf } from './systems.js';
import type { BmsExpansion, OrdinalTerm, Sampling } from './terms.js';
import type { DiagramSummary, Figure } from './types.js';

/** Provenance of a rule or reference used by an example. */
export interface ExampleProvenance {
    readonly id: string;
    readonly source: string;
    readonly status: 'documented' | 'reference';
}

/** One row of a convention table. */
export interface ConventionRow {
    readonly index: string;
    readonly text: string;
    readonly tex: string;
}

/** CNF fundamental-sequence convention comparison. */
export interface CnfConventionExample {
    readonly id: 'cnf-index-conventions';
    readonly title: string;
    readonly system: 'cnf';
    readonly ruleset: string;
    readonly rule: string;
    readonly input: string;
    readonly zeroBased: {
        readonly origin: 0;
        readonly rows: readonly ConventionRow[];
    };
    readonly oneBased: {
        readonly origin: 1;
        readonly rows: readonly ConventionRow[];
    };
    readonly truncated: boolean;
    readonly finding: string;
    readonly caveat: string;
    readonly tex: string;
    readonly provenance: readonly ExampleProvenance[];
}

/** One recorded BMS step. */
export interface BmsStepRow {
    readonly index: string;
    readonly text: string;
    readonly tex: string;
    readonly ruleset: string;
    readonly rule?: string;
    readonly bms?: BmsExpansion;
}

/** JSON-safe form of a drawn observation range; wide indices stay decimal strings. */
interface JsonDiagramRange {
    readonly from: string;
    readonly to: string;
    readonly count: number;
}

function jsonDrawn(range: DiagramSummary['drawn']): JsonDiagramRange {
    return { from: range.from.toString(), to: range.to.toString(), count: range.count };
}

/** One BMS expansion with its mountain view. */
export interface BmsStepExample {
    readonly id: 'bms-single-step';
    readonly title: string;
    readonly system: 'bms';
    readonly ruleset: string;
    readonly rule: string;
    readonly input: string;
    readonly parents: readonly (number | null)[];
    readonly levels: readonly number[];
    readonly steps: readonly BmsStepRow[];
    readonly selectedIndex: string;
    readonly mountain: {
        readonly nodes: number;
        readonly edges: number;
        readonly drawn: JsonDiagramRange;
        readonly truncated: boolean;
    };
    readonly expansion: {
        readonly mode?: DiagramSummary['mode'];
        readonly nodes: number;
        readonly edges: number;
        readonly drawn: JsonDiagramRange;
        readonly truncated: boolean;
    };
    readonly finding: string;
    readonly tex: string;
    readonly provenance: readonly ExampleProvenance[];
}

/** Every published example result. */
export type ExampleResult = CnfConventionExample | BmsStepExample;

/** Example ids accepted by the CLI. */
export const EXAMPLE_IDS = ['cnf-index-conventions', 'bms-single-step'] as const;

/** One example id. */
export type ExampleId = (typeof EXAMPLE_IDS)[number];

/** Whether `value` names an example. */
export function isExampleId(value: string): value is ExampleId {
    return (EXAMPLE_IDS as readonly string[]).includes(value);
}

function samplingRows(sampling: Sampling<OrdinalTerm>): BmsStepRow[] {
    return sampling.entries.map((entry) => ({
        index: entry.index.toString(),
        text: entry.term.text,
        tex: entry.term.toTex(),
        ruleset: entry.ruleset,
        rule: entry.rule,
        bms: entry.bms,
    }));
}

/** Runs the CNF index-origin comparison. */
export function runCnfIndexConventions(): CnfConventionExample {
    const term = cnf.parse('omega^2 + omega');
    const sampling = term.fundamentalSequence().sample({ take: 4 });
    const rows: ConventionRow[] = sampling.entries.map((entry) => ({
        index: entry.index.toString(),
        text: entry.term.text,
        tex: entry.term.toTex(),
    }));
    const rule = sampling.entries[0]?.rule ?? 'cnf/fundamental-sequence@1';
    return {
        id: 'cnf-index-conventions',
        title: 'The same α[n]: where does the extra term come from?',
        system: 'cnf',
        ruleset: term.ruleset,
        rule,
        input: term.text,
        zeroBased: { origin: 0, rows },
        oneBased: {
            origin: 1,
            rows: rows.map((row, position) => ({ ...row, index: String(position + 1) })),
        },
        truncated: sampling.truncated,
        finding:
            'The rows are identical; only the index origin moves. A zero-based index i and a one-based index i+1 denote the same sample here. The rule itself is unchanged.',
        caveat:
            'This table shows an index-origin difference, not a second rule. Four matching rows are an observation, not a proof that another convention agrees everywhere.',
        tex: sampling.toTex(),
        provenance: [
            {
                id: 'build-rule',
                source: 'documentation/rules.md#cnf-version-1',
                status: 'documented',
            },
            {
                id: 'index-origin',
                source: 'documentation/rules.md#sampling-indices',
                status: 'documented',
            },
        ],
    };
}

function bmsContext() {
    const matrix = bms.parse('(0)(1)(2)');
    const sampling = matrix.fundamentalSequence().sample({ take: 2 });
    const ridge = mountain(matrix);
    const samples = expansion(sampling);
    return { matrix, sampling, ridge, samples };
}

/** Runs the BMS single-step expansion trace. */
export function runBmsSingleStep(): BmsStepExample {
    const { matrix, sampling, ridge, samples } = bmsContext();
    const steps = samplingRows(sampling);
    const selected = steps[1];
    if (selected?.bms === undefined) {
        throw new Error('the BMS example requires a recorded expansion at index 1');
    }
    return {
        id: 'bms-single-step',
        title: 'Which columns does this BMS step copy?',
        system: 'bms',
        ruleset: matrix.ruleset,
        rule: selected.rule ?? 'bms/fundamental-sequence@1',
        input: matrix.text,
        parents: ridge.summary.parents ?? [],
        levels: ridge.summary.levels ?? [],
        steps,
        selectedIndex: selected.index,
        mountain: {
            nodes: ridge.summary.nodes,
            edges: ridge.summary.edges,
            drawn: jsonDrawn(ridge.summary.drawn),
            truncated: ridge.summary.truncated,
        },
        expansion: {
            mode: samples.summary.mode,
            nodes: samples.summary.nodes,
            edges: samples.summary.edges,
            drawn: jsonDrawn(samples.summary.drawn),
            truncated: samples.summary.truncated,
        },
        finding:
            'The last column has parent 1. Columns before the parent are the good part; the parent through the column before the last is the bad part, copied index+1 times. At index 1 the bad column (1) is appended twice.',
        tex: sampling.toTex(),
        provenance: [
            {
                id: 'build-rule',
                source: 'documentation/rules.md#bms-version-1-bm4-height-one-standard-forms',
                status: 'documented',
            },
        ],
    };
}

/** Runs one example by id. */
export function runExample(id: ExampleId): ExampleResult {
    return id === 'cnf-index-conventions' ? runCnfIndexConventions() : runBmsSingleStep();
}

/** One named SVG produced alongside an example. */
export interface ExampleFigure {
    readonly name: string;
    readonly svg: string;
}

/** Everything the homepage or a script needs for one example. */
export interface ExampleArtifacts {
    readonly result: ExampleResult;
    readonly tex: string;
    readonly figures: readonly ExampleFigure[];
}

function artifactFigures(figures: readonly (readonly [string, Figure])[]): ExampleFigure[] {
    return figures.map(([name, figure]) => ({ name, svg: figure.toSvg() }));
}

/** Builds one example and its publishable artifacts. */
export function exampleArtifacts(id: ExampleId): ExampleArtifacts {
    if (id === 'cnf-index-conventions') {
        const term = cnf.parse('omega^2 + omega');
        const sampling = term.fundamentalSequence().sample({ take: 4 });
        return {
            result: runCnfIndexConventions(),
            tex: sampling.toTex(),
            figures: artifactFigures([['expansion', expansion(sampling)]]),
        };
    }
    const { sampling, ridge, samples } = bmsContext();
    return {
        result: runBmsSingleStep(),
        tex: sampling.toTex(),
        figures: artifactFigures([
            ['mountain', ridge],
            ['expansion', samples],
        ]),
    };
}
