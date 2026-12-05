/**
 * `new Googology()` session over the native core.
 *
 * The instance owns argument ergonomics, enabled systems, pinned rule versions
 * and the default budget. Every mathematical rule and every ordering decision
 * stays in Rust.
 */

import { GoogologyError, throwIfAborted } from './errors.js';
import { isSystemId } from './operand.js';
import * as service from './service.js';
import type {
    BridgeInfo,
    CompareOptions,
    CompareResult,
    ConvertOptions,
    ConvertResult,
    DiagramOptions,
    DiagramResult,
    FundamentalOptions,
    FundamentalResult,
    GoogologyOptions,
    Order,
    RankOptions,
    RankResult,
    RankScale,
    RuleInfo,
    SequenceItem,
    SequenceOptions,
    SystemId,
    SystemInfo,
    Term,
} from './types.js';

const ALL_SYSTEMS: readonly SystemId[] = ['nat', 'cnf', 'bms'];
const DEFAULT_BUDGET = 8192;

function makeTerm(system: SystemId, version: string, text: string): Term {
    return Object.freeze({ system, ruleset: `${system}@${version}`, text });
}

function checkBudget(value: number, name: string): number {
    if (!Number.isSafeInteger(value) || value < 0) {
        throw new GoogologyError('input/out-of-domain', `${name} must be a non-negative safe integer`, {
            params: { name, value },
        });
    }
    return value;
}

function mapOrder(relation: 'lt' | 'eq' | 'gt' | undefined): Order | undefined {
    if (relation === 'lt') return 'less';
    if (relation === 'eq') return 'equal';
    if (relation === 'gt') return 'greater';
    return undefined;
}

/** Googology session. */
export class Googology {
    private readonly enabled: readonly SystemId[];
    private readonly pins: Readonly<Partial<Record<SystemId, string>>>;
    private readonly budget: number;
    private registryCache: readonly SystemInfo[] | undefined;

    constructor(options: GoogologyOptions = {}) {
        const systems = options.systems ?? ALL_SYSTEMS;
        for (const system of systems) {
            if (!isSystemId(system)) {
                throw new GoogologyError('system/unknown', `unknown system \`${String(system)}\`; use nat, cnf or bms`, {
                    params: { system },
                });
            }
        }
        this.enabled = Object.freeze([...systems]);
        this.pins = Object.freeze({ ...options.rulesets });
        this.budget = checkBudget(options.budget ?? DEFAULT_BUDGET, 'budget');
    }

    /** Parses `text` in an explicitly named system. */
    async parse(text: string, options: { system: SystemId; signal?: AbortSignal }): Promise<Term> {
        throwIfAborted(options.signal);
        if (!isSystemId(options.system)) {
            throw new GoogologyError('system/unknown', `unknown system \`${String(options.system)}\`; use nat, cnf or bms`, {
                params: { system: options.system },
            });
        }
        this.assertEnabled(options.system);
        const report = service.parse(options.system, text);
        this.assertPinned(options.system, report.version);
        return makeTerm(options.system, report.version, report.normalized);
    }

    /** Compares two parsed terms. Growth strength is never inferred. */
    async compare(left: Term, right: Term, options: CompareOptions = {}): Promise<CompareResult> {
        throwIfAborted(options.signal);
        this.assertTerm(left);
        this.assertTerm(right);
        const report = service.compare(
            { system: left.system, term: left.text },
            { system: right.system, term: right.text },
            options.kind,
        );
        return {
            status: report.status === 'decided' ? 'decided' : 'undetermined',
            kind: report.kind,
            order: mapOrder(report.relation),
            comparedIn: report.compared_in === undefined ? undefined : (report.compared_in as SystemId),
            bridge: report.bridge,
            rules: report.rules,
            reasoning: options.details === true ? report.reasoning : undefined,
            reason: report.reason,
        };
    }

    /** Takes one fundamental-sequence step at `index`, which starts at `0n`. */
    async fundamentalTerm(term: Term, index: bigint, options: FundamentalOptions = {}): Promise<FundamentalResult> {
        throwIfAborted(options.signal);
        this.assertTerm(term);
        if (typeof index !== 'bigint' || index < 0n) {
            throw new GoogologyError('input/out-of-domain', 'the fundamental-sequence index must be a non-negative bigint', {
                params: { index: String(index) },
            });
        }
        const budget = checkBudget(options.budget ?? this.budget, 'budget');
        const report = service.fs(term.system, term.text, index, budget);
        const shared = {
            index,
            budget: report.budget,
            rules: report.rules,
            reasoning: options.details === true ? report.reasoning : undefined,
            reason: report.reason,
        };

        if (report.status === 'expanded') {
            const version = this.versionOf(term.system);
            return { status: 'decided', ...shared, term: makeTerm(term.system, version, report.result ?? '') };
        }
        if (report.status === 'budget-exhausted') {
            return { status: 'budget_exhausted', ...shared };
        }
        return { status: 'undetermined', ...shared };
    }

    /**
     * Samples one fixed fundamental sequence lazily, starting at index `0n`.
     *
     * Stopping early ends the work. Budget exhaustion and an inapplicable rule
     * throw typed errors instead of ending the stream as if it were complete.
     */
    async *fundamentalSequence(term: Term, options: SequenceOptions = {}): AsyncGenerator<SequenceItem, void, void> {
        if (options.take !== undefined && (!Number.isSafeInteger(options.take) || options.take < 0)) {
            throw new GoogologyError('input/out-of-domain', '`take` must be a non-negative safe integer', {
                params: { take: options.take },
            });
        }
        let remaining = checkBudget(options.budget ?? this.budget, 'budget');
        for (let index = 0n; options.take === undefined || index < BigInt(options.take); index += 1n) {
            throwIfAborted(options.signal);
            const result = await this.fundamentalTerm(term, index, { budget: remaining, signal: options.signal });
            remaining = Math.max(0, result.budget.remaining);
            if (result.status === 'budget_exhausted') {
                throw new GoogologyError(
                    'budget/exhausted',
                    `the observation budget ran out at index ${index}; the sequence is not complete`,
                    { recoverable: true, params: { system: term.system, index: index.toString() } },
                );
            }
            if (result.status === 'undetermined' || result.term === undefined) {
                throw new GoogologyError('rule/not-applicable', result.reason?.message ?? 'no fundamental-sequence rule applies', {
                    recoverable: true,
                    params: { system: term.system, index: index.toString(), reason: result.reason?.code },
                });
            }
            yield { index, term: result.term };
        }
    }

    /** Ranks a term in an explicit scale. */
    async rank(term: Term, options: RankOptions = {}): Promise<RankResult> {
        throwIfAborted(options.signal);
        this.assertTerm(term);
        const scale: RankScale = options.scale ?? 'ordinal';
        if (scale !== 'finite-size' && scale !== 'ordinal' && scale !== 'fast-growing') {
            throw new GoogologyError('input/out-of-domain', `unknown rank scale \`${String(scale)}\``, {
                params: { scale },
            });
        }
        const kind = scale === 'finite-size' ? 'finite-size' : scale === 'ordinal' ? 'ordinal-order' : 'growth-strength';
        const report = service.rank(term.system, term.text, kind);
        return {
            status: report.status === 'undecided' ? 'undetermined' : report.status,
            scale,
            value: report.value,
            lower: report.lower,
            upper: report.upper,
            rules: report.rules,
            reasoning: options.details === true ? report.reasoning : undefined,
            reason: report.reason,
        };
    }

    /** Executes a registered conversion to `options.to`. */
    async convert(term: Term, options: ConvertOptions): Promise<ConvertResult> {
        throwIfAborted(options.signal);
        this.assertTerm(term);
        this.assertEnabled(options.to);
        this.assertPinned(options.to, this.versionOf(options.to));
        const report = service.convert({ system: term.system, term: term.text }, options.to);
        if (report.status === 'undecided' || report.result === undefined) {
            return {
                status: 'undetermined',
                bridge: report.bridge,
                rules: report.rules,
                reasoning: options.details === true ? report.reasoning : undefined,
                reason: report.reason,
            };
        }
        return {
            status: 'converted',
            term: makeTerm(options.to, this.versionOf(options.to), report.result.normalized),
            bridge: report.bridge,
            rules: report.rules,
            reasoning: options.details === true ? report.reasoning : undefined,
        };
    }

    /**
     * Renders a deterministic figure from the rules this build owns.
     *
     * The SVG and its summary are generated together, so the drawn range,
     * truncation state and rule records always match the picture. Plotter
     * scene types are not part of this surface.
     */
    async diagram(term: Term, options: DiagramOptions): Promise<DiagramResult> {
        throwIfAborted(options.signal);
        this.assertTerm(term);
        const kind = options.kind;
        if (kind !== 'mountain' && kind !== 'expansion') {
            throw new GoogologyError('diagram/invalid-option', `unknown figure kind \`${String(kind)}\``, {
                params: { kind },
            });
        }
        const mode = options.mode;
        if (mode !== undefined && mode !== 'fundamental-sequence' && mode !== 'continuous') {
            throw new GoogologyError('diagram/invalid-option', `unknown expansion mode \`${String(mode)}\``, {
                params: { mode },
            });
        }
        const take = options.take ?? 4;
        if (!Number.isSafeInteger(take) || take < 1) {
            throw new GoogologyError('diagram/invalid-option', '`take` must be a positive safe integer', {
                params: { take },
            });
        }
        const index = options.index ?? 0;
        if (!Number.isSafeInteger(index) || index < 0) {
            throw new GoogologyError('diagram/invalid-option', '`index` must be a non-negative safe integer', {
                params: { index },
            });
        }
        const budget = checkBudget(options.budget ?? this.budget, 'budget');
        const report = service.diagram(term.system, term.text, kind, mode, take, index, budget);
        return {
            svg: report.svg,
            summary: {
                kind: report.summary.kind,
                mode: report.summary.mode,
                system: report.summary.system as SystemId,
                ruleset: report.summary.ruleset,
                input: report.summary.input,
                normalized: report.summary.normalized,
                nodes: report.summary.nodes,
                edges: report.summary.edges,
                drawn: report.summary.drawn,
                truncated: report.summary.truncated,
                stop:
                    report.summary.stop === undefined
                        ? undefined
                        : {
                              code: report.summary.stop.code,
                              message: report.summary.stop.message,
                              atIndex: report.summary.stop.at_index,
                          },
                rules: report.summary.rules,
                levels: report.summary.levels,
                parents: report.summary.parents,
                steps: report.summary.steps,
            },
        };
    }

    /** Lists the enabled systems and their declared operations. */
    systems(): SystemInfo[] {
        return this.registry()
            .filter((system) => this.enabled.includes(system.id))
            .map((system) => ({ ...system }));
    }

    /** Reads the rule registry. */
    rules(): RuleInfo[] {
        return service.rules();
    }

    /** Reads the bridge registry. */
    bridges(): BridgeInfo[] {
        return service.bridges();
    }

    /** Reads the native binding version. */
    version(): string {
        return service.version();
    }

    private registry(): readonly SystemInfo[] {
        if (this.registryCache === undefined) {
            this.registryCache = service.systems().map((system) => ({
                id: system.id,
                version: system.version,
                domain: system.domain,
                comparisonKinds: system.comparison_kinds,
                operations: system.operations,
                fundamentalSequence: system.fundamental_sequence,
                ordinalValue: system.ordinal_value,
                rules: system.rules,
            }));
        }
        return this.registryCache;
    }

    private versionOf(system: SystemId): string {
        const info = this.registry().find((candidate) => candidate.id === system);
        if (info === undefined) {
            throw new GoogologyError('system/unknown', `unknown system \`${system}\`; use nat, cnf or bms`, {
                params: { system },
            });
        }
        return info.version;
    }

    private assertEnabled(system: SystemId): void {
        if (!this.enabled.includes(system)) {
            throw new GoogologyError('system/disabled', `system \`${system}\` is not enabled on this instance`, {
                params: { system, enabled: this.enabled },
            });
        }
    }

    private assertPinned(system: SystemId, actual: string): void {
        const expected = this.pins[system];
        if (expected !== undefined && expected !== actual) {
            throw new GoogologyError(
                'rule/unavailable',
                `this instance pins \`${system}@${expected}\`, but the installed build provides \`${system}@${actual}\``,
                { params: { system, expected, actual } },
            );
        }
    }

    private assertTerm(term: Term): void {
        if (term === null || typeof term !== 'object' || !isSystemId(term.system)) {
            throw new GoogologyError('input/out-of-domain', 'expected a Term produced by `parse`');
        }
        this.assertEnabled(term.system);
    }
}
