#!/usr/bin/env node
/**
 * Command-line assembly only.
 *
 * `@wae/commander` owns argument parsing, help text and locale loading. Each
 * command maps onto one SDK or native operation; parsing, normalization,
 * ordering, expansion and bridge rules stay in the Rust core. The CLI owns
 * display text and the exit-code contract.
 */

import { mkdir, readFile, rename, unlink, writeFile } from 'node:fs/promises';
import path from 'node:path';
import process from 'node:process';
import { fileURLToPath, pathToFileURL } from 'node:url';

import { createCli, type CommandContext, type ParsedOptions } from '@wae/commander';

import { CAPABILITY_OPERATIONS, capabilityRows } from './capabilities.js';
import { CATALOG, CATALOG_LAYERS } from './catalog.js';
import type { NotationFamily, NotationScheme } from './catalog.js';
import { abyss, block, expansion, reduction } from './diagram.js';
import type { AbyssView, DiagramBlock } from './types.js';
import { EXAMPLE_IDS, exampleArtifacts, isExampleId, runExample } from './examples.js';
import type { ExampleResult } from './examples.js';
import { GoogologyError } from './errors.js';
import { isSystemId, parseOperand } from './operand.js';
import { RESEARCH_NOTICE, researchCase, researchCases } from './research.js';
import { researchFigure } from './research-figure.js';
import type { ResearchCase } from './research.js';
import * as service from './service.js';
import { bridges, compare, fgh, hardy, hydra, parseTerm, rules, sgh, systems, version } from './systems.js';
import type {
    AnyTerm,
    DerivationTrace,
    DerivationTraceRecord,
    ExpansionTrace,
    ExpansionTraceRecord,
    OrdinalTerm,
    Sampling,
    SamplingRecord,
} from './terms.js';
import {
    parseDerivationTraceRecord,
    parseExpansionTraceRecord,
    parseSamplingRecord,
    toDerivationTraceRecord,
    toExpansionTraceRecord,
    toSamplingRecord,
} from './terms.js';
import type { Basis, CompareResult, ComparisonKind, DiagramKind, ExpansionMode, GrowthResult, SystemId } from './types.js';

type Term = AnyTerm;
type RankScale = 'finite-size' | 'ordinal' | 'fast-growing';

interface FsView {
    readonly status: 'expanded' | 'not-applicable' | 'budget-exhausted';
    readonly index: bigint;
    readonly result?: string;
    readonly budget: { readonly limit: number; readonly used: number; readonly remaining: number };
    readonly rules: readonly { readonly id: string }[];
    readonly reason?: { readonly code: string; readonly message: string };
}

interface RankView {
    readonly status: 'exact' | 'interval' | 'undetermined' | 'budget_exhausted';
    readonly scale: RankScale;
    readonly value?: string;
    readonly lower?: { readonly value: string; readonly rule: { readonly id: string } };
    readonly upper?: { readonly value: string; readonly rule: { readonly id: string } };
    readonly rules: readonly { readonly id: string }[];
    readonly reasoning?: readonly ReasoningView[];
    readonly reason?: { readonly code: string; readonly message: string };
}

interface ConvertView {
    readonly status: 'converted' | 'undetermined';
    readonly term?: { readonly system: SystemId; readonly text: string };
    readonly bridge?: { readonly id: string; readonly version: string; readonly preserves: string };
    readonly bridges?: readonly { readonly id: string; readonly version: string; readonly preserves: string }[];
    readonly rules: readonly { readonly id: string }[];
    readonly reasoning?: readonly ReasoningView[];
    readonly reason?: { readonly code: string; readonly message: string };
}

interface StepView {
    readonly status: 'stepped' | 'finished' | 'not-applicable';
    readonly system: SystemId;
    readonly input: string;
    readonly result?: string;
    readonly ordinalBefore?: string;
    readonly ordinalAfter?: string;
    readonly rules: readonly { readonly id: string }[];
    readonly reasoning?: readonly ReasoningView[];
    readonly reason?: { readonly code: string; readonly message: string };
}

interface ReasoningView {
    readonly rule: string;
    readonly kind: string;
    readonly params: Readonly<Record<string, unknown>>;
}

const here = path.dirname(fileURLToPath(import.meta.url));

const cli = createCli('gog');
cli.locales(path.join(here, '..', 'locales'));
cli.intro('cli.intro');
cli.option('--json', 'cli.opt.json');

const errorKeys: Record<string, string> = {
    'input/empty': 'empty',
    'input/parse': 'parse',
    'input/out-of-domain': 'outOfDomain',
    'input/system-required': 'systemRequired',
    'input/too-large': 'tooLarge',
    'system/unknown': 'unknownSystem',
    'system/disabled': 'disabledSystem',
    'nat/invalid-integer': 'invalidInteger',
    'nat/too-large': 'tooLarge',
    'cnf/invalid-term': 'invalidTerm',
    'cnf/coefficient-overflow': 'coefficientOverflow',
    'bms/invalid-term': 'invalidTerm',
    'bms/height-mismatch': 'heightMismatch',
    'bms/unsupported-height': 'unsupportedHeight',
    'bms/out-of-domain': 'bmsOutOfDomain',
    'bms/value-out-of-range': 'valueOutOfRange',
    'bms/too-large': 'tooLarge',
    'pss/invalid-term': 'invalidTerm',
    'pss/out-of-domain': 'pssOutOfDomain',
    'pss/value-out-of-range': 'pssValueOutOfRange',
    'pss/too-large': 'tooLarge',
    'prss/invalid-term': 'invalidTerm',
    'prss/out-of-domain': 'prssOutOfDomain',
    'prss/value-out-of-range': 'valueOutOfRange',
    'prss/too-large': 'tooLarge',
    '0-y/invalid-term': 'invalidTerm',
    '0-y/out-of-domain': 'zeroYOutOfDomain',
    '0-y/value-out-of-range': 'valueOutOfRange',
    '0-y/too-large': 'tooLarge',
    '1-y/invalid-term': 'invalidTerm',
    '1-y/out-of-domain': 'oneYOutOfDomain',
    '1-y/value-out-of-range': 'valueOutOfRange',
    '1-y/too-large': 'tooLarge',
    '1-y/expansion-failed': 'expansionFailed',
    'w-y/invalid-term': 'invalidTerm',
    'w-y/out-of-domain': 'omegaYOutOfDomain',
    'w-y/value-out-of-range': 'valueOutOfRange',
    'w-y/too-large': 'tooLarge',
    'w-y/expansion-failed': 'expansionFailed',
    'compare/kind-not-supported': 'kindNotSupported',
    'diagram/unsupported': 'diagramUnsupported',
    'diagram/invalid-option': 'diagramInvalidOption',
    'bridge/unregistered': 'unregisteredBridge',
    'bridge/out-of-domain': 'bridgeOutOfDomain',
    'rule/not-applicable': 'notApplicable',
    'rule/unavailable': 'unavailable',
    'budget/exhausted': 'budgetExhausted',
    'growth/value-overflow': 'growthValueOverflow',
    'growth/too-deep': 'growthTooDeep',
    'growth/no-fundamental-sequence': 'growthNoFundamentalSequence',
    'operation/aborted': 'aborted',
    'native/unavailable': 'nativeUnavailable',
    'native/argument-invalid': 'nativeArgument',
    'native/error': 'nativeError',
    'cli/missing-argument': 'missingArgument',
    'cli/missing-option': 'missingOption',
    'cli/invalid-option': 'invalidOption',
    'cli/invalid-number': 'invalidNumber',
};

function optionText(options: ParsedOptions, name: string): string | undefined {
    const value = options[name];
    return typeof value === 'string' ? value : undefined;
}

function flag(options: ParsedOptions, name: string): boolean {
    return options[name] === true;
}

function positional(options: ParsedOptions, index: number, ctx: CommandContext, usage: string): string {
    const value = options._[index];
    if (value === undefined) {
        throw new GoogologyError('cli/missing-argument', `missing argument; usage: ${usage}`);
    }
    return value;
}

function requiredOption(options: ParsedOptions, _ctx: CommandContext, name: string): string {
    const value = optionText(options, name);
    if (value === undefined) {
        throw new GoogologyError('cli/missing-option', `missing required option --${name}`);
    }
    return value;
}

function integerOption(options: ParsedOptions, name: string, fallback: number): number {
    const raw = optionText(options, name);
    if (raw === undefined) {
        return fallback;
    }
    if (!/^\d+$/.test(raw.trim())) {
        throw new GoogologyError('cli/invalid-number', `--${name} must be a non-negative integer`);
    }
    const value = Number(raw);
    if (!Number.isSafeInteger(value)) {
        throw new GoogologyError('cli/invalid-number', `--${name} is too large`);
    }
    return value;
}

const MAX_U64 = 0xffff_ffff_ffff_ffffn;

function indexOption(options: ParsedOptions, name: string, fallback: bigint): bigint {
    const raw = optionText(options, name);
    if (raw === undefined) {
        return fallback;
    }
    const text = raw.trim();
    if (!/^\d+$/.test(text)) {
        throw new GoogologyError('cli/invalid-number', `--${name} must be a non-negative integer`);
    }
    const value = BigInt(text);
    if (value > MAX_U64) {
        throw new GoogologyError('cli/invalid-number', `--${name} is too large`);
    }
    return value;
}

function indicesOption(options: ParsedOptions, name: string): readonly bigint[] | undefined {
    const raw = optionText(options, name);
    if (raw === undefined) {
        return undefined;
    }
    const parts = raw.split(',').map((part) => part.trim());
    if (parts.length === 0 || parts.some((part) => !/^\d+$/.test(part))) {
        throw new GoogologyError('cli/invalid-number', `--${name} must be a comma-separated list of non-negative integers`);
    }
    const values = parts.map((part) => BigInt(part));
    if (values.some((value) => value > MAX_U64)) {
        throw new GoogologyError('cli/invalid-number', `--${name} contains an index that is too large`);
    }
    return values;
}

function kindOption(options: ParsedOptions): ComparisonKind | undefined {
    const raw = optionText(options, 'kind');
    if (raw === undefined) {
        return undefined;
    }
    const normalized = raw.trim().toLowerCase().replace(/_/g, '-');
    if (normalized === 'finite-size' || normalized === 'size') {
        return 'finite-size';
    }
    if (normalized === 'ordinal-order' || normalized === 'ordinal') {
        return 'ordinal-order';
    }
    if (normalized === 'growth-strength' || normalized === 'growth') {
        return 'growth-strength';
    }
    if (normalized === 'notation-order' || normalized === 'notation' || normalized === 'lexicographic') {
        return 'notation-order';
    }
    throw new GoogologyError(
        'cli/invalid-option',
        `unknown comparison kind \`${raw}\`; use finite-size, ordinal-order, growth-strength or notation-order`,
    );
}

function scaleOf(kind: ComparisonKind | undefined): RankScale {
    if (kind === undefined || kind === 'ordinal-order') return 'ordinal';
    if (kind === 'finite-size') return 'finite-size';
    if (kind === 'notation-order') {
        throw new GoogologyError('compare/kind-not-supported', 'notation-order orders written notation only, so it has no ordinal rank');
    }
    return 'fast-growing';
}

function diagramKindOption(options: ParsedOptions, ctx: CommandContext): DiagramKind {
    const raw = requiredOption(options, ctx, 'kind');
    const normalized = raw.trim().toLowerCase().replace(/_/g, '-');
    if (normalized === 'abyss') return 'abyss';
    if (normalized === 'expansion') return 'expansion';
    if (normalized === 'block') return 'block';
    throw new GoogologyError('cli/invalid-option', `unknown figure kind \`${raw}\`; use abyss, expansion or block`);
}

function expansionModeOption(options: ParsedOptions): ExpansionMode {
    const raw = optionText(options, 'mode');
    if (raw === undefined) return 'fundamental-sequence';
    const normalized = raw.trim().toLowerCase().replace(/_/g, '-');
    if (normalized === 'fundamental-sequence' || normalized === 'samples') return 'fundamental-sequence';
    if (normalized === 'continuous' || normalized === 'chain') return 'continuous';
    throw new GoogologyError(
        'cli/invalid-option',
        `unknown expansion mode \`${raw}\`; use fundamental-sequence or continuous`,
    );
}

function basisOption(options: ParsedOptions): Basis | undefined {
    const raw = optionText(options, 'basis');
    if (raw === undefined) {
        return undefined;
    }
    if (raw === 'native' || raw === 'cnf' || raw === 'veblen' || raw === 'bocf' || raw === 'mocf') {
        return raw;
    }
    throw new GoogologyError('cli/invalid-option', '`--basis` must be native, cnf, veblen, bocf or mocf', {
        params: { basis: raw },
    });
}

function systemOption(options: ParsedOptions): SystemId | undefined {
    const raw = optionText(options, 'system');
    if (raw === undefined) {
        return undefined;
    }
    if (!isSystemId(raw)) {
        throw new GoogologyError('system/unknown', `unknown system \`${raw}\`; use a registered system id`);
    }
    return raw;
}

function exactJson(value: unknown, space?: number): string {
    return JSON.stringify(value, (_key, item: unknown) => (typeof item === 'bigint' ? item.toString() : item), space);
}

function printJson(value: unknown): void {
    process.stdout.write(`${exactJson(value, 2)}\n`);
}

function orderSymbol(order: string | undefined): string {
    if (order === 'less') return '<';
    if (order === 'greater') return '>';
    if (order === 'equal') return '=';
    return '?';
}

function printRules(report: { rules: readonly { id: string }[] }, ctx: CommandContext): void {
    ctx.stdout(`rules: ${report.rules.map((rule) => rule.id).join(', ')}`);
}

function printReasoning(report: { reasoning?: readonly ReasoningView[] }, ctx: CommandContext): void {
    for (const step of report.reasoning ?? []) {
        const params = Object.entries(step.params)
            .map(([key, value]) => `${key}=${typeof value === 'string' ? value : JSON.stringify(value)}`)
            .join(' ');
        ctx.stdout(`  - ${ctx.t(`cli.step.${step.kind}`)} (${step.rule})${params === '' ? '' : ` ${params}`}`);
    }
}

function renderCompare(
    report: CompareResult,
    left: Term,
    right: Term,
    ctx: CommandContext,
    json: boolean,
): number {
    if (json) {
        printJson(report);
        return report.status === 'decided' ? 0 : 1;
    }
    if (report.status !== 'decided') {
        ctx.stdout(`${left.text} ? ${right.text}`);
        ctx.stdout(`kind: ${report.kind}`);
        ctx.stdout(`current rules cannot decide: ${report.reason?.message ?? 'no applicable rule'}`);
        printRules(report, ctx);
        return 1;
    }
    ctx.stdout(`${left.text} ${orderSymbol(report.order)} ${right.text}`);
    ctx.stdout(`kind: ${report.kind}`);
    if (report.comparedIn !== undefined) {
        ctx.stdout(`compared in: ${report.comparedIn}`);
    }
    printBridgePath(report.bridges ?? (report.bridge === undefined ? [] : [report.bridge]), ctx);
    printRules(report, ctx);
    printReasoning(report, ctx);
    return 0;
}

function printBridgePath(
    bridges: readonly { readonly id: string; readonly version: string; readonly preserves: string }[],
    ctx: CommandContext,
): void {
    if (bridges.length === 1) {
        const [bridge] = bridges;
        ctx.stdout(`bridge: ${bridge.id}@${bridge.version} (${bridge.preserves})`);
        return;
    }
    if (bridges.length > 1) {
        ctx.stdout(`bridge path: ${bridges.map((bridge) => `${bridge.id}@${bridge.version}`).join(' -> ')}`);
    }
}

function renderRank(report: RankView, ctx: CommandContext, json: boolean): number {
    if (json) {
        printJson(report);
        return report.status === 'undetermined' || report.status === 'budget_exhausted' ? 1 : 0;
    }
    if (report.status === 'undetermined' || report.status === 'budget_exhausted') {
        ctx.stdout(`scale: ${report.scale}`);
        ctx.stdout(`current rules cannot decide: ${report.reason?.message ?? 'no applicable rule'}`);
        printRules(report, ctx);
        return 1;
    }
    if (report.status === 'exact') {
        ctx.stdout(`exact ${report.scale} rank: ${report.value}`);
    } else {
        ctx.stdout(`interval ${report.scale} rank:`);
        ctx.stdout(`  lower: ${report.lower?.value} (${report.lower?.rule.id})`);
        ctx.stdout(`  upper: ${report.upper?.value} (${report.upper?.rule.id})`);
    }
    printRules(report, ctx);
    printReasoning(report, ctx);
    return 0;
}

function renderFs(report: FsView, term: Term, ctx: CommandContext): void {
    if (report.status === 'expanded' && report.result !== undefined) {
        ctx.stdout(`${term.text}[${report.index}] = ${report.result}`);
        ctx.stdout(`budget: ${report.budget.used}/${report.budget.limit} units`);
        return;
    }
    if (report.status === 'budget-exhausted') {
        ctx.stdout(`${term.text}[${report.index}]: budget exhausted`);
        ctx.stdout(`budget: ${report.budget.used}/${report.budget.limit} units`);
        if (report.reason !== undefined) {
            ctx.stdout(`reason: ${report.reason.message}`);
        }
        return;
    }
    ctx.stdout(`${term.text}[${report.index}]: not applicable`);
    if (report.reason !== undefined) {
        ctx.stdout(`reason: ${report.reason.message}`);
    }
}

function fsExit(report: FsView): number {
    if (report.status === 'expanded') return 0;
    if (report.status === 'budget-exhausted') return 3;
    return 1;
}

function renderConvert(report: ConvertView, term: Term, ctx: CommandContext, json: boolean): number {
    if (json) {
        printJson(report);
        return report.status === 'converted' ? 0 : 1;
    }
    if (report.status === 'undetermined' || report.term === undefined) {
        ctx.stdout(`current rules cannot decide: ${report.reason?.message ?? 'no registered conversion'}`);
        printRules(report, ctx);
        return 1;
    }
    ctx.stdout(`${term.system}:${term.text} -> ${report.term.system}:${report.term.text}`);
    printBridgePath(report.bridges ?? (report.bridge === undefined ? [] : [report.bridge]), ctx);
    printRules(report, ctx);
    printReasoning(report, ctx);
    return 0;
}

function renderStep(report: StepView, ctx: CommandContext, json: boolean): number {
    if (json) {
        printJson(report);
        return report.status === 'not-applicable' ? 1 : 0;
    }
    if (report.status === 'stepped' && report.result !== undefined) {
        ctx.stdout(`${report.system}:${report.input} -> ${report.system}:${report.result}`);
        if (report.ordinalBefore !== undefined && report.ordinalAfter !== undefined) {
            ctx.stdout(`ordinal: ${report.ordinalBefore} -> ${report.ordinalAfter}`);
        }
        printRules(report, ctx);
        printReasoning(report, ctx);
        return 0;
    }
    const label = report.status === 'finished' ? 'finished' : 'not applicable';
    ctx.stdout(`${report.system}:${report.input}: ${label}`);
    if (report.reason !== undefined) {
        ctx.stdout(`reason: ${report.reason.message}`);
    }
    printRules(report, ctx);
    printReasoning(report, ctx);
    return report.status === 'finished' ? 0 : 1;
}

function renderTrace(trace: DerivationTrace, ctx: CommandContext, json: boolean): number {
    if (json) {
        printJson(trace);
        return 0;
    }
    ctx.stdout(`trace ${trace.system}:${trace.start}`);
    for (const step of trace.steps) {
        const ordinal =
            step.ordinalBefore !== undefined && step.ordinalAfter !== undefined
                ? `  [ordinal: ${step.ordinalBefore} -> ${step.ordinalAfter}]`
                : '';
        ctx.stdout(`  ${step.index}. ${step.text}${ordinal}`);
    }
    ctx.stdout(`status: ${trace.reason} after ${trace.steps.length} step${trace.steps.length === 1 ? '' : 's'}`);
    return 0;
}

function renderSystems(ctx: CommandContext): void {
    for (const system of systems()) {
        ctx.stdout(`${system.id}@${system.version} - ${system.domain}`);
        ctx.stdout(`  kinds: ${system.comparisonKinds.join(', ')}`);
        ctx.stdout(`  operations: ${system.operations.join(', ')}`);
        ctx.stdout(`  fundamental sequence: ${system.fundamentalSequence ? 'yes' : 'no'}`);
        ctx.stdout(`  ordinal value: ${system.ordinalValue}`);
    }
    ctx.stdout('bridges:');
    for (const bridge of bridges()) {
        ctx.stdout(`  ${bridge.from} -> ${bridge.to}  ${bridge.id}@${bridge.version}`);
        ctx.stdout(`    domain: ${bridge.domain}`);
        ctx.stdout(`    preserves: ${bridge.preserves}`);
    }
}

function renderRules(ctx: CommandContext): void {
    for (const rule of rules()) {
        ctx.stdout(`${rule.id}  ${rule.system}  v${rule.version}`);
        ctx.stdout(`  domain: ${rule.domain}`);
        ctx.stdout(`  preserves: ${rule.preserves}`);
    }
}

async function guard(ctx: CommandContext, work: () => number | Promise<number>): Promise<number> {
    try {
        return await work();
    } catch (error) {
        if (error instanceof GoogologyError) {
            const key = errorKeys[error.code];
            const localized = key === undefined ? error.message : ctx.t(`cli.error.${key}`);
            const detail = error.message === error.code ? '' : ` (${error.message})`;
            ctx.stderr(`${error.code}: ${localized}${detail}`);
            return exitCode(error);
        }
        ctx.stderr(error instanceof Error ? error.message : String(error));
        return 1;
    }
}

function exitCode(error: GoogologyError): number {
    if (error.code === 'budget/exhausted') {
        return 3;
    }
    if (error.code.startsWith('rule/') || error.code === 'native/error' || error.code === 'internal') {
        return 1;
    }
    return 2;
}

function parseInput(raw: string, system?: SystemId): Term {
    const operand = parseOperand(raw, system);
    return parseTerm(operand.term, operand.system);
}

/** Derivation steps act on the written tree; other systems keep normal parsing. */
function parseDerivationInput(raw: string, system?: SystemId): Term {
    const operand = parseOperand(raw, system);
    if (operand.system === 'hydra') {
        return hydra.parse(operand.term);
    }
    return parseTerm(operand.term, operand.system);
}

function mapStep(term: Term, copies: bigint): StepView {
    const report = service.step(term.system, term.text, copies);
    let status: StepView['status'];
    if (report.status === 'stepped' || report.status === 'finished' || report.status === 'not-applicable') {
        status = report.status;
    } else {
        throw new GoogologyError('native/error', `unknown step status: ${report.status}`);
    }
    return {
        status,
        system: term.system,
        input: term.text,
        result: report.result,
        ordinalBefore: report.ordinal_before,
        ordinalAfter: report.ordinal_after,
        rules: report.rules,
        reasoning: report.reasoning,
        reason: report.reason,
    };
}

function mapTrace(term: Term, maxSteps: number): DerivationTrace {
    if (term.system === 'hydra') {
        return term.battle({ maxSteps });
    }
    if (term.system === 'goodstein') {
        return term.sequence({ maxSteps });
    }
    throw new GoogologyError('rule/not-applicable', `the \`${term.system}\` system has no bounded derivation driver`, {
        params: { system: term.system },
    });
}

function mapFs(term: Term, index: bigint, budget: number, legBasedAscension = false): FsView {
    const report = service.fs(term.system, term.text, index, budget, legBasedAscension ? true : undefined);
    return {
        status: fsStatus(report.status),
        index,
        result: report.result,
        // The wire snapshot is typed as u64, so it crosses as bigint; the CLI
        // display layer keeps the number range its options already enforce.
        budget: {
            limit: Number(report.budget.limit),
            used: Number(report.budget.used),
            remaining: Number(report.budget.remaining),
        },
        rules: report.rules,
        reason: report.reason,
    };
}

/** Narrow the typed wire status to the public union; unknown values are a host bug. */
function fsStatus(status: string): FsView['status'] {
    if (status === 'expanded' || status === 'not-applicable' || status === 'budget-exhausted') {
        return status;
    }
    throw new GoogologyError('native/error', `unknown fundamental-sequence status: ${status}`);
}

/** Narrow the typed wire status to the public union; unknown values are a host bug. */
function rankStatus(status: string): RankView['status'] {
    if (status === 'exact' || status === 'interval') {
        return status;
    }
    if (status === 'undecided') {
        return 'undetermined';
    }
    throw new GoogologyError('native/error', `unknown rank status: ${status}`);
}

function mapRank(term: Term, kind: ComparisonKind): RankView {
    const report = service.rank(term.system, term.text, kind);
    return {
        status: rankStatus(report.status),
        scale: scaleOf(kind),
        value: report.value,
        lower: report.lower,
        upper: report.upper,
        rules: report.rules,
        reasoning: report.reasoning,
        reason: report.reason,
    };
}

function renderGrowth(report: GrowthResult, ctx: CommandContext, json: boolean): number {
    if (json) {
        printJson(report);
        return report.status === 'evaluated' ? 0 : report.status === 'budget_exhausted' ? 3 : 1;
    }
    if (report.status === 'evaluated' && report.ordinal !== undefined && report.value !== undefined) {
        const symbol = report.hierarchy === 'hardy' ? 'H' : report.hierarchy === 'sgh' ? 'G' : 'F';
        ctx.stdout(`ordinal: ${report.ordinal}`);
        ctx.stdout(`${symbol}_${report.ordinal}(${report.index}) = ${report.value}`);
        printBridgePath(report.bridges ?? (report.bridge === undefined ? [] : [report.bridge]), ctx);
        printRules(report, ctx);
        printReasoning(report, ctx);
        return 0;
    }
    if (report.status === 'budget_exhausted') {
        const symbol = report.hierarchy === 'hardy' ? 'H' : report.hierarchy === 'sgh' ? 'G' : 'F';
        ctx.stdout(`${symbol}(${report.index}): budget exhausted`);
        if (report.reason !== undefined) {
            ctx.stdout(`reason: ${report.reason.message}`);
        }
        return 3;
    }
    ctx.stdout(`current rules cannot evaluate this term: ${report.reason?.message ?? 'no rule applies'}`);
    printRules(report, ctx);
    return 1;
}

function mapConvert(term: Term, to: SystemId, require: 'ordinal' | 'image'): ConvertView {
    const report = service.convert({ system: term.system, term: term.text }, to, require);
    return {
        status: report.status === 'converted' ? 'converted' : 'undetermined',
        term:
            report.result === undefined
                ? undefined
                : { system: report.to_system as SystemId, text: report.result.normalized },
        bridge: report.bridge,
        bridges: report.bridges,
        rules: report.rules,
        reasoning: report.reasoning,
        reason: report.reason,
    };
}

cli.command('cmp', 'cli.cmd.cmp')
    .option('--system <system>', 'cli.opt.system')
    .option('--kind <kind>', 'cli.opt.kind')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const left = positional(options, 0, ctx, 'gog cmp <left> <right> [--system <id>] [--kind <kind>]');
            const right = positional(options, 1, ctx, 'gog cmp <left> <right> [--system <id>] [--kind <kind>]');
            const system = systemOption(options);
            const leftTerm = parseInput(left, system);
            const rightTerm = parseInput(right, system ?? leftTerm.system);
            const report = compare(leftTerm, rightTerm, {
                kind: kindOption(options),
                details: true,
            });
            return renderCompare(report, leftTerm, rightTerm, ctx, flag(options, 'json'));
        }),
    );

cli.command('rank', 'cli.cmd.rank')
    .option('--system <system>', 'cli.opt.system')
    .option('--kind <kind>', 'cli.opt.kind')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const term = positional(options, 0, ctx, 'gog rank <term> [--system <id>] [--kind <kind>]');
            const parsed = parseInput(term, systemOption(options));
            const kind = kindOption(options) ?? (parsed.system === 'nat' ? 'finite-size' : 'ordinal-order');
            return renderRank(mapRank(parsed, kind), ctx, flag(options, 'json'));
        }),
    );

cli.command('fs', 'cli.cmd.fs')
    .option('--system <system>', 'cli.opt.system')
    .option('--index <n>', 'cli.opt.index')
    .option('--steps <n>', 'cli.opt.steps')
    .option('--budget <n>', 'cli.opt.budget')
    .option('--leg-based-ascension', 'cli.opt.legBasedAscension')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const term = positional(options, 0, ctx, 'gog fs <term> [--system <id>] [--index <n>] [--steps <k>]');
            const parsed = parseInput(term, systemOption(options));
            const legBasedAscension = legBasedAscensionFlag(options, parsed);
            const start = indexOption(options, 'index', 0n);
            const steps = integerOption(options, 'steps', 1);
            let budget = integerOption(options, 'budget', 8192);
            if (steps < 1) {
                throw new GoogologyError('cli/invalid-number', '--steps must be at least 1');
            }
            const reports: FsView[] = [];
            for (let step = 0; step < steps; step += 1) {
                const report = mapFs(parsed, start + BigInt(step), budget, legBasedAscension);
                reports.push(report);
                budget = Math.max(0, report.budget.remaining);
                if (!flag(options, 'json')) {
                    renderFs(report, parsed, ctx);
                }
                if (report.status !== 'expanded') {
                    break;
                }
            }
            if (flag(options, 'json')) {
                printJson(reports.length === 1 ? reports[0] : reports);
            }
            return reports.length === 0 ? 0 : fsExit(reports[reports.length - 1] as FsView);
        }),
    );

cli.command('step', 'cli.cmd.step')
    .option('--system <system>', 'cli.opt.system')
    .option('--copies <n>', 'cli.opt.copies')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const raw = positional(options, 0, ctx, 'gog step <term> [--system <id>] [--copies <n>]');
            const parsed = parseDerivationInput(raw, systemOption(options));
            const hasCopies = optionText(options, 'copies') !== undefined;
            if (hasCopies && parsed.system !== 'hydra') {
                throw new GoogologyError('cli/invalid-option', '`--copies` only applies to hydra');
            }
            const copies = hasCopies ? BigInt(integerOption(options, 'copies', 1)) : 1n;
            return renderStep(mapStep(parsed, copies), ctx, flag(options, 'json'));
        }),
    );

cli.command('trace', 'cli.cmd.trace')
    .option('--system <system>', 'cli.opt.system')
    .option('--max-steps <n>', 'cli.opt.maxSteps')
    .option('--out <path>', 'cli.opt.traceOut')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, async () => {
            const raw = positional(options, 0, ctx, 'gog trace <term> [--system <id>] [--max-steps <n>] [--out <path>]');
            const parsed = parseDerivationInput(raw, systemOption(options));
            const maxSteps = integerOption(options, 'max-steps', 100);
            if (maxSteps < 1 || maxSteps > 10_000) {
                throw new GoogologyError('cli/invalid-number', '`--max-steps` must be between 1 and 10000');
            }
            const trace = mapTrace(parsed, maxSteps);
            const out = optionText(options, 'out');
            if (out !== undefined) {
                await writeFile(out, `${JSON.stringify(toDerivationTraceRecord(trace), null, 2)}\n`, 'utf8');
            }
            if (flag(options, 'json')) {
                printJson(trace);
                return 0;
            }
            if (out !== undefined) {
                ctx.stdout(`wrote ${out}`);
                return 0;
            }
            return renderTrace(trace, ctx, false);
        }),
    );

cli.command('fgh', 'cli.cmd.fgh')
    .option('--system <system>', 'cli.opt.system')
    .option('--index <n>', 'cli.opt.index')
    .option('--budget <n>', 'cli.opt.budget')
    .option('--basis <basis>', 'cli.opt.basis')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const term = positional(options, 0, ctx, 'gog fgh <term> [--system <id>] [--index <n>] [--budget <n>] [--basis <basis>]');
            const parsed = parseInput(term, systemOption(options));
            const index = indexOption(options, 'index', 0n);
            const budget = integerOption(options, 'budget', 8192);
            const report = fgh(parsed, index, { budget, details: true, basis: basisOption(options) });
            return renderGrowth(report, ctx, flag(options, 'json'));
        }),
    );

cli.command('hardy', 'cli.cmd.hardy')
    .option('--system <system>', 'cli.opt.system')
    .option('--index <n>', 'cli.opt.index')
    .option('--budget <n>', 'cli.opt.budget')
    .option('--basis <basis>', 'cli.opt.basis')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const term = positional(options, 0, ctx, 'gog hardy <term> [--system <id>] [--index <n>] [--budget <n>] [--basis <basis>]');
            const parsed = parseInput(term, systemOption(options));
            const index = indexOption(options, 'index', 0n);
            const budget = integerOption(options, 'budget', 8192);
            const report = hardy(parsed, index, { budget, details: true, basis: basisOption(options) });
            return renderGrowth(report, ctx, flag(options, 'json'));
        }),
    );

cli.command('sgh', 'cli.cmd.sgh')
    .option('--system <system>', 'cli.opt.system')
    .option('--index <n>', 'cli.opt.index')
    .option('--budget <n>', 'cli.opt.budget')
    .option('--basis <basis>', 'cli.opt.basis')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const term = positional(options, 0, ctx, 'gog sgh <term> [--system <id>] [--index <n>] [--budget <n>] [--basis <basis>]');
            const parsed = parseInput(term, systemOption(options));
            const index = indexOption(options, 'index', 0n);
            const budget = integerOption(options, 'budget', 8192);
            const report = sgh(parsed, index, { budget, details: true, basis: basisOption(options) });
            return renderGrowth(report, ctx, flag(options, 'json'));
        }),
    );

cli.command('conv', 'cli.cmd.conv')
    .option('--system <system>', 'cli.opt.system')
    .option('--to <system>', 'cli.opt.to')
    .option('--require <relation>', 'cli.opt.require')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const term = positional(options, 0, ctx, 'gog conv <term> --to <system> [--system <id>] [--require <relation>]');
            const to = requiredOption(options, ctx, 'to');
            if (!isSystemId(to)) {
                throw new GoogologyError('system/unknown', `unknown target system \`${to}\`; use a registered system id`);
            }
            const require = options.require ?? 'ordinal';
            if (require !== 'ordinal' && require !== 'image') {
                throw new GoogologyError('input/out-of-domain', '`--require` must be `ordinal` or `image`', {
                    params: { require },
                });
            }
            const parsed = parseInput(term, systemOption(options));
            return renderConvert(mapConvert(parsed, to, require), parsed, ctx, flag(options, 'json'));
        }),
    );

/** Writes every requested output as one transaction: either all targets update or none do. */
async function writeOutputs(files: readonly { readonly target: string; readonly content: string }[]): Promise<void> {
    const normalized = files.map((file) => ({
        ...file,
        resolved: path.resolve(file.target),
    }));
    const seen = new Map<string, string>();
    for (const file of normalized) {
        const key = process.platform === 'win32' ? file.resolved.toLowerCase() : file.resolved;
        const previous = seen.get(key);
        if (previous !== undefined) {
            throw new GoogologyError('diagram/invalid-option', 'two draw outputs resolve to the same path', {
                params: { path: file.target, previous },
            });
        }
        seen.set(key, file.target);
    }
    const staged: { resolved: string; temporary: string; content: string }[] = [];
    const cleanup = async (): Promise<void> => {
        await Promise.all(staged.map((file) => unlink(file.temporary).catch(() => undefined)));
    };
    for (const [index, file] of normalized.entries()) {
        const temporary = `${file.resolved}.tmp-${process.pid}-${Date.now()}-${index}`;
        try {
            await writeFile(temporary, file.content, 'utf8');
        } catch (error) {
            await cleanup();
            throw new GoogologyError(
                'diagram/invalid-option',
                `could not stage output \`${file.target}\`: ${error instanceof Error ? error.message : String(error)}`,
                { params: { path: file.target } },
            );
        }
        staged.push({ resolved: file.resolved, temporary, content: file.content });
    }
    const previous: (Buffer | undefined)[] = [];
    try {
        for (const file of staged) {
            try {
                previous.push(await readFile(file.resolved));
            } catch {
                previous.push(undefined);
            }
        }
    } catch (error) {
        await cleanup();
        throw error;
    }
    const committed: number[] = [];
    try {
        for (const [index, file] of staged.entries()) {
            await rename(file.temporary, file.resolved);
            committed.push(index);
        }
    } catch (error) {
        for (const index of committed.reverse()) {
            const file = staged[index]!;
            if (previous[index] === undefined) {
                await unlink(file.resolved).catch(() => undefined);
            } else {
                await writeFile(file.resolved, previous[index]!).catch(() => undefined);
            }
        }
        await cleanup();
        throw new GoogologyError(
            'diagram/invalid-option',
            `could not commit draw outputs: ${error instanceof Error ? error.message : String(error)}`,
        );
    }
}

cli.command('draw', 'cli.cmd.draw')
    .option('--system <system>', 'cli.opt.system')
    .option('--kind <kind>', 'cli.opt.diagramKind')
    .option('--view <view>', 'cli.opt.diagramView')
    .option('--track <n>', 'cli.opt.diagramTrack')
    .option('--mode <mode>', 'cli.opt.mode')
    .option('--record <path>', 'cli.opt.record')
    .option('--trace <path>', 'cli.opt.traceRecord')
    .option('--trace-out <path>', 'cli.opt.drawTraceOut')
    .option('--sampling <path>', 'cli.opt.samplingRecord')
    .option('--sampling-out <path>', 'cli.opt.drawSamplingOut')
    .option('--take <n>', 'cli.opt.take')
    .option('--index <n>', 'cli.opt.index')
    .option('--indices <list>', 'cli.opt.indices')
    .option('--steps <n>', 'cli.opt.drawSteps')
    .option('--budget <n>', 'cli.opt.budget')
    .option('--leg-based-ascension', 'cli.opt.legBasedAscension')
    .option('--out <path>', 'cli.opt.out')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, async () => {
            const raw = positional(
                options,
                0,
                ctx,
                'gog draw <term> --kind abyss|expansion|block [--system <id>] [--view numbers|matrix] [--track <n>] [--mode fundamental-sequence|continuous] [--steps <n>] [--trace <path>] [--trace-out <path>] [--take <n>] [--indices <i,j,...>] [--index <n>] [--budget <n>] [--record <path>] [--out <path>] [--json]',
            );
            const kind = diagramKindOption(options, ctx);
            const mode = expansionModeOption(options);
            const take = integerOption(options, 'take', 4);
            const index = indexOption(options, 'index', 0n);
            const indices = indicesOption(options, 'indices');
            const budget = integerOption(options, 'budget', 8192);
            const tracePath = optionText(options, 'trace');
            const traceOutPath = optionText(options, 'trace-out');
            const samplingPath = optionText(options, 'sampling');
            const samplingOutPath = optionText(options, 'sampling-out');
            if (optionText(options, 'record') !== undefined && kind !== 'block') {
                throw new GoogologyError('diagram/invalid-option', '`--record` applies only to `--kind block`');
            }
            let traceRecord: DerivationTraceRecord | ExpansionTraceRecord | undefined;
            let samplingRecord: SamplingRecord | undefined;
            let parsed: Term;
            if (samplingPath !== undefined) {
                if (kind !== 'expansion') {
                    throw new GoogologyError('diagram/invalid-option', '`--sampling` applies only to `--kind expansion`');
                }
                if (
                    optionText(options, 'steps') !== undefined ||
                    optionText(options, 'record') !== undefined ||
                    tracePath !== undefined ||
                    traceOutPath !== undefined ||
                    samplingOutPath !== undefined ||
                    indices !== undefined ||
                    optionText(options, 'index') !== undefined ||
                    optionText(options, 'mode') !== undefined ||
                    optionText(options, 'take') !== undefined ||
                    optionText(options, 'budget') !== undefined ||
                    flag(options, 'leg-based-ascension')
                ) {
                    throw new GoogologyError(
                        'diagram/invalid-option',
                        '`--sampling` cannot be combined with `--steps`, `--record`, `--trace`, `--trace-out`, `--sampling-out`, `--index`, `--indices`, `--mode`, `--take`, `--budget` or `--leg-based-ascension`',
                    );
                }
                let stored: unknown;
                try {
                    stored = JSON.parse(await readFile(samplingPath, 'utf8'));
                } catch (error) {
                    throw new GoogologyError(
                        'diagram/invalid-option',
                        `could not read sampling record \`${samplingPath}\`: ${error instanceof Error ? error.message : String(error)}`,
                    );
                }
                const record = parseSamplingRecord(stored);
                samplingRecord = record;
                const givenSystem = systemOption(options);
                if (givenSystem !== undefined && givenSystem !== record.system) {
                    throw new GoogologyError('diagram/invalid-option', '`--system` does not match the sampling record system', {
                        params: { system: givenSystem },
                    });
                }
                parsed = parseDerivationInput(raw, givenSystem ?? record.system);
                if (parsed.system !== record.system) {
                    throw new GoogologyError('diagram/invalid-option', 'the term system does not match the sampling record', {
                        params: { system: parsed.system },
                    });
                }
                if (parsed.text !== record.source) {
                    throw new GoogologyError('diagram/invalid-option', 'the term does not match the sampling record source', {
                        params: { expected: record.source, value: parsed.text },
                    });
                }
            } else if (tracePath !== undefined) {
                if (kind !== 'expansion') {
                    throw new GoogologyError('diagram/invalid-option', '`--trace` applies only to `--kind expansion`');
                }
                if (
                    optionText(options, 'steps') !== undefined ||
                    optionText(options, 'record') !== undefined ||
                    indices !== undefined ||
                    optionText(options, 'index') !== undefined ||
                    optionText(options, 'mode') !== undefined ||
                    optionText(options, 'take') !== undefined ||
                    optionText(options, 'budget') !== undefined ||
                    traceOutPath !== undefined ||
                    samplingOutPath !== undefined
                ) {
                    throw new GoogologyError(
                        'diagram/invalid-option',
                        '`--trace` cannot be combined with `--steps`, `--record`, `--index`, `--indices`, `--mode`, `--take`, `--budget`, `--trace-out` or `--sampling-out`',
                    );
                }
                let stored: unknown;
                try {
                    stored = JSON.parse(await readFile(tracePath, 'utf8'));
                } catch (error) {
                    throw new GoogologyError(
                        'diagram/invalid-option',
                        `could not read trace record \`${tracePath}\`: ${error instanceof Error ? error.message : String(error)}`,
                    );
                }
                if (typeof stored !== 'object' || stored === null || Array.isArray(stored)) {
                    throw new GoogologyError('diagram/invalid-option', 'a saved trace record must be a JSON object');
                }
                const storedObject = stored as Record<string, unknown>;
                let recordSystem: SystemId;
                let recordSource: string;
                if ('start' in storedObject) {
                    const record = parseDerivationTraceRecord(stored);
                    traceRecord = record;
                    recordSystem = record.system;
                    recordSource = record.start;
                } else if ('source' in storedObject) {
                    const record = parseExpansionTraceRecord(stored);
                    traceRecord = record;
                    recordSystem = record.system;
                    recordSource = record.source;
                } else {
                    throw new GoogologyError(
                        'diagram/invalid-option',
                        'a saved trace record must contain `start` (derivation) or `source` (continuous expansion)',
                    );
                }
                const givenSystem = systemOption(options);
                if (givenSystem !== undefined && givenSystem !== recordSystem) {
                    throw new GoogologyError('diagram/invalid-option', '`--system` does not match the trace record system', {
                        params: { system: givenSystem },
                    });
                }
                parsed = parseDerivationInput(raw, givenSystem ?? recordSystem);
                if (parsed.system !== recordSystem) {
                    throw new GoogologyError('diagram/invalid-option', 'the term system does not match the trace record', {
                        params: { system: parsed.system },
                    });
                }
                if (parsed.text !== recordSource) {
                    throw new GoogologyError('diagram/invalid-option', 'the term does not match the trace record source', {
                        params: { expected: recordSource, value: parsed.text },
                    });
                }
            } else {
                const inputSystem = systemOption(options);
                parsed = optionText(options, 'steps') !== undefined || traceOutPath !== undefined
                    ? parseDerivationInput(raw, inputSystem)
                    : parseInput(raw, inputSystem);
            }
            if (take < 1) {
                throw new GoogologyError('diagram/invalid-option', '`--take` must be at least 1');
            }
            if (
                kind === 'abyss' &&
                (indices !== undefined ||
                    optionText(options, 'index') !== undefined ||
                    optionText(options, 'mode') !== undefined ||
                    optionText(options, 'budget') !== undefined)
            ) {
                throw new GoogologyError('diagram/invalid-option', '`--index`, `--indices`, `--mode` and `--budget` apply only to `--kind expansion` or `--kind block`');
            }
            if (
                kind === 'block' &&
                (indices !== undefined || optionText(options, 'mode') !== undefined)
            ) {
                throw new GoogologyError('diagram/invalid-option', '`--indices` and `--mode` apply only to `--kind expansion`');
            }
            if (
                kind !== 'abyss' &&
                (optionText(options, 'view') !== undefined || optionText(options, 'track') !== undefined)
            ) {
                throw new GoogologyError('diagram/invalid-option', '`--view` and `--track` apply only to `--kind abyss`');
            }
            if (indices !== undefined && mode === 'continuous') {
                throw new GoogologyError('diagram/invalid-option', '`--indices` applies only to fundamental-sequence sampling; continuous expansion uses one `--index`');
            }
            if (indices !== undefined && optionText(options, 'take') !== undefined) {
                throw new GoogologyError('diagram/invalid-option', '`--indices` and `--take` cannot be combined');
            }
            const rawSteps = optionText(options, 'steps');
            let derivationSteps: number | undefined;
            if (rawSteps !== undefined) {
                if (kind !== 'expansion') {
                    throw new GoogologyError('diagram/invalid-option', '`--steps` applies only to `--kind expansion`');
                }
                if (parsed.system !== 'goodstein' && parsed.system !== 'hydra') {
                    throw new GoogologyError('diagram/invalid-option', '`--steps` applies only to the goodstein and hydra derivation systems', {
                        params: { system: parsed.system },
                    });
                }
                if (
                    indices !== undefined ||
                    optionText(options, 'index') !== undefined ||
                    optionText(options, 'mode') !== undefined ||
                    optionText(options, 'record') !== undefined ||
                    optionText(options, 'trace') !== undefined ||
                    samplingPath !== undefined ||
                    samplingOutPath !== undefined ||
                    optionText(options, 'take') !== undefined ||
                    optionText(options, 'budget') !== undefined
                ) {
                    throw new GoogologyError(
                        'diagram/invalid-option',
                        '`--steps` cannot be combined with `--index`, `--indices`, `--mode`, `--record`, `--trace`, `--sampling`, `--sampling-out`, `--take` or `--budget`',
                    );
                }
                derivationSteps = integerOption(options, 'steps', 0);
                if (derivationSteps < 1) {
                    throw new GoogologyError('diagram/invalid-option', '`--steps` must be at least 1');
                }
            }
            if (traceOutPath !== undefined) {
                if (kind !== 'expansion') {
                    throw new GoogologyError('diagram/invalid-option', '`--trace-out` applies only to `--kind expansion`');
                }
                if (mode !== 'continuous' || optionText(options, 'mode') === undefined) {
                    throw new GoogologyError('diagram/invalid-option', '`--trace-out` requires `--mode continuous`');
                }
                if (
                    optionText(options, 'steps') !== undefined ||
                    optionText(options, 'record') !== undefined ||
                    indices !== undefined ||
                    optionText(options, 'view') !== undefined ||
                    optionText(options, 'track') !== undefined ||
                    samplingPath !== undefined ||
                    samplingOutPath !== undefined
                ) {
                    throw new GoogologyError(
                        'diagram/invalid-option',
                        '`--trace-out` cannot be combined with `--steps`, `--record`, `--indices`, `--view`, `--track`, `--sampling` or `--sampling-out`',
                    );
                }
            }
            if (samplingOutPath !== undefined) {
                if (kind !== 'expansion') {
                    throw new GoogologyError('diagram/invalid-option', '`--sampling-out` applies only to `--kind expansion`');
                }
                if (mode !== 'fundamental-sequence' || optionText(options, 'mode') === undefined) {
                    throw new GoogologyError('diagram/invalid-option', '`--sampling-out` requires `--mode fundamental-sequence`');
                }
                if (
                    optionText(options, 'steps') !== undefined ||
                    optionText(options, 'record') !== undefined ||
                    tracePath !== undefined ||
                    traceOutPath !== undefined ||
                    samplingPath !== undefined ||
                    optionText(options, 'view') !== undefined ||
                    optionText(options, 'track') !== undefined
                ) {
                    throw new GoogologyError(
                        'diagram/invalid-option',
                        '`--sampling-out` cannot be combined with `--steps`, `--record`, `--trace`, `--trace-out`, `--sampling`, `--view` or `--track`',
                    );
                }
            }
            const legBasedAscension = flag(options, 'leg-based-ascension');
            if (legBasedAscension) {
                if (kind !== 'expansion' && kind !== 'block') {
                    throw new GoogologyError('diagram/invalid-option', '`--leg-based-ascension` applies only to `--kind expansion` or `--kind block`');
                }
                if (parsed.system !== 'w-y') {
                    throw new GoogologyError('cli/invalid-option', '`--leg-based-ascension` only applies to the w-y system');
                }
            }
            let continuousTrace: ExpansionTrace | undefined;
            let sampled: Sampling<OrdinalTerm> | undefined;
            const figure =
                kind === 'abyss'
                    ? drawAbyss(parsed, options)
                    : kind === 'block'
                      ? await drawBlock(parsed, options, index, budget, legBasedAscension, optionText(options, 'index') !== undefined)
                      : samplingRecord !== undefined
                        ? expansion(samplingRecord)
                        : derivationSteps !== undefined
                          ? drawStepChain(parsed, derivationSteps)
                          : traceRecord !== undefined
                            ? reduction(traceRecord)
                            : drawExpansion(
                                  parsed,
                                  mode,
                                  take,
                                  index,
                                  indices,
                                  budget,
                                  optionText(options, 'index') !== undefined,
                                  legBasedAscension,
                                  traceOutPath === undefined
                                      ? undefined
                                      : (trace) => {
                                            continuousTrace = trace;
                                        },
                                  samplingOutPath === undefined
                                      ? undefined
                                      : (sampling) => {
                                            sampled = sampling;
                                        },
                              );
            const outputs: { target: string; content: string }[] = [];
            if (traceOutPath !== undefined && continuousTrace !== undefined) {
                outputs.push({
                    target: traceOutPath,
                    content: `${JSON.stringify(toExpansionTraceRecord(continuousTrace), null, 2)}\n`,
                });
            }
            if (samplingOutPath !== undefined) {
                if (sampled === undefined) {
                    throw new GoogologyError('diagram/invalid-option', '`--sampling-out` only supports fundamental-sequence sampling');
                }
                outputs.push({
                    target: samplingOutPath,
                    content: `${JSON.stringify(toSamplingRecord(sampled), null, 2)}\n`,
                });
            }
            const out = optionText(options, 'out');
            if (out !== undefined) {
                outputs.push({ target: out, content: figure.svg });
            }
            await writeOutputs(outputs);
            if (flag(options, 'json')) {
                printJson(figure.summary);
            } else if (out === undefined) {
                process.stdout.write(figure.svg.endsWith('\n') ? figure.svg : `${figure.svg}\n`);
            } else {
                ctx.stdout(`wrote ${out}`);
            }
            return 0;
        }),
    );

function trackOption(options: ParsedOptions): number | undefined {
    const raw = optionText(options, 'track');
    if (raw === undefined) return undefined;
    const text = raw.trim();
    if (!/^-?\d+$/.test(text)) {
        throw new GoogologyError('cli/invalid-number', '`--track` must be an integer column index');
    }
    const value = Number(text);
    if (!Number.isSafeInteger(value)) {
        throw new GoogologyError('cli/invalid-number', '`--track` is too large');
    }
    return value;
}

function drawAbyss(term: Term, options: ParsedOptions) {
    const view = optionText(options, 'view') as AbyssView | undefined;
    return abyss(term, { view, track: trackOption(options) });
}

function recordInteger(raw: unknown, where: string, legacy: string[]): number | undefined {
    void legacy;
    if (raw === undefined || raw === null) {
        return undefined;
    }
    if (typeof raw === 'number' && Number.isSafeInteger(raw) && raw >= 0) {
        return raw;
    }
    throw new GoogologyError('diagram/invalid-option', `the block record field \`${where}\` must be a non-negative integer`, {
        params: { field: where, value: String(raw) },
    });
}

function recordStrings(raw: unknown, where: string, required: boolean, legacy: string[]): readonly string[] | undefined {
    void legacy;
    if (raw === undefined) {
        if (required) {
            throw new GoogologyError('diagram/invalid-option', `the block record is missing \`${where}\``, {
                params: { field: where },
            });
        }
        return undefined;
    }
    if (!Array.isArray(raw) || raw.some((item) => typeof item !== 'string')) {
        throw new GoogologyError('diagram/invalid-option', `the block record field \`${where}\` must be an array of strings`, {
            params: { field: where },
        });
    }
    return [...(raw as string[])];
}

function diagramBlockFromRecord(raw: unknown, where: string, legacy: string[]): DiagramBlock {
    if (typeof raw !== 'object' || raw === null || Array.isArray(raw)) {
        throw new GoogologyError('diagram/invalid-option', `the ${where} must be a JSON object`);
    }
    const source = raw as Record<string, unknown>;
    if (source.parent !== undefined || source.active_row !== undefined) {
        throw new GoogologyError('diagram/invalid-option', `the ${where} uses a legacy field alias; use root and activeRow`, {
            params: { field: where },
        });
    }
    const root = recordInteger(source.root, `${where}.root`, legacy);
    const activeRow = recordInteger(source.activeRow, `${where}.activeRow`, legacy);
    const width = recordInteger(source.width, `${where}.width`, legacy);
    const good = recordStrings(source.good, `${where}.good`, true, legacy)!;
    const bad = recordStrings(source.bad, `${where}.bad`, true, legacy)!;
    const added = recordStrings(source.added, `${where}.added`, true, legacy)!;
    const delta = recordStrings(source.delta, `${where}.delta`, true, legacy)!;
    const ascendedRaw = source.ascended;
    if (!Array.isArray(ascendedRaw)) {
        throw new GoogologyError('diagram/invalid-option', `the block record is missing \`${where}.ascended\``);
    }
    const ascended = ascendedRaw.map((item, index) => {
        if (typeof item !== 'object' || item === null) {
            throw new GoogologyError('diagram/invalid-option', `the block record field \`${where}.ascended[${index}]\` is malformed`);
        }
        const cell = item as Record<string, unknown>;
        const column = recordInteger(cell.column, `${where}.ascended[${index}].column`, legacy);
        const row = recordInteger(cell.row, `${where}.ascended[${index}].row`, legacy);
        if (column === undefined || row === undefined) {
            throw new GoogologyError('diagram/invalid-option', `the block record field \`${where}.ascended[${index}]\` needs column and row`);
        }
        return { column, row };
    });
    const candidatesRaw = source.candidates;
    if (!Array.isArray(candidatesRaw)) {
        throw new GoogologyError('diagram/invalid-option', `the block record is missing \`${where}.candidates\``);
    }
    const candidates = candidatesRaw.map((item, index) => {
        if (typeof item !== 'object' || item === null) {
            throw new GoogologyError('diagram/invalid-option', `the block record field \`${where}.candidates[${index}]\` is malformed`);
        }
        const candidate = item as Record<string, unknown>;
        if (
            typeof candidate.column !== 'number' ||
            !Number.isSafeInteger(candidate.column) ||
            candidate.column < 0 ||
            typeof candidate.value !== 'string' ||
            typeof candidate.accepted !== 'boolean'
        ) {
            throw new GoogologyError('diagram/invalid-option', `the block record field \`${where}.candidates[${index}]\` is malformed`);
        }
        let relation: 'less' | 'equal' | 'greater' | undefined;
        if (candidate.relation !== undefined) {
            if (candidate.relation !== 'less' && candidate.relation !== 'equal' && candidate.relation !== 'greater') {
                throw new GoogologyError('diagram/invalid-option', `the block record field \`${where}.candidates[${index}].relation\` must be less, equal or greater`);
            }
            relation = candidate.relation;
        }
        return {
            column: candidate.column,
            value: candidate.value,
            accepted: candidate.accepted,
            ...(relation === undefined ? {} : { relation }),
        };
    });
    const copiesRaw = source.copies;
    if (typeof copiesRaw !== 'string' || !/^(0|[1-9]\d*)$/.test(copiesRaw)) {
        throw new GoogologyError('diagram/invalid-option', `the block record field \`${where}.copies\` must be a canonical decimal string`);
    }
    const copies = BigInt(copiesRaw);
    if (typeof source.result !== 'string') {
        throw new GoogologyError('diagram/invalid-option', `the block record is missing \`${where}.result\``);
    }
    if (source.rule !== undefined && typeof source.rule !== 'string') {
        throw new GoogologyError('diagram/invalid-option', `the block record field \`${where}.rule\` must be a string`);
    }
    return {
        ...(typeof source.rule === 'string' ? { rule: source.rule } : {}),
        ...(root === undefined ? {} : { root }),
        ...(activeRow === undefined ? {} : { activeRow }),
        ...(width === undefined ? {} : { width }),
        good,
        bad,
        copies,
        ...(typeof source.head === 'string' ? { head: source.head } : {}),
        ...(typeof source.removed === 'string' ? { removed: source.removed } : {}),
        added,
        delta,
        ascended,
        result: source.result,
        candidates,
    };
}

function blockRecordConsistency(
    record: DiagramBlock,
    term: Term,
    stepText: string,
    rule: string,
    where: string,
): void {
    if (record.rule !== undefined && record.rule !== rule) {
        throw new GoogologyError('diagram/invalid-option', `the ${where} rule does not match the selected step`, {
            params: { field: `${where}.rule`, expected: rule, value: record.rule },
        });
    }
    if (record.result !== stepText) {
        throw new GoogologyError('diagram/invalid-option', `the ${where} result does not match the selected step output`, {
            params: { field: `${where}.result`, expected: stepText, value: record.result },
        });
    }
    if (record.root !== undefined && record.root > record.good.length) {
        throw new GoogologyError('diagram/invalid-option', `the ${where} root points past its retained prefix`, {
            params: { field: `${where}.root`, value: record.root },
        });
    }
    if (term.system === 'bms' && record.activeRow !== undefined) {
        const column = /\(([^()]*)\)/.exec(stepText);
        const rows = column === null ? 0 : column[1].split(',').length;
        if (record.activeRow >= rows) {
            throw new GoogologyError('diagram/invalid-option', `the ${where} activeRow points outside the matrix`, {
                params: { field: `${where}.activeRow`, value: record.activeRow },
            });
        }
    }
    if (BigInt(record.added.length) !== BigInt(record.bad.length) * record.copies) {
        throw new GoogologyError('diagram/invalid-option', `the ${where} copies disagree with its added columns`, {
            params: {
                field: `${where}.copies`,
                expected: record.bad.length,
                value: record.copies.toString(),
            },
        });
    }
    if (term.system === 'bms' || term.system === 'pss' || term.system === 'prss') {
        const joiner = term.system === 'prss' ? ',' : '';
        const expected = [...record.good, ...record.added].join(joiner);
        if (record.result !== expected) {
            throw new GoogologyError('diagram/invalid-option', `the ${where} result contradicts its good and added columns`, {
                params: { field: `${where}.result`, expected, value: record.result },
            });
        }
    }
}

function blockFromRunRecord(
    raw: Record<string, unknown>,
    term: Term,
    requestedIndex: bigint | undefined,
    legBasedAscension: boolean,
): DiagramBlock {
    const source = raw.source;
    if (typeof source !== 'object' || source === null || Array.isArray(source)) {
        throw new GoogologyError('diagram/invalid-option', 'the run record must carry a typed source term');
    }
    const typed = source as Record<string, unknown>;
    if (typeof typed.system !== 'string' || typeof typed.text !== 'string' || typeof typed.ruleset !== 'string') {
        throw new GoogologyError('diagram/invalid-option', 'the run record source must carry system, ruleset and text');
    }
    if (typed.system !== term.system) {
        throw new GoogologyError('diagram/invalid-option', 'the run record belongs to another system', {
            params: { expected: term.system, value: typed.system },
        });
    }
    if (raw.ruleset !== term.ruleset || typed.ruleset !== term.ruleset) {
        throw new GoogologyError('diagram/invalid-option', 'the run record ruleset does not match the requested term', {
            params: { expected: term.ruleset, value: String(raw.ruleset) },
        });
    }
    if (typed.text !== term.text) {
        throw new GoogologyError('diagram/invalid-option', 'the run record belongs to another source term', {
            params: { field: 'source.text', expected: term.text, value: typed.text },
        });
    }
    const plan = raw.plan;
    if (typeof plan !== 'object' || plan === null || Array.isArray(plan)) {
        throw new GoogologyError('diagram/invalid-option', 'the run record has no plan');
    }
    const typedPlan = plan as Record<string, unknown>;
    if (typedPlan.op !== 'fs') {
        throw new GoogologyError('diagram/invalid-option', 'block records require a fundamental-sequence fs plan', {
            params: { field: 'plan.op', value: String(typedPlan.op) },
        });
    }
    if (!Array.isArray(typedPlan.indices) || typedPlan.indices.some((item) => typeof item !== 'string' || !/^(0|[1-9]\d*)$/.test(item))) {
        throw new GoogologyError('diagram/invalid-option', 'the run record fs plan indices must be canonical decimal strings', {
            params: { field: 'plan.indices' },
        });
    }
    const planIndices = typedPlan.indices as string[];
    if (!Array.isArray(raw.steps)) {
        throw new GoogologyError('diagram/invalid-option', 'the run record has no steps array');
    }
    type Candidate = { index: number; step: Record<string, unknown>; raw: unknown; rule: string; output: string };
    const candidates: Candidate[] = [];
    for (const [index, value] of (raw.steps as unknown[]).entries()) {
        const where = `steps[${index}]`;
        if (typeof value !== 'object' || value === null || Array.isArray(value)) {
            throw new GoogologyError('diagram/invalid-option', `the run record ${where} must be an object`);
        }
        const step = value as Record<string, unknown>;
        const offset = step.offset;
        if (typeof offset !== 'number' || !Number.isSafeInteger(offset) || offset < 0 || offset >= planIndices.length) {
            throw new GoogologyError('diagram/invalid-option', `the run record ${where}.offset is outside its fs plan`, {
                params: { field: `${where}.offset`, value: String(offset) },
            });
        }
        if (step.input !== planIndices[offset]) {
            throw new GoogologyError('diagram/invalid-option', `the run record ${where}.input must match plan.indices[${offset}]`, {
                params: { field: `${where}.input`, expected: planIndices[offset], value: String(step.input) },
            });
        }
        if (step.from !== term.text || typeof step.to !== 'string' || typeof step.rule !== 'string') {
            throw new GoogologyError('diagram/invalid-option', `the run record ${where} does not continue the requested term`, {
                params: { field: where },
            });
        }
        let primary: unknown;
        if (term.system === 'bms') {
            primary = step.bms;
            if (primary !== undefined && step.block !== undefined) {
                throw new GoogologyError('diagram/invalid-option', `the run record ${where} carries both bms and block records`, {
                    params: { field: where },
                });
            }
            if (primary === undefined) primary = step.block;
        } else if (term.system === '0-y' || term.system === '1-y' || term.system === 'w-y') {
            primary = step.block ?? step.y;
            if (step.block !== undefined && step.y !== undefined && step.block !== step.y) {
                throw new GoogologyError('diagram/invalid-option', `the run record ${where} carries conflicting y and block records`, {
                    params: { field: where },
                });
            }
        } else {
            primary = step.block;
        }
        if (primary !== undefined) {
            candidates.push({ index, step, raw: primary, rule: step.rule, output: step.to as string });
        }
    }
    if (candidates.length === 0) {
        throw new GoogologyError('diagram/invalid-option', 'the run record has no step carrying a block record');
    }
    let chosen: Candidate;
    if (requestedIndex === undefined) {
        if (candidates.length !== 1) {
            throw new GoogologyError(
                'diagram/invalid-option',
                `the run record has ${candidates.length} block-bearing steps; choose one explicitly with --index`,
                { params: { field: 'steps', count: candidates.length } },
            );
        }
        chosen = candidates[0]!;
    } else {
        const matched = candidates.filter((candidate) => {
            const offset = candidate.step.offset as number;
            return planIndices[offset] === requestedIndex.toString();
        });
        if (matched.length === 0) {
            throw new GoogologyError('diagram/invalid-option', 'the run record has no block step at the requested observation index', {
                params: { field: '--index', value: requestedIndex.toString() },
            });
        }
        if (matched.length !== 1) {
            throw new GoogologyError('diagram/invalid-option', 'the requested observation index selects more than one block step', {
                params: { field: '--index', value: requestedIndex.toString() },
            });
        }
        chosen = matched[0]!;
    }
    const where = `steps[${chosen.index}]`;
    if (legBasedAscension && chosen.rule !== 'w-y/fundamental-sequence@2') {
        throw new GoogologyError('diagram/invalid-option', 'the selected step was not recorded with legBasedAscension=true', {
            params: { field: `${where}.rule`, value: chosen.rule },
        });
    }
    const record = diagramBlockFromRecord(chosen.raw, where, []);
    blockRecordConsistency({ ...record, rule: record.rule ?? chosen.rule }, term, chosen.output, chosen.rule, where);
    return { ...record, rule: record.rule ?? chosen.rule };
}

function blockFromSamplingRecord(
    raw: Record<string, unknown>,
    term: Term,
    requestedIndex: bigint | undefined,
    legBasedAscension: boolean,
): DiagramBlock {
    const sampling = parseSamplingRecord(raw);
    if (sampling.system !== term.system) {
        throw new GoogologyError('diagram/invalid-option', 'the sampling record belongs to another system', {
            params: { expected: term.system, value: sampling.system },
        });
    }
    if (sampling.source !== term.text || sampling.ruleset !== term.ruleset) {
        throw new GoogologyError('diagram/invalid-option', 'the sampling record does not match the requested source term and ruleset', {
            params: { expected: term.text, value: sampling.source },
        });
    }
    const candidates: Array<{ entry: (typeof sampling.entries)[number]; index: number; raw: unknown }> = [];
    for (const [index, entry] of sampling.entries.entries()) {
        const rawEntry = entry.block ?? entry.bms ?? entry.y;
        if (rawEntry !== undefined) {
            candidates.push({ entry, index, raw: rawEntry });
        }
    }
    if (candidates.length === 0) {
        throw new GoogologyError('diagram/invalid-option', 'the sampling record has no block-bearing entry');
    }
    let matched: typeof candidates;
    if (requestedIndex === undefined) {
        if (candidates.length !== 1) {
            throw new GoogologyError('diagram/invalid-option', 'the sampling record has several block entries; choose one with --index', {
                params: { field: 'entries', count: candidates.length },
            });
        }
        matched = candidates;
    } else {
        matched = candidates.filter((candidate) => candidate.entry.index === requestedIndex.toString());
        if (matched.length === 0) {
            throw new GoogologyError('diagram/invalid-option', 'the sampling record has no block entry at the requested index', {
                params: { field: '--index', value: requestedIndex.toString() },
            });
        }
        if (matched.length !== 1) {
            throw new GoogologyError('diagram/invalid-option', 'the requested index selects more than one block entry', {
                params: { field: '--index', value: requestedIndex.toString() },
            });
        }
    }
    const chosen = matched[0]!;
    const where = `entries[${chosen.index}]`;
    if (legBasedAscension && chosen.entry.rule !== 'w-y/fundamental-sequence@2') {
        throw new GoogologyError('diagram/invalid-option', 'the selected sampling entry was not recorded with legBasedAscension=true', {
            params: { field: `${where}.rule`, value: chosen.entry.rule },
        });
    }
    const record = diagramBlockFromRecord(chosen.raw, where, []);
    blockRecordConsistency({ ...record, rule: record.rule ?? chosen.entry.rule }, term, chosen.entry.term, chosen.entry.rule, where);
    return { ...record, rule: record.rule ?? chosen.entry.rule };
}

async function drawBlock(
    term: Term,
    options: ParsedOptions,
    index: bigint,
    budget: number,
    legBasedAscension: boolean,
    indexWasGiven: boolean,
) {
    const path = optionText(options, 'record');
    if (path === undefined) {
        if (term.system === 'nat' || term.system === 'goodstein') {
            throw new GoogologyError(
                'diagram/unsupported',
                `the \`${term.system}\` system has no fundamental-sequence rule, so it has no block figure`,
                { params: { system: term.system } },
            );
        }
        const sequence = term.fundamentalSequence({ budget, legBasedAscension });
        const sampling = sequence.sample({ indices: [index], budget });
        const entry = sampling.entries[0];
        if (entry?.block === undefined) {
            const stop = sampling.stop;
            throw new GoogologyError(
                'diagram/unsupported',
                stop?.message ?? `the \`${term.system}\` expansion at index ${index} has no block record`,
                { params: { system: term.system, index: index.toString() } },
            );
        }
        return block(term.system, term.text, entry.block);
    }
    let raw: unknown;
    try {
        raw = JSON.parse(await readFile(path, 'utf8')) as unknown;
    } catch (error) {
        throw new GoogologyError(
            'diagram/invalid-option',
            `could not read block record \`${path}\`: ${error instanceof Error ? error.message : String(error)}`,
        );
    }
    if (typeof raw !== 'object' || raw === null || Array.isArray(raw)) {
        throw new GoogologyError('diagram/invalid-option', 'a saved block record must be a JSON object');
    }
    const requested = indexWasGiven ? index : undefined;
    const object = raw as Record<string, unknown>;
    if (object.schema !== 1) {
        throw new GoogologyError('diagram/invalid-option', 'the block record must have schema 1');
    }
    if (Array.isArray(object.steps)) {
        return block(term.system, term.text, blockFromRunRecord(object, term, requested, legBasedAscension));
    }
    if (Array.isArray(object.entries)) {
        return block(term.system, term.text, blockFromSamplingRecord(object, term, requested, legBasedAscension));
    }
    throw new GoogologyError(
        'diagram/invalid-option',
        '`--record` expects a schema-1 run record or sampling record carrying source, rule and output bindings',
    );
}

function drawExpansion(
    term: Term,
    mode: ExpansionMode,
    take: number,
    index: bigint,
    indices: readonly bigint[] | undefined,
    budget: number,
    indexWasGiven: boolean,
    legBasedAscension = false,
    onContinuousTrace?: (trace: ExpansionTrace) => void,
    onSampling?: (sampling: Sampling<OrdinalTerm>) => void,
) {
    if (term.system === 'nat' || term.system === 'goodstein') {
        throw new GoogologyError(
            'diagram/unsupported',
            `the \`${term.system}\` system has no fundamental-sequence rule, so it has no expansion figure`,
            { params: { system: term.system } },
        );
    }
    const sequence = (term as OrdinalTerm).fundamentalSequence({ budget, legBasedAscension });
    if (mode === 'continuous') {
        const trace = sequence.reduction({ take, index, budget });
        onContinuousTrace?.(trace);
        return reduction(trace);
    }
    if (indices !== undefined) {
        const sampling = sequence.sample({ indices, budget }) as Sampling<OrdinalTerm>;
        onSampling?.(sampling);
        return expansion(sampling);
    }
    if (indexWasGiven) {
        const sampling = sequence.sample({ indices: [index], budget }) as Sampling<OrdinalTerm>;
        onSampling?.(sampling);
        return expansion(sampling);
    }
    const sampling = sequence.sample({ take, budget }) as Sampling<OrdinalTerm>;
    onSampling?.(sampling);
    return expansion(sampling);
}

function drawStepChain(term: Term, steps: number) {
    return reduction(mapTrace(term, steps));
}

function legBasedAscensionFlag(options: ParsedOptions, term: Term): boolean {
    const enabled = flag(options, 'leg-based-ascension');
    if (enabled && term.system !== 'w-y') {
        throw new GoogologyError('cli/invalid-option', '`--leg-based-ascension` only applies to the w-y system');
    }
    return enabled;
}

function renderExample(result: ExampleResult, ctx: CommandContext): void {
    ctx.stdout(`${result.id}  ${result.ruleset}  ${result.rule}`);
    ctx.stdout(`input: ${result.input}`);
    if (result.id === 'cnf-index-conventions') {
        for (const row of result.zeroBased.rows) {
            ctx.stdout(`  0-based [${row.index}] = ${row.text}`);
        }
        for (const row of result.oneBased.rows) {
            ctx.stdout(`  1-based [${row.index}] = ${row.text}`);
        }
    } else {
        ctx.stdout(`parents: ${result.parents.map((value) => (value === null ? '-' : value)).join(' ')}`);
        for (const step of result.steps) {
            ctx.stdout(`  [${step.index}] => ${step.text}`);
            if (step.bms !== undefined) {
                ctx.stdout(
                    `    root=${step.bms.root} good=${step.bms.good.join('')} bad=${step.bms.bad.join('')} copies=${step.bms.copies}`,
                );
            }
        }
    }
    ctx.stdout(`finding: ${result.finding}`);
    ctx.stdout('tex:');
    ctx.stdout(result.tex);
}

function renderResearchIndex(ctx: CommandContext): void {
    ctx.stdout(RESEARCH_NOTICE);
    for (const record of researchCases()) {
        ctx.stdout(`${record.id}  ${record.state}  ${record.system}`);
        ctx.stdout(`  ${record.question}`);
    }
}

function renderResearchCase(record: ResearchCase, ctx: CommandContext): void {
    ctx.stdout(`${record.id}  ${record.state}  ${record.system}`);
    ctx.stdout(`title: ${record.title}`);
    ctx.stdout(`question: ${record.question}`);
    ctx.stdout(`input: ${record.input}`);
    ctx.stdout(`rule: ${record.ruleVersion} [${record.ruleStatus}]`);
    ctx.stdout(`claim [${record.claim.kind}; ${record.claim.source}]: ${record.claim.text}`);
    const blocker = record.reproduction.blocker === undefined ? '' : ` (${record.reproduction.blocker})`;
    ctx.stdout(`reproduction: ${record.reproduction.status}${blocker}`);
    ctx.stdout(`  ${record.reproduction.note}`);
    if (record.firstDivergence === undefined) {
        ctx.stdout('first divergence: not recorded');
    } else {
        ctx.stdout(
            `first divergence: step ${record.firstDivergence.step}, ${record.firstDivergence.from} -> ${record.firstDivergence.to}`,
        );
        ctx.stdout(`  ${record.firstDivergence.detail}`);
        ctx.stdout(`  evidence: ${record.firstDivergence.evidence}`);
    }
    ctx.stdout(`what a witness would refute: ${record.whatItWouldRefute}`);
    ctx.stdout('proof gaps:');
    for (const gap of record.proofGaps) {
        ctx.stdout(`  - ${gap}`);
    }
    ctx.stdout('checklist:');
    for (const item of record.checklist) {
        ctx.stdout(`  [${item.state}] ${item.label}`);
    }
    ctx.stdout('sources:');
    for (const source of record.sources) {
        ctx.stdout(`  - ${source.label} (${source.kind}) ${source.url}`);
    }
    ctx.stdout('notes:');
    for (const note of record.notes) {
        ctx.stdout(`  - ${note}`);
    }
}

cli.command('research', 'cli.cmd.research')
    .option('--out <path>', 'cli.opt.outDir')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, async () => {
            const id = options._[0];
            const out = optionText(options, 'out');
            if (id === undefined) {
                if (out !== undefined) {
                    throw new GoogologyError('cli/missing-argument', 'missing case id; usage: gog research <id> --out <dir>');
                }
                if (flag(options, 'json')) {
                    printJson({ notice: RESEARCH_NOTICE, cases: researchCases() });
                } else {
                    renderResearchIndex(ctx);
                }
                return 0;
            }
            const record = researchCase(id);
            if (record === undefined) {
                const ids = researchCases().map((item) => item.id).join(', ');
                throw new GoogologyError('cli/invalid-option', `unknown research case \`${id}\`; use one of ${ids}`, {
                    params: { case: id },
                });
            }
            if (out !== undefined) {
                await mkdir(out, { recursive: true });
                await writeFile(path.join(out, 'record.json'), `${JSON.stringify(record, null, 2)}\n`, 'utf8');
                const figure = researchFigure(record);
                if (figure !== undefined) {
                    await writeFile(path.join(out, 'figure.svg'), figure, 'utf8');
                }
                if (flag(options, 'json')) {
                    printJson(record);
                } else {
                    ctx.stdout(`wrote ${out}`);
                }
                return 0;
            }
            if (flag(options, 'json')) {
                printJson(record);
            } else {
                renderResearchCase(record, ctx);
            }
            return 0;
        }),
    );

cli.command('example', 'cli.cmd.example')
    .option('--out <path>', 'cli.opt.outDir')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, async () => {
            const id = positional(options, 0, ctx, `gog example <${EXAMPLE_IDS.join('|')}> [--out <dir>] [--json]`);
            if (!isExampleId(id)) {
                throw new GoogologyError('cli/invalid-option', `unknown example \`${id}\`; use ${EXAMPLE_IDS.join(' or ')}`, {
                    params: { example: id },
                });
            }
            const out = optionText(options, 'out');
            if (out === undefined) {
                const result = runExample(id);
                if (flag(options, 'json')) {
                    printJson(result);
                } else {
                    renderExample(result, ctx);
                }
                return 0;
            }
            const artifacts = exampleArtifacts(id);
            await mkdir(out, { recursive: true });
            await writeFile(path.join(out, 'result.json'), `${exactJson(artifacts.result, 2)}\n`, 'utf8');
            await writeFile(path.join(out, 'formula.tex'), `${artifacts.tex}\n`, 'utf8');
            for (const figure of artifacts.figures) {
                await writeFile(path.join(out, `${figure.name}.svg`), figure.svg, 'utf8');
            }
            if (flag(options, 'json')) {
                printJson(artifacts.result);
            } else {
                ctx.stdout(`wrote ${out}`);
            }
            return 0;
        }),
    );

function statusMark(status: string): string {
    return status === 'supported' ? 'yes' : status === 'partial' ? 'part' : status === 'planned' ? 'plan' : 'no';
}

function figureMark(status: string | undefined): string {
    return status === 'supported' ? 'yes' : status === 'partial' ? 'part' : 'no';
}

function renderSupport(ctx: CommandContext): void {
    const rows = capabilityRows();
    const head = ['id', 'batch', ...CAPABILITY_OPERATIONS.map((operation) => operation.id), 'abyss', 'expansion-figure', 'block'];
    ctx.stdout(head.join('\t'));
    for (const row of rows) {
        const cells = CAPABILITY_OPERATIONS.map((operation) => statusMark(row.operations[operation.id].status));
        const figures = [row.figures?.abyss, row.figures?.expansion, row.figures?.block].map(figureMark);
        ctx.stdout([row.id, row.batch, ...cells, ...figures].join('\t'));
    }
    ctx.stdout('');
    for (const row of rows) {
        ctx.stdout(`${row.id}  ${row.name}`);
        ctx.stdout(`  version: ${row.version}`);
        ctx.stdout(`  scope: ${row.scope}`);
        if (row.figures !== undefined) {
            ctx.stdout(`  figures: abyss=${row.figures.abyss}, expansion=${row.figures.expansion}, block=${row.figures.block}`);
        }
        if (row.source !== undefined) {
            ctx.stdout(`  source: ${row.source}`);
        }
    }
}

function layerMark(state: string): string {
    return state === 'supported' ? 'yes' : state === 'partial' ? 'part' : state === 'evidence-gap' ? 'gap' : state === 'planned' ? 'plan' : 'no';
}

function renderFamily(item: NotationFamily, ctx: CommandContext): void {
    ctx.stdout(`${item.id}  ${item.name}`);
    ctx.stdout(`  ${item.summary}`);
    ctx.stdout('  schemes:');
    for (const scheme of item.schemes) {
        const marks = CATALOG_LAYERS.map((layer) => layerMark(scheme.layers[layer.id])).join('\t');
        ctx.stdout(`  ${scheme.id}\t${scheme.kind}\t${marks}`);
    }
    ctx.stdout('  sources:');
    for (const source of item.sources) {
        ctx.stdout(`    ${source}`);
    }
}

function renderScheme(scheme: NotationScheme, ctx: CommandContext): void {
    ctx.stdout(`${scheme.id}  ${scheme.name}  [${scheme.kind}]`);
    ctx.stdout(`  family: ${scheme.family}`);
    ctx.stdout(`  version: ${scheme.version}`);
    ctx.stdout(`  scope: ${scheme.scope}`);
    ctx.stdout('  layers:');
    for (const layer of CATALOG_LAYERS) {
        ctx.stdout(`  [${scheme.layers[layer.id]}] ${layer.label}`);
    }
    if (scheme.relatedResearch !== undefined) {
        ctx.stdout('  research:');
        for (const id of scheme.relatedResearch) {
            ctx.stdout(`    ${id}`);
        }
    }
    ctx.stdout('  sources:');
    for (const source of scheme.sources) {
        ctx.stdout(`    ${source}`);
    }
}

cli.command('catalog', 'cli.cmd.catalog').actionCtx((options, _args, ctx) =>
    guard(ctx, () => {
        const id = options._[0];
        if (id === undefined) {
            if (flag(options, 'json')) {
                printJson({ layers: CATALOG_LAYERS, families: CATALOG.families() });
            } else {
                for (const item of CATALOG.families()) {
                    ctx.stdout(`${item.id}\t${item.schemes.length}\t${item.name}`);
                }
            }
            return 0;
        }
        const family = CATALOG.family(id);
        if (family !== undefined) {
            if (flag(options, 'json')) {
                printJson(family);
            } else {
                renderFamily(family, ctx);
            }
            return 0;
        }
        const scheme = CATALOG.scheme(id);
        if (scheme !== undefined) {
            if (flag(options, 'json')) {
                printJson(scheme);
            } else {
                renderScheme(scheme, ctx);
            }
            return 0;
        }
        throw new GoogologyError('cli/invalid-option', `unknown notation family or scheme \`${id}\``, {
            params: { id },
        });
    }),
);

cli.command('support', 'cli.cmd.support').actionCtx((options, _args, ctx) =>
    guard(ctx, () => {
        if (flag(options, 'json')) {
            printJson({ operations: CAPABILITY_OPERATIONS, systems: capabilityRows() });
        } else {
            renderSupport(ctx);
        }
        return 0;
    }),
);

cli.command('systems', 'cli.cmd.systems').actionCtx((options, _args, ctx) =>
    guard(ctx, () => {
        if (flag(options, 'json')) {
            printJson({ systems: systems(), bridges: bridges() });
        } else {
            renderSystems(ctx);
        }
        return 0;
    }),
);

cli.command('rules', 'cli.cmd.rules').actionCtx((options, _args, ctx) =>
    guard(ctx, () => {
        if (flag(options, 'json')) {
            printJson(rules());
        } else {
            renderRules(ctx);
        }
        return 0;
    }),
);

cli.command('version', 'cli.cmd.version').actionCtx((_options, _args, ctx) =>
    guard(ctx, () => {
        ctx.stdout(`gog ${version()}`);
        return 0;
    }),
);

const entry = process.argv[1];
if (entry !== undefined && import.meta.url === pathToFileURL(entry).href) {
    try {
        process.exitCode = await cli.parse(process.argv);
    } catch (error) {
        process.stderr.write(`${error instanceof Error ? error.message : String(error)}\n`);
        process.exitCode = 2;
    }
}

export { cli };
