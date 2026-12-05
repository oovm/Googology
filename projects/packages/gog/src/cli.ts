#!/usr/bin/env node
/**
 * Command-line assembly only.
 *
 * `@wae/commander` owns argument parsing, help text and locale loading. Every
 * command maps onto one operation of `Googology`; parsing, normalization,
 * ordering, expansion and bridge rules stay in the Rust core. The CLI owns
 * display text and the exit-code contract.
 */

import { writeFile } from 'node:fs/promises';
import path from 'node:path';
import process from 'node:process';
import { fileURLToPath, pathToFileURL } from 'node:url';

import { createCli, type CommandContext, type ParsedOptions } from '@wae/commander';

import { Googology } from './engine.js';
import { GoogologyError } from './errors.js';
import { isSystemId, parseOperand } from './operand.js';
import type {
    CompareResult,
    ComparisonKind,
    ConvertResult,
    DiagramKind,
    ExpansionMode,
    FundamentalResult,
    RankResult,
    RankScale,
    SystemId,
    Term,
} from './types.js';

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
    'bms/out-of-domain': 'bmsOutOfDomain',
    'bms/value-out-of-range': 'valueOutOfRange',
    'bms/too-large': 'tooLarge',
    'compare/kind-not-supported': 'kindNotSupported',
    'diagram/unsupported': 'diagramUnsupported',
    'diagram/invalid-option': 'diagramInvalidOption',
    'bridge/unregistered': 'unregisteredBridge',
    'bridge/out-of-domain': 'bridgeOutOfDomain',
    'rule/not-applicable': 'notApplicable',
    'rule/unavailable': 'unavailable',
    'budget/exhausted': 'budgetExhausted',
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
    throw new GoogologyError(
        'cli/invalid-option',
        `unknown comparison kind \`${raw}\`; use finite-size, ordinal-order or growth-strength`,
    );
}

function scaleOf(kind: ComparisonKind | undefined): RankScale {
    if (kind === undefined || kind === 'ordinal-order') return 'ordinal';
    if (kind === 'finite-size') return 'finite-size';
    return 'fast-growing';
}

function diagramKindOption(options: ParsedOptions, ctx: CommandContext): DiagramKind {
    const raw = requiredOption(options, ctx, 'kind');
    const normalized = raw.trim().toLowerCase().replace(/_/g, '-');
    if (normalized === 'mountain') return 'mountain';
    if (normalized === 'expansion') return 'expansion';
    throw new GoogologyError('cli/invalid-option', `unknown figure kind \`${raw}\`; use mountain or expansion`);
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

function systemOption(options: ParsedOptions): SystemId | undefined {
    const raw = optionText(options, 'system');
    if (raw === undefined) {
        return undefined;
    }
    if (!isSystemId(raw)) {
        throw new GoogologyError('system/unknown', `unknown system \`${raw}\`; use nat, cnf or bms`);
    }
    return raw;
}

function printJson(value: unknown): void {
    const text = JSON.stringify(value, (_key, item: unknown) => (typeof item === 'bigint' ? item.toString() : item), 2);
    process.stdout.write(`${text}\n`);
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

function printReasoning(report: { reasoning?: readonly { statement: string; detail?: string }[] }, ctx: CommandContext): void {
    for (const step of report.reasoning ?? []) {
        ctx.stdout(`  - ${step.statement}${step.detail === undefined ? '' : ` (${step.detail})`}`);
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
    if (report.bridge !== undefined) {
        ctx.stdout(`bridge: ${report.bridge.id}@${report.bridge.version} (${report.bridge.preserves})`);
    }
    printRules(report, ctx);
    printReasoning(report, ctx);
    return 0;
}

function renderRank(report: RankResult, ctx: CommandContext, json: boolean): number {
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

function renderFs(report: FundamentalResult, term: Term, ctx: CommandContext): void {
    if (report.status === 'decided' && report.term !== undefined) {
        ctx.stdout(`${term.text}[${report.index}] = ${report.term.text}`);
        ctx.stdout(`budget: ${report.budget.used}/${report.budget.limit} units`);
        return;
    }
    if (report.status === 'budget_exhausted') {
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

function fsExit(report: FundamentalResult): number {
    if (report.status === 'decided') return 0;
    if (report.status === 'budget_exhausted') return 3;
    return 1;
}

function renderConvert(report: ConvertResult, term: Term, ctx: CommandContext, json: boolean): number {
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
    if (report.bridge !== undefined) {
        ctx.stdout(`bridge: ${report.bridge.id}@${report.bridge.version} (${report.bridge.preserves})`);
    }
    printRules(report, ctx);
    printReasoning(report, ctx);
    return 0;
}

function renderSystems(ctx: CommandContext): void {
    const gog = new Googology();
    for (const system of gog.systems()) {
        ctx.stdout(`${system.id}@${system.version} - ${system.domain}`);
        ctx.stdout(`  kinds: ${system.comparisonKinds.join(', ')}`);
        ctx.stdout(`  operations: ${system.operations.join(', ')}`);
        ctx.stdout(`  fundamental sequence: ${system.fundamentalSequence ? 'yes' : 'no'}`);
        ctx.stdout(`  ordinal value: ${system.ordinalValue}`);
    }
    ctx.stdout('bridges:');
    for (const bridge of gog.bridges()) {
        ctx.stdout(`  ${bridge.from} -> ${bridge.to}  ${bridge.id}@${bridge.version}`);
        ctx.stdout(`    domain: ${bridge.domain}`);
        ctx.stdout(`    preserves: ${bridge.preserves}`);
    }
}

function renderRules(ctx: CommandContext): void {
    for (const rule of new Googology().rules()) {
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
            ctx.stderr(`${error.code}: ${localized} (${error.message})`);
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

async function parseInput(gog: Googology, raw: string, system?: SystemId): Promise<Term> {
    const operand = parseOperand(raw, system);
    return gog.parse(operand.term, { system: operand.system });
}

cli.command('cmp', 'cli.cmd.cmp')
    .option('--system <system>', 'cli.opt.system')
    .option('--kind <kind>', 'cli.opt.kind')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, async () => {
            const gog = new Googology();
            const left = positional(options, 0, ctx, 'gog cmp <left> <right> [--system <id>] [--kind <kind>]');
            const right = positional(options, 1, ctx, 'gog cmp <left> <right> [--system <id>] [--kind <kind>]');
            const system = systemOption(options);
            const leftTerm = await parseInput(gog, left, system);
            const rightTerm = await parseInput(gog, right, system ?? leftTerm.system);
            const report = await gog.compare(leftTerm, rightTerm, {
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
        guard(ctx, async () => {
            const gog = new Googology();
            const term = positional(options, 0, ctx, 'gog rank <term> [--system <id>] [--kind <kind>]');
            const parsed = await parseInput(gog, term, systemOption(options));
            const kind = kindOption(options);
            const scale = kind === undefined ? (parsed.system === 'nat' ? 'finite-size' : 'ordinal') : scaleOf(kind);
            const report = await gog.rank(parsed, { scale, details: true });
            return renderRank(report, ctx, flag(options, 'json'));
        }),
    );

cli.command('fs', 'cli.cmd.fs')
    .option('--system <system>', 'cli.opt.system')
    .option('--index <n>', 'cli.opt.index')
    .option('--steps <n>', 'cli.opt.steps')
    .option('--budget <n>', 'cli.opt.budget')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, async () => {
            const gog = new Googology();
            const term = positional(options, 0, ctx, 'gog fs <term> [--system <id>] [--index <n>] [--steps <k>]');
            const parsed = await parseInput(gog, term, systemOption(options));
            const start = integerOption(options, 'index', 0);
            const steps = integerOption(options, 'steps', 1);
            let budget = integerOption(options, 'budget', 8192);
            if (steps < 1) {
                throw new GoogologyError('cli/invalid-number', '--steps must be at least 1');
            }
            const reports: FundamentalResult[] = [];
            for (let step = 0; step < steps; step += 1) {
                const report = await gog.fundamentalTerm(parsed, BigInt(start + step), { budget });
                reports.push(report);
                budget = Math.max(0, report.budget.remaining);
                if (!flag(options, 'json')) {
                    renderFs(report, parsed, ctx);
                }
                if (report.status !== 'decided') {
                    break;
                }
            }
            if (flag(options, 'json')) {
                printJson(reports.length === 1 ? reports[0] : reports);
            }
            return reports.length === 0 ? 0 : fsExit(reports[reports.length - 1] as FundamentalResult);
        }),
    );

cli.command('conv', 'cli.cmd.conv')
    .option('--system <system>', 'cli.opt.system')
    .option('--to <system>', 'cli.opt.to')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, async () => {
            const gog = new Googology();
            const term = positional(options, 0, ctx, 'gog conv <term> --to <system> [--system <id>]');
            const to = requiredOption(options, ctx, 'to');
            if (!isSystemId(to)) {
                throw new GoogologyError('system/unknown', `unknown target system \`${to}\`; use nat, cnf or bms`);
            }
            const parsed = await parseInput(gog, term, systemOption(options));
            const report = await gog.convert(parsed, { to, details: true });
            return renderConvert(report, parsed, ctx, flag(options, 'json'));
        }),
    );

cli.command('draw', 'cli.cmd.draw')
    .option('--system <system>', 'cli.opt.system')
    .option('--kind <kind>', 'cli.opt.diagramKind')
    .option('--mode <mode>', 'cli.opt.mode')
    .option('--take <n>', 'cli.opt.take')
    .option('--index <n>', 'cli.opt.index')
    .option('--budget <n>', 'cli.opt.budget')
    .option('--out <path>', 'cli.opt.out')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, async () => {
            const gog = new Googology();
            const raw = positional(
                options,
                0,
                ctx,
                'gog draw <term> --kind mountain|expansion [--system <id>] [--take <n>] [--out <path>]',
            );
            const parsed = await parseInput(gog, raw, systemOption(options));
            const kind = diagramKindOption(options, ctx);
            const mode = expansionModeOption(options);
            const take = integerOption(options, 'take', 4);
            const index = integerOption(options, 'index', 0);
            const budget = integerOption(options, 'budget', 8192);
            const report = await gog.diagram(parsed, { kind, mode, take, index, budget });
            const out = optionText(options, 'out');
            if (out !== undefined) {
                await writeFile(out, report.svg, 'utf8');
            }
            if (flag(options, 'json')) {
                printJson(report.summary);
            } else if (out === undefined) {
                process.stdout.write(report.svg.endsWith('\n') ? report.svg : `${report.svg}\n`);
            } else {
                ctx.stdout(`wrote ${out}`);
            }
            return 0;
        }),
    );

cli.command('systems', 'cli.cmd.systems').actionCtx((options, _args, ctx) =>
    guard(ctx, () => {
        if (flag(options, 'json')) {
            const gog = new Googology();
            printJson({ systems: gog.systems(), bridges: gog.bridges() });
        } else {
            renderSystems(ctx);
        }
        return 0;
    }),
);

cli.command('rules', 'cli.cmd.rules').actionCtx((options, _args, ctx) =>
    guard(ctx, () => {
        if (flag(options, 'json')) {
            printJson(new Googology().rules());
        } else {
            renderRules(ctx);
        }
        return 0;
    }),
);

cli.command('version', 'cli.cmd.version').actionCtx((_options, _args, ctx) =>
    guard(ctx, () => {
        ctx.stdout(`gog ${new Googology().version()}`);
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
