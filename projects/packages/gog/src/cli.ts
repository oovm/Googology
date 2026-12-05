#!/usr/bin/env node
/**
 * Command-line assembly only.
 *
 * `@wae/commander` owns argument parsing, help text and locale loading. Every
 * command maps onto one operation of `Gog`; parsing, normalization, ordering,
 * expansion and bridge rules stay in the Rust core. The CLI owns display text
 * and the exit-code contract.
 */

import path from 'node:path';
import process from 'node:process';
import { fileURLToPath, pathToFileURL } from 'node:url';

import { createCli, type CommandContext, type ParsedOptions } from '@wae/commander';

import { Gog, isSystemId, parseOperand } from './engine.js';
import { GogError } from './errors.js';
import type {
    CompareReport,
    ComparisonKind,
    ConvertReport,
    FsReport,
    RankReport,
    SystemId,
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
    'bridge/unregistered': 'unregisteredBridge',
    'bridge/out-of-domain': 'bridgeOutOfDomain',
    'rule/not-applicable': 'notApplicable',
    'rule/unavailable': 'unavailable',
    'budget/exhausted': 'budgetExhausted',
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
        throw new GogError('cli/missing-argument', `missing argument; usage: ${usage}`);
    }
    return value;
}

function requiredOption(options: ParsedOptions, ctx: CommandContext, name: string): string {
    const value = optionText(options, name);
    if (value === undefined) {
        throw new GogError('cli/missing-option', `missing required option --${name}`);
    }
    return value;
}

function integerOption(options: ParsedOptions, name: string, fallback: number): number {
    const raw = optionText(options, name);
    if (raw === undefined) {
        return fallback;
    }
    if (!/^\d+$/.test(raw.trim())) {
        throw new GogError('cli/invalid-number', `--${name} must be a non-negative integer`);
    }
    const value = Number(raw);
    if (!Number.isSafeInteger(value)) {
        throw new GogError('cli/invalid-number', `--${name} is too large`);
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
    throw new GogError(
        'cli/invalid-option',
        `unknown comparison kind \`${raw}\`; use finite-size, ordinal-order or growth-strength`,
    );
}

function systemOption(options: ParsedOptions): SystemId | undefined {
    const raw = optionText(options, 'system');
    if (raw === undefined) {
        return undefined;
    }
    if (!isSystemId(raw)) {
        throw new GogError('system/unknown', `unknown system \`${raw}\`; use nat, cnf or bms`);
    }
    return raw;
}

function printJson(value: unknown): void {
    process.stdout.write(`${JSON.stringify(value, null, 2)}\n`);
}

function relationSymbol(relation: string | undefined): string {
    if (relation === 'lt') return '<';
    if (relation === 'gt') return '>';
    if (relation === 'eq') return '=';
    return '?';
}

function printRules(report: { rules: readonly { id: string }[] }, ctx: CommandContext): void {
    ctx.stdout(`rules: ${report.rules.map((rule) => rule.id).join(', ')}`);
}

function printReasoning(report: { reasoning: readonly { statement: string; detail?: string }[] }, ctx: CommandContext): void {
    for (const step of report.reasoning) {
        ctx.stdout(`  - ${step.statement}${step.detail === undefined ? '' : ` (${step.detail})`}`);
    }
}

function renderCompare(report: CompareReport, ctx: CommandContext, json: boolean): number {
    if (json) {
        printJson(report);
        return report.status === 'decided' ? 0 : 1;
    }
    if (report.status === 'undecided') {
        ctx.stdout(`${report.left.normalized} ? ${report.right.normalized}`);
        ctx.stdout(`kind: ${report.kind}`);
        ctx.stdout(`current rules cannot decide: ${report.reason?.message ?? 'no applicable rule'}`);
        printRules(report, ctx);
        return 1;
    }
    ctx.stdout(`${report.left.normalized} ${relationSymbol(report.relation)} ${report.right.normalized}`);
    ctx.stdout(`kind: ${report.kind}`);
    if (report.compared_in !== undefined) {
        ctx.stdout(`compared in: ${report.compared_in}`);
    }
    if (report.bridge !== undefined) {
        ctx.stdout(`bridge: ${report.bridge.id}@${report.bridge.version} (${report.bridge.preserves})`);
    }
    if (report.converted_left !== undefined) {
        ctx.stdout(`left after bridge: ${report.converted_left}`);
    }
    if (report.converted_right !== undefined) {
        ctx.stdout(`right after bridge: ${report.converted_right}`);
    }
    printRules(report, ctx);
    printReasoning(report, ctx);
    return 0;
}

function renderRank(report: RankReport, ctx: CommandContext, json: boolean): number {
    if (json) {
        printJson(report);
        return report.status === 'undecided' ? 1 : 0;
    }
    if (report.status === 'undecided') {
        ctx.stdout(`kind: ${report.kind}`);
        ctx.stdout(`current rules cannot decide: ${report.reason?.message ?? 'no applicable rule'}`);
        printRules(report, ctx);
        return 1;
    }
    if (report.status === 'exact') {
        ctx.stdout(`exact ${report.kind} rank: ${report.value}`);
    } else {
        ctx.stdout(`interval ${report.kind} rank:`);
        ctx.stdout(`  lower: ${report.lower?.value} (${report.lower?.rule.id})`);
        ctx.stdout(`  upper: ${report.upper?.value} (${report.upper?.rule.id})`);
    }
    printRules(report, ctx);
    printReasoning(report, ctx);
    return 0;
}

function renderFs(report: FsReport, ctx: CommandContext): void {
    if (report.status === 'expanded') {
        ctx.stdout(`${report.normalized}[${report.index}] = ${report.result}`);
        ctx.stdout(`budget: ${report.budget.used}/${report.budget.limit} units`);
        return;
    }
    if (report.status === 'budget-exhausted') {
        ctx.stdout(`${report.normalized}[${report.index}]: budget exhausted`);
        ctx.stdout(`budget: ${report.budget.used}/${report.budget.limit} units`);
        if (report.reason !== undefined) {
            ctx.stdout(`reason: ${report.reason.message}`);
        }
        return;
    }
    ctx.stdout(`${report.normalized}[${report.index}]: not applicable`);
    if (report.reason !== undefined) {
        ctx.stdout(`reason: ${report.reason.message}`);
    }
}

function fsExit(report: FsReport): number {
    if (report.status === 'expanded') return 0;
    if (report.status === 'budget-exhausted') return 3;
    return 1;
}

function renderConvert(report: ConvertReport, ctx: CommandContext, json: boolean): number {
    if (json) {
        printJson(report);
        return report.status === 'converted' ? 0 : 1;
    }
    if (report.status === 'undecided') {
        ctx.stdout(`current rules cannot decide: ${report.reason?.message ?? 'no registered conversion'}`);
        printRules(report, ctx);
        return 1;
    }
    ctx.stdout(`${report.from.system}:${report.from.normalized} -> ${report.result?.system}:${report.result?.normalized}`);
    if (report.bridge !== undefined) {
        ctx.stdout(`bridge: ${report.bridge.id}@${report.bridge.version} (${report.bridge.preserves})`);
    }
    printRules(report, ctx);
    printReasoning(report, ctx);
    return 0;
}

function renderSystems(ctx: CommandContext): void {
    const gog = new Gog();
    for (const system of gog.systems()) {
        ctx.stdout(`${system.id}@${system.version} - ${system.domain}`);
        ctx.stdout(`  kinds: ${system.comparison_kinds.join(', ')}`);
        ctx.stdout(`  operations: ${system.operations.join(', ')}`);
        ctx.stdout(`  fundamental sequence: ${system.fundamental_sequence ? 'yes' : 'no'}`);
        ctx.stdout(`  ordinal value: ${system.ordinal_value}`);
    }
    ctx.stdout('bridges:');
    for (const bridge of gog.bridges()) {
        ctx.stdout(`  ${bridge.from} -> ${bridge.to}  ${bridge.id}@${bridge.version}`);
        ctx.stdout(`    domain: ${bridge.domain}`);
        ctx.stdout(`    preserves: ${bridge.preserves}`);
    }
}

function renderRules(ctx: CommandContext): void {
    for (const rule of new Gog().rules()) {
        ctx.stdout(`${rule.id}  ${rule.system}  v${rule.version}`);
        ctx.stdout(`  domain: ${rule.domain}`);
        ctx.stdout(`  preserves: ${rule.preserves}`);
    }
}

async function guard(ctx: CommandContext, work: () => number | Promise<number>): Promise<number> {
    try {
        return await work();
    } catch (error) {
        if (error instanceof GogError) {
            const key = errorKeys[error.code];
            const localized = key === undefined ? error.message : ctx.t(`cli.error.${key}`);
            ctx.stderr(`${error.code}: ${localized} (${error.message})`);
            return exitCode(error);
        }
        ctx.stderr(error instanceof Error ? error.message : String(error));
        return 1;
    }
}

function exitCode(error: GogError): number {
    if (error.code === 'budget/exhausted') {
        return 3;
    }
    if (error.code.startsWith('rule/') || error.code === 'native/error' || error.code === 'internal') {
        return 1;
    }
    return 2;
}

cli.command('cmp', 'cli.cmd.cmp')
    .option('--system <system>', 'cli.opt.system')
    .option('--kind <kind>', 'cli.opt.kind')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const left = positional(options, 0, ctx, 'gog cmp <left> <right> [--system <id>] [--kind <kind>]');
            const right = positional(options, 1, ctx, 'gog cmp <left> <right> [--system <id>] [--kind <kind>]');
            const system = systemOption(options);
            const kind = kindOption(options);
            const report = new Gog().compare(parseOperand(left, system), parseOperand(right, system), { kind });
            return renderCompare(report, ctx, flag(options, 'json'));
        }),
    );

cli.command('rank', 'cli.cmd.rank')
    .option('--system <system>', 'cli.opt.system')
    .option('--kind <kind>', 'cli.opt.kind')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const term = positional(options, 0, ctx, 'gog rank <term> [--system <id>] [--kind <kind>]');
            const system = systemOption(options);
            const kind = kindOption(options);
            const report = new Gog().rank(parseOperand(term, system), { kind });
            return renderRank(report, ctx, flag(options, 'json'));
        }),
    );

cli.command('fs', 'cli.cmd.fs')
    .option('--system <system>', 'cli.opt.system')
    .option('--index <n>', 'cli.opt.index')
    .option('--steps <n>', 'cli.opt.steps')
    .option('--budget <n>', 'cli.opt.budget')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const term = positional(options, 0, ctx, 'gog fs <term> [--system <id>] [--index <n>] [--steps <k>]');
            const system = systemOption(options);
            const start = integerOption(options, 'index', 0);
            const steps = integerOption(options, 'steps', 1);
            const budget = integerOption(options, 'budget', 8192);
            if (steps < 1) {
                throw new GogError('cli/invalid-number', '--steps must be at least 1');
            }
            const observation = new Gog().observe(parseOperand(term, system), { start, budget });
            const reports: FsReport[] = [];
            for (let step = 0; step < steps; step += 1) {
                const report = observation.next();
                if (report === undefined) {
                    break;
                }
                reports.push(report);
                if (!flag(options, 'json')) {
                    renderFs(report, ctx);
                }
                if (report.status !== 'expanded') {
                    break;
                }
            }
            if (flag(options, 'json')) {
                printJson(reports.length === 1 ? reports[0] : reports);
            }
            return reports.length === 0 ? 0 : fsExit(reports[reports.length - 1] as FsReport);
        }),
    );

cli.command('conv', 'cli.cmd.conv')
    .option('--system <system>', 'cli.opt.system')
    .option('--to <system>', 'cli.opt.to')
    .actionCtx((options, _args, ctx) =>
        guard(ctx, () => {
            const term = positional(options, 0, ctx, 'gog conv <term> --to <system> [--system <id>]');
            const to = requiredOption(options, ctx, 'to');
            const system = systemOption(options);
            const report = new Gog().convert(parseOperand(term, system), to);
            return renderConvert(report, ctx, flag(options, 'json'));
        }),
    );

cli.command('systems', 'cli.cmd.systems').actionCtx((options, _args, ctx) =>
    guard(ctx, () => {
        if (flag(options, 'json')) {
            printJson({ systems: new Gog().systems(), bridges: new Gog().bridges() });
        } else {
            renderSystems(ctx);
        }
        return 0;
    }),
);

cli.command('rules', 'cli.cmd.rules').actionCtx((options, _args, ctx) =>
    guard(ctx, () => {
        if (flag(options, 'json')) {
            printJson(new Gog().rules());
        } else {
            renderRules(ctx);
        }
        return 0;
    }),
);

cli.command('version', 'cli.cmd.version').actionCtx((_options, _args, ctx) =>
    guard(ctx, () => {
        ctx.stdout(`gog ${new Gog().version()}`);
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
