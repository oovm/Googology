/**
 * Native addon discovery.
 *
 * The addon maps values only. The platform package is an optional dependency;
 * when it is absent, calls report `native/unavailable` instead of inventing a
 * result.
 */

import { createRequire } from 'node:module';
import type {
    AbyssRequest,
    BlockRequest,
    CompareRequest,
    ConvertRequest,
    ExpansionRequest,
    ParseRequest,
    RankRequest,
    ReductionRequest,
    TexRequest,
    WireBridgeInfo,
    WireCompareReport,
    WireConvertReport,
    WireDiagramReport,
    WireDriveReport,
    WireDriveRequest,
    WireFsReport,
    WireFsRequest,
    WireGrowthReport,
    WireGrowthRequest,
    WireGrowthResumeRequest,
    WireParseReport,
    WireRankReport,
    WireRuleInfo,
    WireStepReport,
    WireStepRequest,
    WireSystemInfo,
} from './wire.generated.js';

const requireNative = createRequire(import.meta.url);

/** Exports of the built addon. Requests and results are typed JS objects. */
export interface NativeBinding {
    version(): string;
    systems(): WireSystemInfo[];
    rules(): WireRuleInfo[];
    bridges(): WireBridgeInfo[];
    parse(request: ParseRequest): WireParseReport;
    parse_tree(request: ParseRequest): WireParseReport;
    compare(request: CompareRequest): WireCompareReport;
    rank(request: RankRequest): WireRankReport;
    fs(request: WireFsRequest): WireFsReport;
    growth(request: WireGrowthRequest): WireGrowthReport;
    growth_resume(request: WireGrowthResumeRequest): WireGrowthReport;
    step(request: WireStepRequest): WireStepReport;
    drive(request: WireDriveRequest): WireDriveReport;
    convert(request: ConvertRequest): WireConvertReport;
    tex(request: TexRequest): string;
    diagram_abyss(request: AbyssRequest): WireDiagramReport;
    diagram_mountain(request: AbyssRequest): WireDiagramReport;
    diagram_expansion(request: ExpansionRequest): WireDiagramReport;
    diagram_reduction(request: ReductionRequest): WireDiagramReport;
    diagram_block(request: BlockRequest): WireDiagramReport;
}

let cached: NativeBinding | null | undefined;

/** Loads the addon once, or returns `undefined` when it is not installed. */
export function nativeBinding(): NativeBinding | undefined {
    if (cached === undefined) {
        cached = load();
    }
    return cached ?? undefined;
}

function load(): NativeBinding | null {
    for (const candidate of candidates()) {
        try {
            return requireNative(candidate) as NativeBinding;
        } catch (error) {
            if (candidate === explicitPath()) {
                throw error;
            }
            if (!isModuleNotFound(error, candidate)) {
                throw error;
            }
        }
    }
    return null;
}

function candidates(): string[] {
    const explicit = explicitPath();
    if (explicit) {
        return [explicit];
    }
    return [`@sxo/googology-${process.platform}-${process.arch}`];
}

function explicitPath(): string | undefined {
    const value = process.env.GOG_NATIVE;
    return value !== undefined && value.length > 0 ? value : undefined;
}

function isModuleNotFound(error: unknown, candidate: string): boolean {
    if (typeof error !== 'object' || error === null) {
        return false;
    }
    const code = (error as { code?: unknown }).code;
    const message = (error as Error).message.replace(/\\/g, '/');
    return code === 'MODULE_NOT_FOUND' && message.includes(candidate);
}
