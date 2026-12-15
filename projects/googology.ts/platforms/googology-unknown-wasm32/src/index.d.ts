import type {
    CompareRequest,
    ConvertRequest,
    ParseRequest,
    RankRequest,
    TexRequest,
    WireCompareReport,
    WireConvertReport,
    WireDriveReport,
    WireDriveRequest,
    WireFsReport,
    WireFsRequest,
    WireGrowthReport,
    WireGrowthRequest,
    WireGrowthResumeRequest,
    WireParseReport,
    WireRankReport,
    WireStepReport,
    WireStepRequest,
} from './wire.generated.js';

export interface WasmBinding {
    version(): string;
    systems(): unknown;
    rules(): unknown;
    bridges(): unknown;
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
    diagram_mountain(request: unknown): unknown;
    diagram_expansion(request: unknown): unknown;
    diagram_reduction(request: unknown): unknown;
}

export function loadGoogologyWasm(input?: { readonly module_or_path?: unknown } | unknown): Promise<WasmBinding>;
export function version(): Promise<string>;
export function systems(): Promise<unknown>;
export function rules(): Promise<unknown>;
export function bridges(): Promise<unknown>;
export function parse(request: ParseRequest): Promise<WireParseReport>;
export function parseTree(request: ParseRequest): Promise<WireParseReport>;
export function compare(request: CompareRequest): Promise<WireCompareReport>;
export function rank(request: RankRequest): Promise<WireRankReport>;
export function fs(request: WireFsRequest): Promise<WireFsReport>;
export function growth(request: WireGrowthRequest): Promise<WireGrowthReport>;
export function growthResume(request: WireGrowthResumeRequest): Promise<WireGrowthReport>;
export function step(request: WireStepRequest): Promise<WireStepReport>;
export function drive(request: WireDriveRequest): Promise<WireDriveReport>;
export function convert(request: ConvertRequest): Promise<WireConvertReport>;
export function tex(request: TexRequest): Promise<string>;
export function diagramMountain(request: unknown): Promise<unknown>;
export function diagramExpansion(request: unknown): Promise<unknown>;
export function diagramReduction(request: unknown): Promise<unknown>;
