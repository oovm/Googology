import type {
    BlockRequest,
    CompareRequest,
    ConvertRequest,
    ExpansionRequest,
    AbyssRequest,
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

export interface WasmBinding {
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

export function loadGoogologyWasm(input?: { readonly module_or_path?: unknown } | unknown): Promise<WasmBinding>;
export function version(): Promise<string>;
export function systems(): Promise<WireSystemInfo[]>;
export function rules(): Promise<WireRuleInfo[]>;
export function bridges(): Promise<WireBridgeInfo[]>;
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
export function diagramAbyss(request: AbyssRequest): Promise<WireDiagramReport>;
export function diagramMountain(request: AbyssRequest): Promise<WireDiagramReport>;
export function diagramExpansion(request: ExpansionRequest): Promise<WireDiagramReport>;
export function diagramReduction(request: ReductionRequest): Promise<WireDiagramReport>;
export function diagramBlock(request: BlockRequest): Promise<WireDiagramReport>;
