import type {
    WireDriveReport,
    WireDriveRequest,
    WireFsReport,
    WireFsRequest,
    WireGrowthReport,
    WireGrowthRequest,
    WireGrowthResumeRequest,
    WireStepReport,
    WireStepRequest,
} from './wire.generated.js';

export interface WasmBinding {
    version(): string;
    systems(): unknown;
    rules(): unknown;
    bridges(): unknown;
    parse(request: unknown): unknown;
    parse_tree(request: unknown): unknown;
    compare(request: unknown): unknown;
    rank(request: unknown): unknown;
    fs(request: WireFsRequest): WireFsReport;
    growth(request: WireGrowthRequest): WireGrowthReport;
    growth_resume(request: WireGrowthResumeRequest): WireGrowthReport;
    step(request: WireStepRequest): WireStepReport;
    drive(request: WireDriveRequest): WireDriveReport;
    convert(request: unknown): unknown;
    tex(request: unknown): string;
    diagram_mountain(request: unknown): unknown;
    diagram_expansion(request: unknown): unknown;
    diagram_reduction(request: unknown): unknown;
}

export function loadGoogologyWasm(input?: { readonly module_or_path?: unknown } | unknown): Promise<WasmBinding>;
export function version(): Promise<string>;
export function systems(): Promise<unknown>;
export function rules(): Promise<unknown>;
export function bridges(): Promise<unknown>;
export function parse(request: unknown): Promise<unknown>;
export function parseTree(request: unknown): Promise<unknown>;
export function compare(request: unknown): Promise<unknown>;
export function rank(request: unknown): Promise<unknown>;
export function fs(request: WireFsRequest): Promise<WireFsReport>;
export function growth(request: WireGrowthRequest): Promise<WireGrowthReport>;
export function growthResume(request: WireGrowthResumeRequest): Promise<WireGrowthReport>;
export function step(request: WireStepRequest): Promise<WireStepReport>;
export function drive(request: WireDriveRequest): Promise<WireDriveReport>;
export function convert(request: unknown): Promise<unknown>;
export function tex(request: unknown): Promise<string>;
export function diagramMountain(request: unknown): Promise<unknown>;
export function diagramExpansion(request: unknown): Promise<unknown>;
export function diagramReduction(request: unknown): Promise<unknown>;
