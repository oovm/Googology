import type { WireFsReport, WireFsRequest } from './wire.generated.js';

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
    growth(request: unknown): unknown;
    growth_resume(request: unknown): unknown;
    step(request: unknown): unknown;
    drive(request: unknown): unknown;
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
export function growth(request: unknown): Promise<unknown>;
export function growthResume(request: unknown): Promise<unknown>;
export function step(request: unknown): Promise<unknown>;
export function drive(request: unknown): Promise<unknown>;
export function convert(request: unknown): Promise<unknown>;
export function tex(request: unknown): Promise<string>;
export function diagramMountain(request: unknown): Promise<unknown>;
export function diagramExpansion(request: unknown): Promise<unknown>;
export function diagramReduction(request: unknown): Promise<unknown>;
