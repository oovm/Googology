export interface WasmBinding {
    version(): string;
    systems(): string;
    rules(): string;
    bridges(): string;
    parse(requestJson: string): string;
    compare(requestJson: string): string;
    rank(requestJson: string): string;
    fs(requestJson: string): string;
    convert(requestJson: string): string;
    tex(requestJson: string): string;
    diagram_mountain(requestJson: string): string;
    diagram_expansion(requestJson: string): string;
    diagram_reduction(requestJson: string): string;
}

export function loadGoogologyWasm(): Promise<WasmBinding>;
export function version(): Promise<string>;
export function systems(): Promise<unknown>;
export function rules(): Promise<unknown>;
export function bridges(): Promise<unknown>;
export function parse(request: unknown): Promise<unknown>;
export function compare(request: unknown): Promise<unknown>;
export function rank(request: unknown): Promise<unknown>;
export function fs(request: unknown): Promise<unknown>;
export function convert(request: unknown): Promise<unknown>;
export function tex(request: unknown): Promise<string>;
export function diagramMountain(request: unknown): Promise<unknown>;
export function diagramExpansion(request: unknown): Promise<unknown>;
export function diagramReduction(request: unknown): Promise<unknown>;
