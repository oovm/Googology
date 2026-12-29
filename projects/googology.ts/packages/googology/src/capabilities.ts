/**
 * Operation-level support matrix.
 *
 * A notation is advertised only up to the operations that are actually
 * executable under a named rule version. Parse/render-only entries are kept
 * separate from expansion support; planned rows have no engine yet.
 */

import type { DiagramKind } from './types.js';
export type { DiagramKind } from './types.js';

/** One operation shown in the matrix. */
export type CapabilityOperation = 'parse' | 'compare' | 'expand' | 'trace' | 'step' | 'diagram' | 'tex' | 'convert';

/** Whether an operation is available. */
export type CapabilityStatus = 'supported' | 'partial' | 'planned' | 'not-supported';

/** One cell of the support matrix. */
export interface CapabilityCell {
    readonly status: CapabilityStatus;
    readonly note?: string;
}

/** Availability of one figure family for one notation system. */
export type DiagramAvailability = 'supported' | 'partial' | 'unavailable';

/** Explicit figure-family availability; missing entries mean all unavailable. */
export const DIAGRAM_AVAILABILITY: Readonly<Record<string, Readonly<Record<DiagramKind, DiagramAvailability>>>> = {
    nat: { abyss: 'unavailable', mountain: 'unavailable', expansion: 'unavailable', block: 'unavailable' },
    cnf: { abyss: 'unavailable', mountain: 'unavailable', expansion: 'supported', block: 'unavailable' },
    veblen: { abyss: 'unavailable', mountain: 'unavailable', expansion: 'supported', block: 'unavailable' },
    bms: { abyss: 'supported', mountain: 'supported', expansion: 'supported', block: 'supported' },
    bocf: { abyss: 'unavailable', mountain: 'unavailable', expansion: 'partial', block: 'unavailable' },
    mocf: { abyss: 'unavailable', mountain: 'unavailable', expansion: 'partial', block: 'unavailable' },
    hydra: { abyss: 'unavailable', mountain: 'unavailable', expansion: 'supported', block: 'unavailable' },
    goodstein: { abyss: 'unavailable', mountain: 'unavailable', expansion: 'partial', block: 'unavailable' },
    pss: { abyss: 'supported', mountain: 'supported', expansion: 'partial', block: 'supported' },
    prss: { abyss: 'supported', mountain: 'supported', expansion: 'supported', block: 'supported' },
    '0-y': { abyss: 'supported', mountain: 'supported', expansion: 'partial', block: 'supported' },
    '1-y': { abyss: 'supported', mountain: 'supported', expansion: 'partial', block: 'supported' },
    'w-y': { abyss: 'supported', mountain: 'supported', expansion: 'partial', block: 'supported' },
};

/** One notation row. */
export interface CapabilityRow {
    readonly id: string;
    readonly name: string;
    readonly batch: 'baseline' | 'first' | 'second' | 'experimental';
    readonly definition: string;
    readonly version: string;
    readonly scope: string;
    readonly source?: string;
    readonly operations: Record<CapabilityOperation, CapabilityCell>;
    /** Figure-family availability when known; planned rows have no figures. */
    readonly figures?: Readonly<Record<DiagramKind, DiagramAvailability>>;
}

/** Operations in display order. */
export const CAPABILITY_OPERATIONS: readonly { readonly id: CapabilityOperation; readonly label: string }[] = [
    { id: 'parse', label: 'parse / construct' },
    { id: 'compare', label: 'compare' },
    { id: 'expand', label: 'expand / fundamental sequence' },
    { id: 'trace', label: 'expansion trace' },
    { id: 'step', label: 'one derivation step' },
    { id: 'diagram', label: 'abyss / expansion figure' },
    { id: 'tex', label: 'toTex' },
    { id: 'convert', label: 'cross-notation conversion' },
];

function planned(): Record<CapabilityOperation, CapabilityCell> {
    return {
        parse: { status: 'planned' },
        compare: { status: 'planned' },
        expand: { status: 'planned' },
        trace: { status: 'planned' },
        step: { status: 'planned' },
        diagram: { status: 'planned' },
        tex: { status: 'planned' },
        convert: { status: 'planned' },
    };
}

/** Current support matrix. */
export const CAPABILITY_ROWS: readonly CapabilityRow[] = [
    {
        id: 'nat',
        name: 'Finite integers',
        batch: 'baseline',
        definition: 'Non-negative finite integers in decimal.',
        version: 'nat@1',
        scope: 'All non-negative finite integers.',
        operations: {
            parse: { status: 'supported' },
            compare: { status: 'supported' },
            expand: { status: 'not-supported', note: 'no fundamental sequence' },
            trace: { status: 'not-supported' },
            diagram: { status: 'not-supported' },
            tex: { status: 'supported' },
            convert: { status: 'supported', note: 'nat-to-cnf@1 and cnf-to-nat@1' },
            step: { status: 'not-supported' },
        },
    },
    {
        id: 'cnf',
        name: 'Cantor normal form',
        batch: 'baseline',
        definition: 'Cantor normal form below ε₀.',
        version: 'cnf@1',
        scope: 'Limit ordinals below ε₀ for expansion.',
        operations: {
            parse: { status: 'supported' },
            compare: { status: 'supported' },
            expand: { status: 'supported' },
            trace: { status: 'supported' },
            diagram: { status: 'supported' },
            tex: { status: 'supported' },
            convert: { status: 'supported', note: 'only through finite bridges' },
            step: { status: 'not-supported' },
        },
    },
    {
        id: 'veblen',
        name: 'Binary Veblen normal form',
        batch: 'baseline',
        definition: 'Finite sums of φ_index(argument) below the small Veblen ordinal.',
        version: 'veblen@1',
        scope: 'Binary Veblen normal form. Conversion to CNF accepts phi_0-only terms; BOCF/MOCF conversion accepts finite indices, with phi_0-only arguments at indices 0 and 1 and finite arguments above 1.',
        operations: {
            parse: { status: 'supported' },
            compare: { status: 'supported' },
            expand: { status: 'supported' },
            trace: { status: 'supported' },
            diagram: { status: 'supported' },
            tex: { status: 'supported' },
            convert: { status: 'partial', note: 'CNF for phi_0-only terms; BOCF/MOCF for finite indices, with infinite second arguments at indices 0 and 1' },
            step: { status: 'not-supported' },
        },
    },
    {
        id: 'bms',
        name: 'BMS4 (default name BMS)',
        batch: 'first',
        definition: 'Bashicu Matrix System version 4; height-one canonical primitive sequences (@1) and multi-row standard matrices up to height 16 (@2).',
        version: 'bms@1 + @2 multi-row rules',
        scope: 'Height one: canonical primitive sequences keep the ordinal-order, rank and CNF bridge claims. Height two to sixteen: standard matrices parse, compare with the lexicographic notation order and expand by the official BM4 equations (active row, per-row ancestor parents, ascension offsets and matrix). Multi-row matrices report `notation-order` comparisons, refuse explicit ordinal-order requests, keep rank undecided and reject all bridges. Non-standard forms are rejected.',
        source: 'https://arxiv.org/abs/2307.04606',
        operations: {
            parse: { status: 'supported', note: 'height one canonical; height two to sixteen standard' },
            compare: { status: 'partial', note: 'ordinal-order for height one; lexicographic notation-order for multi-row' },
            expand: { status: 'supported', note: 'height one @1; multi-row @2 with the official ascension matrix' },
            trace: { status: 'supported', note: 'parent, active row, per-row offsets, good/bad split and added columns' },
            diagram: { status: 'supported', note: 'height-one and multi-row lane abyss; expansion and recorded block figures' },
            tex: { status: 'supported', note: 'height-one and multi-row matrices' },
            convert: { status: 'partial', note: 'canonical primitive sequences to CNF; zero-row matrices also to nat; multi-row rejected' },
            step: { status: 'not-supported' },
        },
    },
    {
        id: 'bm33',
        name: 'BM3.3',
        batch: 'first',
        definition: 'Bashicu Matrix System 3.3, kept as a separate rule version and not treated as BMS4.',
        version: 'BM3.3, definition not frozen in this build',
        scope: 'Planned: same-matrix expansion beside BMS4, recording the first copied-column difference.',
        source: 'https://zhuanlan.zhihu.com/p/1935149289199338477',
        operations: planned(),
    },
    {
        id: '0-y',
        name: '0-Y',
        batch: 'first',
        definition: '0-Y numeric words: a leading 1 followed by positive integers, expanded by the block-copy instruction rebuilt from the BM4 tape.',
        version: '0-y@1, leading-one numeric words',
        scope: 'Parse, compare and expand words that start with 1. Comparison is lexicographic on the written word; expansion rebuilds the tape with the difference-row search, copies the block selected by the last active row, drops the pending last column and reads the word back. The standard generated domain of the cited formalization is a subset of the accepted words: membership is not decided, termination is not claimed outside it, and no ordinal value, rank or conversion is registered.',
        source: 'https://zhuanlan.zhihu.com/p/658396025',
        operations: {
            parse: { status: 'supported', note: 'leading-one words only; zero entries and a first entry other than 1 are rejected' },
            compare: { status: 'partial', note: 'notation-order only: lexicographic order on the written word; no ordinal-order claim' },
            expand: { status: 'partial', note: 'the numeric instruction; the empty word is not-applicable and tapes beyond the working limit are rejected' },
            trace: { status: 'supported', note: 'reconstruction rows, per-copy block roots and heads, final read-back digits and a structured block split; the standard generated domain is not checked' },
            diagram: { status: 'supported', note: 'lane abyss of the reconstructed tape rows (labelled executable numeric word, not a standard-domain claim), expansion samples and recorded block figures with skipped equal candidates' },
            tex: { status: 'supported' },
            convert: { status: 'not-supported' },
            step: { status: 'not-supported' },
        },
    },
    {
        id: 'bocf',
        name: 'BOCF (Buchholz ψ)',
        batch: 'first',
        definition: 'Buchholz ψ_ν with Ω_0 = 1, Ω_ν for 1 ≤ ν < ω and the singular Ω_ω; only standard terms whose arguments satisfy α ∈ C_ν(α).',
        version: 'bocf@1, ν ≤ ω fragment',
        scope: 'Standard ψ_ν terms with ν ≤ ω: parse, compare, rank and TeX. Terms of cofinality ω use the six-rule Buchholz fundamental sequences, including ψ_ω(0)[η] = ψ_η(0); uncountable cofinality reports not-applicable. ψ_0-only terms below ε₀ convert to CNF.',
        source: 'https://neugierde.github.io/cantors-attic/Buchholz%27s_%CF%88_functions',
        operations: {
            parse: { status: 'supported' },
            compare: { status: 'supported' },
            expand: { status: 'partial', note: 'cofinality ω only; uncountable cofinality is not-applicable' },
            trace: { status: 'partial', note: 'cofinality ω only; uncountable cofinality is not-applicable' },
            diagram: {
                status: 'partial',
                note: 'expansion samples and continuous chain for cofinality-ω terms; uncountable cofinality is not-applicable; no abyss or block figure',
            },
            tex: { status: 'supported' },
            convert: { status: 'partial', note: 'CNF below ε₀; Veblen on the indexed φ_0/φ_1 fragment and finite Ω-power chains' },
            step: { status: 'not-supported' },
        },
    },
    {
        id: 'mocf',
        name: 'MOCF (Madore ψ)',
        batch: 'first',
        definition:
            'Madore ψ_ν normal forms: C(α) is the closure of {0, 1, ω, Ω} under addition, multiplication, exponentiation and ξ ↦ ψ(ξ) for ξ < α, with ψ(α) = min {β < Ω : β ∉ C(α)}.',
        version: 'mocf@1, normal forms below ε_{Ω+1}',
        scope: 'Standard sums of ω^β, Ω, finite Ω^n and ψ(β) with β ∈ C(β): parse, compare, rank, TeX and the source fundamental-sequence rules 1–8, 10 and 11. Terms of cofinality Ω report not-applicable; CNF bridges cover the pure ω^β subdomain below ε₀.',
        source: 'https://neugierde.github.io/cantors-attic/Madore%27s_%CF%88_function',
        operations: {
            parse: { status: 'supported' },
            compare: { status: 'supported' },
            expand: { status: 'partial', note: 'cofinality ω only; uncountable cofinality is not-applicable' },
            trace: { status: 'partial', note: 'cofinality ω only; uncountable cofinality is not-applicable' },
            diagram: {
                status: 'partial',
                note: 'expansion samples and continuous chain for cofinality-ω terms; uncountable cofinality is not-applicable; no abyss or block figure',
            },
            tex: { status: 'supported' },
            convert: { status: 'partial', note: 'CNF below ε₀ for pure ω^β terms; Veblen for countable ω/ψ sums below ε₀ and ψ over uniform finite Ω-power sums; no bare Ω principals' },
            step: { status: 'not-supported' },
        },
    },
    {
        id: 'hydra',
        name: 'Kirby–Paris hydra',
        batch: 'first',
        definition: 'Finite ordered rooted trees written with parentheses, where a node with child forest F denotes the sum of ω raised to the ordinal of each child.',
        version: 'hydra@1, canonical trees below ε₀',
        scope: 'Parse, compare, rank, TeX and the ordinal fundamental sequences of limit hydras below ε₀. Canonical trees bridge to CNF both ways; the chop game is a separate derivation step, not an ω-indexed sequence.',
        source: 'https://wiki.googology.top/index.php/Kirby-Paris_Hydra',
        operations: {
            parse: { status: 'supported' },
            compare: { status: 'supported' },
            expand: { status: 'supported', note: 'limit ordinals below ε₀; zero and successors report not-applicable' },
            trace: { status: 'supported' },
            diagram: { status: 'supported', note: 'recorded chop chains and fundamental-sequence figures; no abyss or block figure' },
            tex: { status: 'supported' },
            convert: { status: 'supported', note: 'hydra-to-cnf@1 and cnf-to-hydra@1 below ε₀' },
            step: { status: 'supported', note: 'chops the rightmost head and copies the parent subtree' },
        },
    },
    {
        id: 'goodstein',
        name: 'Goodstein hereditary base',
        batch: 'first',
        definition: 'Hereditary base representations g[b](E) below ε₀, where E is a Cantor normal form whose coefficients are all below b.',
        version: 'goodstein@1, hereditary base representations below ε₀',
        scope: 'Parse, compare, rank, TeX and CNF bridges in both directions. One Goodstein step bumps the base, subtracts one and strictly decreases the ordinal rank; it is not an ω-indexed fundamental sequence.',
        source: 'https://en.wikipedia.org/wiki/Goodstein%27s_theorem',
        operations: {
            parse: { status: 'supported' },
            compare: { status: 'supported' },
            expand: { status: 'not-supported', note: 'no fundamental sequence; the Goodstein step is a separate derivation' },
            trace: { status: 'supported', note: 'bounded Goodstein sequence recorded as derivation steps' },
            diagram: { status: 'supported', note: 'step-chain figure from recorded Goodstein steps; no fundamental-sequence expansion, abyss or block figure' },
            tex: { status: 'supported' },
            convert: { status: 'supported', note: 'goodstein-to-cnf@1 and cnf-to-goodstein@1 below ε₀' },
            step: { status: 'supported', note: 'bumps the base and strictly decreases the ordinal rank' },
        },
    },
    {
        id: 'pss',
        name: 'Pair Sequence System (PSS)',
        batch: 'first',
        definition:
            'Two-row pair sequences accepted only on the reduced fragment: conditions (A) and (B) of the cited PSS formalization hold for every column.',
        version: 'pss@1, reduced two-row fragment',
        scope: 'Parse, compare and expand reduced pair sequences. Comparison is lexicographic; expansion is the section 5.3 rule, with zero-like terms reported as not-applicable. Translation into Buchholz terms uses Trans from section 7.3 on the fragment whose recursive P components are reduced and whose image is standard. The bridge is a translation only: the source does not prove that the native lexicographic order is reflected, so cross-system comparison and rank remain undecided.',
        operations: {
            parse: { status: 'supported', note: 'reduced fragment only; non-reduced terms are rejected' },
            compare: { status: 'partial', note: 'notation-order only: lexicographic order on the declared fragment; no ordinal-order claim' },
            expand: { status: 'partial', note: 'proper-parent columns only; zero-like and one-column terms are not-applicable' },
            trace: { status: 'partial', note: 'one expansion at a time; not a deterministic chop game' },
            diagram: { status: 'supported', note: 'two-row lane abyss with both rows of parent addresses, expansion samples and recorded block figures with per-row delta' },
            tex: { status: 'supported' },
            convert: { status: 'partial', note: 'pss-to-bocf@1 (Trans from section 7.3) as a translation; components that need the section 6.5 reduction map are rejected and no order-preservation claim is made' },
            step: { status: 'not-supported' },
        },
    },
    {
        id: 'prss',
        name: 'Primitive Sequence System (PrSS)',
        batch: 'first',
        definition: 'Standard primitive sequences: a leading 1 followed by positive integers each at most the previous entry plus one.',
        version: 'prss@1, standard primitive-sequence fragment',
        scope: 'Independent PrSS system with its own rule ids, records and domain: lexicographic notation order, nearest-parent verbatim block copying with index + 1 copies, and tail deletion when no parent exists. The canonical fragment whose offset-one matrix is a canonical primitive sequence has an ordinal value and explicit CNF bridges below ε₀; non-canonical accepted words keep only notation order and expansion.',
        operations: {
            parse: { status: 'supported', note: 'leading 1, positive entries, jumps at most one; literal 0 is the empty word' },
            compare: { status: 'partial', note: 'notation-order on written words; cross-system ordinal order only on the canonical primitive-sequence fragment' },
            expand: { status: 'supported', note: 'nearest strictly smaller parent; bad block [parent, last) copied index + 1 times verbatim; no parent deletes the tail' },
            trace: { status: 'supported', note: 'root, active row, width, good/bad split, copies, removed tail, added columns and result' },
            diagram: { status: 'supported', note: 'one-row lane abyss with parent addresses, expansion indices and recorded block figures' },
            tex: { status: 'supported' },
            convert: { status: 'partial', note: 'prss-to-cnf@1 and cnf-to-prss@1 preserve order on the canonical primitive-sequence fragment; non-canonical words are rejected as out of domain' },
            step: { status: 'not-supported' },
        },
    },
    {
        id: '1-y',
        name: '1-Y',
        batch: 'second',
        definition: '1-Y numeric words: a leading 1 followed by positive integers, expanded by the official whYmountain mountain, diagonal bad-root and Mt.Fuji rules.',
        version: '1-y@1, leading-one numeric words, finite numerical expansion',
        scope: 'Parse, compare, expand numerical words with the official whYmountain construction, and draw a layered abyss view. Order is lexicographic notation order. Only the numerical finite expansion is claimed: membership in the generated domain, termination and ordinal value are not decided and no conversion or step game is registered.',
        source: 'https://zhuanlan.zhihu.com/p/1977173571437609075',
        operations: {
            parse: { status: 'supported', note: 'leading-one words only; literal 0 is the empty word' },
            compare: { status: 'partial', note: 'notation-order only: lexicographic order on the written word' },
            expand: { status: 'partial', note: 'official whYmountain mountain, diagonal bad-root and Mt.Fuji numerical expansion; empty word is not-applicable' },
            trace: { status: 'supported', note: 'root, successor flag and recorded expansion steps' },
            step: { status: 'not-supported' },
            diagram: { status: 'supported', note: 'layered abyss of the official mountain construction, expansion samples and recorded block figures' },
            tex: { status: 'supported' },
            convert: { status: 'not-supported' },
        },
    },
    {
        id: 'w-y',
        name: 'ω-Y',
        batch: 'second',
        definition: 'ω-Y (w-y) numeric words: a leading 1 followed by positive integers, expanded by the official StudyAndExpandSequence setting with legBasedAscension=false by default and an explicit legBasedAscension=true variant.',
        version: 'w-y@1 + @2 legBasedAscension variant, leading-one numeric words, finite numerical expansion',
        scope: 'Parse, compare and expand ω-Y numerical words with the official StudyAndExpandSequence nested mountain, selectable legBasedAscension=false or true rule versions, and draw dim-1 contour slices plus recorded block figures. Kept separate from 0-Y and 1-Y. Order is lexicographic notation order; ordinal value, termination and conversion are not claimed.',
        operations: {
            parse: { status: 'supported', note: 'leading-one words only; literal 0 is the empty word' },
            compare: { status: 'partial', note: 'notation-order only: lexicographic order on the written word' },
            expand: { status: 'partial', note: 'official StudyAndExpandSequence numerical expansion with legBasedAscension=false by default and explicit legBasedAscension=true variant; empty word is not-applicable' },
            trace: { status: 'supported', note: 'successor flag, recorded expansion steps and block records' },
            step: { status: 'not-supported' },
            diagram: { status: 'supported', note: 'lane abyss of dim-1 contour slices in reference DFS order, expansion samples and recorded block figures' },
            tex: { status: 'supported' },
            convert: { status: 'not-supported' },
        },
    },
    {
        id: 'zss-hydra',
        name: 'ZSS Hydra',
        batch: 'second',
        definition: 'ZSS Hydra notation, separate from the Y family.',
        version: 'ZSS Hydra, definition not frozen in this build',
        scope: 'Planned: independent cross-check module.',
        operations: planned(),
    },
    {
        id: 'projection',
        name: '2-Projection / upward projection',
        batch: 'second',
        definition: 'Independent projection research module; not a rule of BMS4.',
        version: 'projection, definition not frozen in this build',
        scope: 'Planned: compare with the ZSS/1-Y line from the cited source.',
        source: 'https://zhuanlan.zhihu.com/p/1977173571437609075',
        operations: planned(),
    },
    {
        id: 'upms',
        name: 'UPMS',
        batch: 'experimental',
        definition: 'UPMS variant; rules and version must be recorded per case.',
        version: 'UPMS, definition not frozen in this build',
        scope: 'Experimental: replay only a sourced local case.',
        operations: planned(),
    },
    {
        id: 'tbms',
        name: 'TBMS',
        batch: 'experimental',
        definition: 'TBMS variant; not interchangeable with BMS4.',
        version: 'TBMS, definition not frozen in this build',
        scope: 'Experimental: replay only a sourced local case.',
        operations: planned(),
    },
    {
        id: 'iii-y',
        name: 'III Y',
        batch: 'experimental',
        definition: 'III Y; the cited source says the formal definition is not complete.',
        version: 'III Y, definition not frozen in this build',
        scope: 'Experimental: deliver a note that states its assumptions; no executable rule is claimed.',
        source: 'https://zhuanlan.zhihu.com/p/1988324592343857128',
        operations: planned(),
    },
];

/** Returns the matrix in display order with explicit figure availability. */
export function capabilityRows(): readonly CapabilityRow[] {
    return CAPABILITY_ROWS.map((row) => {
        const figures = DIAGRAM_AVAILABILITY[row.id];
        return figures === undefined ? row : { ...row, figures };
    });
}
