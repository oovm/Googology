/**
 * Versioned notation-family catalog.
 *
 * The catalog is the family-level registry. It records what a scheme is and
 * which layers are available; it does not turn a planned notation into an
 * executable rule. Engine support is still owned by the Rust core.
 */

/** Broad family kind. */
export type FamilyKind =
    | 'ordinal-notation'
    | 'collapse'
    | 'sequence'
    | 'matrix'
    | 'reflection'
    | 'projection'
    | 'construction'
    | 'function';

/** What a scheme is, rather than a claim about its strength. */
export type SchemeKind = 'notation' | 'method' | 'function' | 'structure';

/** Capability layers, distinct from the compact operation matrix. */
export type CatalogLayer =
    | 'syntax'
    | 'construct'
    | 'compare'
    | 'expand'
    | 'termination'
    | 'ordinal'
    | 'convert'
    | 'diagram'
    | 'export';

/** State of one layer. */
export type LayerState = 'supported' | 'partial' | 'evidence-gap' | 'planned' | 'not-supported';

/** All layer states for one scheme. */
export type SchemeLayers = Record<CatalogLayer, LayerState>;

/** One notation family. */
export interface NotationFamily {
    readonly id: string;
    readonly name: string;
    readonly summary: string;
    readonly kind: FamilyKind;
    readonly sources: readonly string[];
    readonly schemes: readonly NotationScheme[];
}

/** One scheme, method or function inside a family. */
export interface NotationScheme {
    readonly id: string;
    readonly name: string;
    readonly family: string;
    readonly kind: SchemeKind;
    readonly version: string;
    readonly scope: string;
    readonly layers: SchemeLayers;
    readonly sources: readonly string[];
    readonly relatedResearch?: readonly string[];
}

/** Layers in display order. */
export const CATALOG_LAYERS: readonly { readonly id: CatalogLayer; readonly label: string }[] = [
    { id: 'syntax', label: 'syntax / normalization' },
    { id: 'construct', label: 'construct / equality' },
    { id: 'compare', label: 'order comparison' },
    { id: 'expand', label: 'expand / rewrite' },
    { id: 'termination', label: 'termination / well-order evidence' },
    { id: 'ordinal', label: 'ordinal interpretation' },
    { id: 'convert', label: 'conversion / fidelity' },
    { id: 'diagram', label: 'abyss / expansion / dependency figure' },
    { id: 'export', label: 'TeX / JSON / shareable case' },
];

function layers(overrides: Partial<SchemeLayers> = {}): SchemeLayers {
    return {
        syntax: 'planned',
        construct: 'planned',
        compare: 'planned',
        expand: 'planned',
        termination: 'planned',
        ordinal: 'planned',
        convert: 'planned',
        diagram: 'planned',
        export: 'planned',
        ...overrides,
    };
}

interface SchemeSeed {
    readonly id: string;
    readonly name: string;
    readonly kind?: SchemeKind;
    readonly version?: string;
    readonly scope?: string;
    readonly layers?: SchemeLayers;
    readonly sources?: readonly string[];
    readonly relatedResearch?: readonly string[];
}

interface FamilySeed {
    readonly id: string;
    readonly name: string;
    readonly summary: string;
    readonly kind: FamilyKind;
    readonly sources: readonly string[];
    readonly schemes: readonly SchemeSeed[];
}

function family(seed: FamilySeed): NotationFamily {
    return {
        ...seed,
        schemes: seed.schemes.map((item) => ({
            id: item.id,
            name: item.name,
            family: seed.id,
            kind: item.kind ?? 'notation',
            version: item.version ?? 'definition not frozen in this build',
            scope: item.scope ?? 'Planned; no executable rule in this build.',
            layers: item.layers ?? layers(),
            sources: item.sources ?? seed.sources,
            relatedResearch: item.relatedResearch,
        })),
    };
}

const veblenLayers = layers({
    syntax: 'supported',
    construct: 'supported',
    compare: 'supported',
    expand: 'supported',
    termination: 'evidence-gap',
    ordinal: 'supported',
    convert: 'partial',
    diagram: 'supported',
    export: 'supported',
});

const bocfLayers = layers({
    syntax: 'supported',
    construct: 'supported',
    compare: 'supported',
    expand: 'partial',
    termination: 'evidence-gap',
    ordinal: 'supported',
    convert: 'partial',
    diagram: 'partial',
    export: 'supported',
});

const mocfLayers = layers({
    syntax: 'supported',
    construct: 'supported',
    compare: 'supported',
    expand: 'partial',
    termination: 'evidence-gap',
    ordinal: 'supported',
    convert: 'partial',
    diagram: 'partial',
    export: 'supported',
});

const hydraLayers = layers({
    syntax: 'supported',
    construct: 'supported',
    compare: 'supported',
    expand: 'supported',
    termination: 'evidence-gap',
    ordinal: 'supported',
    convert: 'supported',
    diagram: 'supported',
    export: 'supported',
});

const goodsteinLayers = layers({
    syntax: 'supported',
    construct: 'supported',
    compare: 'supported',
    expand: 'not-supported',
    termination: 'evidence-gap',
    ordinal: 'supported',
    convert: 'supported',
    diagram: 'partial',
    export: 'supported',
});

const commonLayers = layers({
    syntax: 'supported',
    construct: 'supported',
    compare: 'supported',
    expand: 'supported',
    termination: 'evidence-gap',
    ordinal: 'supported',
    convert: 'supported',
    diagram: 'supported',
    export: 'supported',
});

const prssLayers = layers({
    syntax: 'supported',
    construct: 'supported',
    compare: 'partial',
    expand: 'supported',
    termination: 'evidence-gap',
    ordinal: 'partial',
    convert: 'partial',
    diagram: 'supported',
    export: 'supported',
});

const growthFunctionLayers = layers({
    syntax: 'supported',
    construct: 'supported',
    compare: 'not-supported',
    expand: 'not-supported',
    termination: 'evidence-gap',
    ordinal: 'supported',
    convert: 'not-supported',
    diagram: 'not-supported',
    export: 'supported',
});

/** The versioned family registry. */
export const NOTATION_FAMILIES: readonly NotationFamily[] = [
    family({
        id: 'basic-ordinal',
        name: 'Basic ordinal notations',
        summary: 'Ordinal arithmetic, normal forms, ε/ζ, Veblen φ and its finite, infinite and transfinite extensions.',
        kind: 'ordinal-notation',
        sources: ['https://zhuanlan.zhihu.com/p/315714991'],
        schemes: [
            {
                id: 'nat',
                name: 'Finite integers',
                version: 'nat@1',
                scope: 'Non-negative finite integers.',
                layers: layers({
                    syntax: 'supported',
                    construct: 'supported',
                    compare: 'supported',
                    expand: 'not-supported',
                    termination: 'supported',
                    ordinal: 'supported',
                    convert: 'supported',
                    diagram: 'not-supported',
                    export: 'supported',
                }),
            },
            {
                id: 'cnf',
                name: 'Cantor normal form',
                version: 'cnf@1',
                scope: 'Cantor normal form below ε₀.',
                layers: commonLayers,
            },
            {
                id: 'goodstein',
                name: 'Goodstein hereditary base',
                version: 'goodstein@1, hereditary base representations below ε₀',
                scope: 'Parse, compare, rank, TeX and CNF bridges for g[b](E) terms whose hereditary digits are below b. Each Goodstein step bumps the base and strictly decreases the ordinal rank; the step is a derivation, not an ω-indexed fundamental sequence.',
                layers: goodsteinLayers,
                sources: ['https://en.wikipedia.org/wiki/Goodstein%27s_theorem'],
            },
            { id: 'epsilon-zeta', name: 'ε / ζ ordinals' },
            {
                id: 'veblen',
                name: 'Veblen φ function',
                version: 'veblen@1, binary normal form below the small Veblen ordinal',
                scope: 'Executable: parse, compare, rank, fundamental sequences, diagrams and TeX. CNF conversion is limited to phi_0-only terms; BOCF conversion accepts a finite index, with any phi_0-only second argument at indices 0 and 1.',
                layers: veblenLayers,
                sources: ['https://zhuanlan.zhihu.com/p/315714991'],
            },
            { id: 'extended-veblen', name: 'Extended Veblen' },
            { id: 'finite-infinite-transfinite-veblen', name: 'Finite / infinite / transfinite Veblen' },
        ],
    }),
    family({
        id: 'ocf',
        name: 'OCF and collapsing notations',
        summary: 'Several ψ and collapsing schemes; a ψ symbol is not a single global function.',
        kind: 'collapse',
        sources: ['https://zhuanlan.zhihu.com/p/614029039', 'https://zhuanlan.zhihu.com/p/1928160006743789750'],
        schemes: [
            {
                id: 'bocf',
                name: 'BOCF (Buchholz ψ)',
                version: 'bocf@1, Buchholz ψ_ν with ν ≤ ω',
                scope: 'Standard ψ_ν terms with ν ≤ ω, including the singular Ω_ω: parse, compare, rank and TeX. Terms of cofinality ω expand by the six-rule Buchholz list; uncountable cofinality reports not-applicable. ψ_0-only terms below ε₀ also convert to CNF.',
                layers: bocfLayers,
                sources: [
                    'https://zhuanlan.zhihu.com/p/650729032',
                    'https://googology.fandom.com/wiki/Buchholz%27s_function',
                    'https://neugierde.github.io/cantors-attic/Buchholz%27s_%CF%88_functions',
                ],
            },
            {
                id: 'mocf',
                name: 'MOCF (Madore ψ)',
                version: 'mocf@1, normal forms below ε_{Ω+1}',
                scope: 'Standard sums of ω^β, Ω, finite Ω^n and ψ(β) with β ∈ C(β): parse, compare, rank, TeX and the source fundamental-sequence rules 1–8, 10 and 11. CNF bridges cover the pure ω^β subdomain below ε₀.',
                layers: mocfLayers,
                sources: [
                    'https://zhuanlan.zhihu.com/p/650729032',
                    'https://neugierde.github.io/cantors-attic/Madore%27s_%CF%88_function',
                ],
            },
            { id: 'nocf', name: 'NOCF' },
            { id: 'psi-z', name: 'ψZ' },
            { id: 'custom-ocf', name: 'Custom collapsing scheme', kind: 'method' },
        ],
    }),
    family({
        id: 'sequence-hydra',
        name: 'Elementary sequences and Hydra',
        summary: 'Sequences and Hydra systems with their own rewrite rules; expansion does not imply a proved order type.',
        kind: 'sequence',
        sources: ['https://zhuanlan.zhihu.com/p/655052562', 'https://zhuanlan.zhihu.com/p/668076705'],
        schemes: [
            {
                id: 'prss',
                name: 'PrSS',
                version: 'prss@1, standard primitive-sequence fragment',
                scope: 'Parse, compare and expand standard primitive sequences. Comparison is lexicographic notation order, expansion copies the bad block under the nearest smaller parent. On the canonical fragment whose offset-one matrix is a canonical primitive sequence, explicit CNF bridges and ordinal rank below ε₀ are available; non-canonical accepted words keep only notation order and expansion.',
                layers: prssLayers,
            },
            { id: 'pss-hydra', name: 'PSS Hydra' },
            {
                id: 'hydra',
                name: 'Kirby–Paris hydra',
                version: 'hydra@1, canonical trees below ε₀',
                scope: 'Parse, compare, rank, TeX and ordinal fundamental sequences below ε₀. CNF bridges are total in both directions; the chop game is not exposed as an ω-indexed sequence.',
                layers: hydraLayers,
                sources: ['https://wiki.googology.top/index.php/Kirby-Paris_Hydra'],
            },
            { id: 'lprss', name: 'LPrSS' },
            { id: 'hprss', name: 'HPrSS' },
            { id: 'one-waiting-hydra', name: '1-Waiting Hydra' },
            { id: 'admissible-hydra', name: 'Admissible Hydra' },
            { id: 'star-hydra', name: 'Star Hydra' },
            { id: 'hss', name: 'HSS' },
            { id: 'sss', name: 'SSS' },
            { id: 'zss-hydra', name: 'ZSS Hydra' },
            {
                id: 'sgh',
                name: 'SGH',
                kind: 'function',
                version: 'sgh/definition@1, single-point evaluation',
                scope: 'Evaluate the slow-growing hierarchy at one finite index on an ordinal-valued term. Single-point values do not decide growth-strength comparison.',
                layers: growthFunctionLayers,
            },
            { id: 'catching', name: 'Catching function', kind: 'function' },
        ],
    }),
    family({
        id: 'matrix',
        name: 'BMS and matrix systems',
        summary: 'BMS4 and other matrix variants; row count and rule version are recorded per system, never guessed from a name.',
        kind: 'matrix',
        sources: [
            'https://arxiv.org/abs/2307.04606',
            'https://zhuanlan.zhihu.com/p/2048402871910241132',
            'https://zhuanlan.zhihu.com/p/2065812036156707648',
            'https://zhuanlan.zhihu.com/p/2065814452419745031',
        ],
        schemes: [
            {
                id: 'bms',
                name: 'BMS4 (default name BMS)',
                version: 'bms@1 + @2 multi-row rules',
                scope: 'Height-one canonical primitive sequences carry the ordinal claims. Multi-row standard matrices up to height 16 parse, compare lexicographically and expand by the official BM4 equations; their termination, ordinal value and bridges stay unproven in this build.',
                layers: layers({
                    syntax: 'supported',
                    construct: 'supported',
                    compare: 'partial',
                    expand: 'supported',
                    termination: 'evidence-gap',
                    ordinal: 'partial',
                    convert: 'partial',
                    diagram: 'supported',
                    export: 'supported',
                }),
                relatedResearch: ['bms-three-row-lifting', 'bms4-part6', 'bms4-part7', 'bms4-retraction'],
            },
            { id: 'double-row-bms', name: 'Double-row BMS' },
            {
                id: 'pss',
                name: 'Pair Sequence System (PSS)',
                version: 'pss@1, reduced two-row fragment',
                scope: 'Parse, compare and expand reduced pair sequences under the section 5.3 rule. Comparison is lexicographic. Trans from section 7.3 translates a subfragment into Buchholz terms as a conversion; terms that need the section 6.5 reduction map are rejected, and no order-preserving comparison or ordinal rank is claimed.',
                layers: layers({
                    syntax: 'partial',
                    construct: 'partial',
                    compare: 'partial',
                    expand: 'partial',
                    termination: 'evidence-gap',
                    ordinal: 'not-supported',
                    convert: 'partial',
                    diagram: 'supported',
                    export: 'partial',
                }),
                sources: ['local formalization: ペア数列の停止性 (2024), sections 5–6'],
            },
            { id: 'bm33', name: 'BM3.3', version: 'BM3.3, definition not frozen in this build' },
            { id: 'tbms', name: 'TBMS' },
            { id: 'non-recursive-bms', name: 'Non-recursive BMS' },
            { id: 'non-recursive-row-bms', name: 'Non-recursive row BMS' },
            { id: 'lpms', name: 'LPMS' },
            { id: 'lpms2', name: 'LPMS2' },
            { id: 'upms', name: 'UPMS' },
            { id: 'gbms', name: 'GBMS' },
            { id: 'omega-row-dbms', name: 'Ω-row DBMS' },
            { id: 'ibms', name: 'IBMS' },
            { id: 'martant-bms', name: 'Martant BMS' },
            { id: 'blm', name: 'BLM' },
        ],
    }),
    family({
        id: 'y-sequence',
        name: 'Y sequences and derived sequences',
        summary: '0-Y, 1-Y, ω-Y and related mountain sequences, including conversion fidelity and lifting effects.',
        kind: 'sequence',
        sources: ['https://zhuanlan.zhihu.com/p/1941488942563188959', 'https://zhuanlan.zhihu.com/p/10455173126'],
        schemes: [
            {
                id: '0-y',
                name: '0-Y',
                version: '0-y@1, leading-one numeric words',
                scope: 'Parse, compare and expand numeric words that start with 1. Order is the lexicographic order of the written word. Expansion rebuilds the BM4 tape with the difference-row search, copies the block selected by the last active row and reads the word back. The standard generated domain of the cited formalization is a subset of the accepted words, membership is not decided here, and no ordinal value or conversion is claimed.',
                layers: layers({
                    syntax: 'partial',
                    construct: 'partial',
                    compare: 'partial',
                    expand: 'partial',
                    termination: 'evidence-gap',
                    ordinal: 'not-supported',
                    convert: 'not-supported',
                    diagram: 'supported',
                    export: 'partial',
                }),
                sources: ['https://zhuanlan.zhihu.com/p/658396025'],
            },
            {
                id: '1-y',
                name: '1-Y',
                version: '1-y@1, leading-one numeric words, finite numerical expansion',
                scope: 'Parse, compare and expand leading-one numeric words under the official whYmountain mountain, diagonal bad-root and Mt.Fuji numerical rules. Order is lexicographic notation order. Only finite numerical expansion and layered abyss, expansion and recorded block views are claimed; ordinal value, termination and conversion are not claimed.',
                layers: layers({
                    syntax: 'partial',
                    construct: 'partial',
                    compare: 'partial',
                    expand: 'partial',
                    termination: 'evidence-gap',
                    ordinal: 'not-supported',
                    convert: 'not-supported',
                    diagram: 'supported',
                    export: 'partial',
                }),
                sources: ['https://zhuanlan.zhihu.com/p/1977173571437609075'],
            },
            {
                id: 'w-y',
                name: 'ω-Y',
                version: 'w-y@1 + @2 legBasedAscension variant, leading-one numeric words, finite numerical expansion',
                scope: 'Parse, compare and expand leading-one numeric words under the official StudyAndExpandSequence setting with default legBasedAscension=false and explicit legBasedAscension=true variant. Kept separate from 0-Y and 1-Y. Order is lexicographic notation order; ordinal value, termination and conversion are not claimed.',
                layers: layers({
                    syntax: 'partial',
                    construct: 'partial',
                    compare: 'partial',
                    expand: 'partial',
                    termination: 'evidence-gap',
                    ordinal: 'not-supported',
                    convert: 'not-supported',
                    diagram: 'supported',
                    export: 'partial',
                }),
                sources: ['https://github.com/Naruyoko/StudyAndExpandSequence'],
            },
            { id: 'weak-mms', name: 'Weak MMS' },
            { id: 'brss', name: 'BrSS' },
            { id: 'iii-y', name: 'III Y', sources: ['https://zhuanlan.zhihu.com/p/1988324592343857128'] },
            { id: 'y-tbms-analysis', name: 'Y / TBMS analysis', kind: 'method' },
            { id: 'same-level-mountain', name: 'Same-level mountain sequence', kind: 'structure' },
        ],
    }),
    family({
        id: 'reflection',
        name: 'Reflection, admissible, stable and large-cardinal notations',
        summary: 'Reflection predicates, admissible enumerations, stability and large-cardinal encodings, kept separate from their BMS/OCF calibrations.',
        kind: 'reflection',
        sources: ['https://zhuanlan.zhihu.com/p/707538647', 'https://zhuanlan.zhihu.com/p/683848348'],
        schemes: [
            { id: 'pi1-reflection', name: 'Π₁ reflection' },
            { id: 'pi2-reflection', name: 'Π₂ reflection' },
            { id: 'pi3-reflection', name: 'Π₃ reflection' },
            { id: 'pi-omega-reflection', name: 'Πω reflection' },
            { id: 'onto-composite', name: 'onto and composite reflection' },
            { id: 'multi-i-m', name: 'Multi-variable I / M functions' },
            { id: 'recursive-inaccessible', name: 'Recursive inaccessible' },
            { id: 'mahlo', name: 'Mahlo' },
            { id: 'weakly-compact', name: 'Weakly compact' },
            { id: 'sigma1-stable', name: 'Σ₁ stable' },
            { id: 'pfec-stable', name: 'pfec stable' },
            { id: 'non-gandy', name: 'Non-Gandy' },
            { id: 'm-notation', name: 'M notation' },
            { id: 'two-operation', name: '2-operation', kind: 'method' },
        ],
    }),
    family({
        id: 'projection',
        name: 'Projection and non-recursive representations',
        summary: '1/2/3 projection, upward projection, ψH projection and projection sequences as independent schemes.',
        kind: 'projection',
        sources: ['https://zhuanlan.zhihu.com/p/682160576', 'https://zhuanlan.zhihu.com/p/1965734217116792250'],
        schemes: [
            { id: 'one-projection', name: '1-projection' },
            { id: 'two-projection', name: '2-projection' },
            { id: 'three-projection', name: '3-projection' },
            { id: 'upward-projection', name: 'Upward projection' },
            { id: 'psi-h-projection', name: 'ψH projection' },
            { id: 'projection-sequence', name: 'Projection sequence' },
            { id: 'reflection-ocf-behavior', name: 'Reflection ordinals in OCF', kind: 'method' },
        ],
    }),
    family({
        id: 'worm-cutting',
        name: 'Worm, Cutting and other construction patterns',
        summary: 'Construction schemes and user-defined notations; syntax and examples can be recorded before any ordinal analysis is claimed.',
        kind: 'construction',
        sources: ['https://zhuanlan.zhihu.com/p/604662014', 'https://zhuanlan.zhihu.com/p/1994324920830796866'],
        schemes: [
            { id: 'cutting', name: 'Cutting', kind: 'method' },
            { id: 'bo', name: 'BO', kind: 'method' },
            { id: 'transfinite-worm', name: 'Transfinite Worm' },
            { id: 'p-notation', name: 'P notation' },
            { id: 'complexity-transitive-pattern', name: 'Complexity / transitive pattern', kind: 'method' },
            { id: 'user-defined', name: 'User-defined notation', kind: 'notation' },
        ],
    }),
    family({
        id: 'large-number',
        name: 'Large-number functions and proof-theoretic benchmarks',
        summary: 'FGH, SGH, Hydra and bad-sequence functions, Goodstein, TREE/SCG and related benchmarks.',
        kind: 'function',
        sources: ['https://zhuanlan.zhihu.com/p/2000485220730835308', 'https://zhuanlan.zhihu.com/p/353087818'],
        schemes: [
            {
                id: 'fgh',
                name: 'Fast-growing hierarchy',
                kind: 'function',
                version: 'fgh/definition@1, single-point evaluation',
                scope: 'Evaluate the fast-growing hierarchy at one finite index on an ordinal-valued term. Single-point values do not decide growth-strength comparison.',
                layers: growthFunctionLayers,
            },
            {
                id: 'hardy',
                name: 'Hardy hierarchy',
                kind: 'function',
                version: 'hardy/definition@1, single-point evaluation',
                scope: 'Evaluate the Hardy hierarchy at one finite index on an ordinal-valued term. Single-point values do not decide growth-strength comparison.',
                layers: growthFunctionLayers,
            },
            { id: 'hydra-function', name: 'Hydra function', kind: 'function' },
            { id: 'bad-sequence-function', name: 'Bad-sequence function', kind: 'function' },
            { id: 'slow-descent', name: 'Slow descent', kind: 'function' },
            { id: 'fast-growth', name: 'Fast growth', kind: 'function' },
            { id: 'tree', name: 'TREE', kind: 'function' },
            { id: 'scg', name: 'SCG', kind: 'function' },
        ],
    }),
];

/** Registry with duplicate checks. */
export class NotationCatalog {
    private readonly familyIndex = new Map<string, NotationFamily>();
    private readonly schemeIndex = new Map<string, NotationScheme>();

    constructor(families: readonly NotationFamily[]) {
        for (const item of families) {
            this.register(item);
        }
    }

    /** Registers one family and every scheme in it. */
    register(item: NotationFamily): void {
        if (this.familyIndex.has(item.id)) {
            throw new Error(`duplicate notation family \`${item.id}\``);
        }
        for (const scheme of item.schemes) {
            if (this.schemeIndex.has(scheme.id)) {
                throw new Error(`duplicate notation scheme \`${scheme.id}\``);
            }
        }
        this.familyIndex.set(item.id, item);
        for (const scheme of item.schemes) {
            this.schemeIndex.set(scheme.id, scheme);
        }
    }

    /** Families in registration order. */
    families(): readonly NotationFamily[] {
        return [...this.familyIndex.values()];
    }

    /** All schemes in registration order. */
    schemes(): readonly NotationScheme[] {
        return [...this.schemeIndex.values()];
    }

    /** Looks up a family. */
    family(id: string): NotationFamily | undefined {
        return this.familyIndex.get(id);
    }

    /** Looks up a scheme. */
    scheme(id: string): NotationScheme | undefined {
        return this.schemeIndex.get(id);
    }
}

/** The current catalog. */
export const CATALOG = new NotationCatalog(NOTATION_FAMILIES);
