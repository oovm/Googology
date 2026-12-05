# Notation catalog

The catalog is the family-level registry behind `gog catalog`. It covers modern
Googology notations, methods, structures and functions without pretending they
share one semantics. The Rust core still owns executable rules; the TypeScript
catalog owns names, versions, sources and capability boundaries.

## Layers

Each scheme records these layers separately:

| Layer | Meaning |
| --- | --- |
| `syntax` | parsing and normalization |
| `construct` | object construction and equality |
| `compare` | order comparison under the scheme's rules |
| `expand` | expansion, killing, fundamental sequence or rewrite |
| `termination` | termination or well-order evidence |
| `ordinal` | ordinal interpretation and its applicable range |
| `convert` | conversion to another scheme and its fidelity claim |
| `diagram` | mountain, expansion or dependency figure |
| `export` | `toTex()`, JSON and shareable case format |

States are `supported`, `partial`, `evidence-gap`, `planned` and
`not-supported`. An `evidence-gap` means the computational layer may exist while
the proof obligation is not discharged in this build. A `planned` scheme has no
executable rule yet.

## Families

| Family | Scope |
| --- | --- |
| Basic ordinal | ordinal arithmetic, CNF, ε/ζ, Veblen φ and extensions |
| OCF / collapse | ψ, ψZ, BOCF, MOCF, NOCF and custom collapsing schemes |
| Sequence / Hydra | PrSS, PSS, LPrSS, HPrSS, waiting/admissible/star Hydra, HSS/SSS/ZSS, SGH and Catching |
| Matrix systems | BMS4, double-row BMS, BM3.3, TBMS, non-recursive BMS, LPMS/LPMS2, UPMS, GBMS, Ω-row DBMS, IBMS, Martant BMS, BLM |
| Y sequences | 0-Y, 1-Y, ω-Y, weak MMS, BrSS, III Y, TBMS analysis and same-level mountains |
| Reflection / stability | Π₁–Πω reflection, onto composites, I/M functions, inaccessible/Mahlo/weakly compact, stability and M notation |
| Projection | 1/2/3 projection, upward projection, ψH, projection sequences and reflection-in-OCF behavior |
| Worm / Cutting | Cutting, BO, transfinite Worm, P notation, complexity/transitive patterns and user-defined schemes |
| Large-number functions | FGH, SGH, Hydra and bad-sequence functions, slow descent, Goodstein, TREE, SCG |

## Registry

`src/catalog.ts` exports `NotationCatalog`, `CATALOG`, `NOTATION_FAMILIES` and
the layer types. `NotationCatalog.register` rejects duplicate family or scheme
ids. A family groups schemes but does not merge their rule versions.

The catalog and the operation matrix (`gog support`) are complementary:

- `gog catalog` answers "which schemes exist, and which layers are available?";
- `gog support` answers "which operations are executable for the current
  systems?".

## Rules for promotion

A scheme may move a layer to `supported` only when:

1. its definition and source are pinned;
2. a source case can be replayed at a fixed input and version;
3. the result is checked against an independent expectation or proof;
4. the declared domain returns precise errors outside its range.

Expansion support is not inferred from parsing or rendering. Ordinal
interpretation is not inferred from expansion agreement. A conversion is
accepted only with its preservation claim: same expansion step, order relation,
or candidate ordinal correspondence.
