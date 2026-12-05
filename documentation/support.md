# Notation support matrix

`gog support` is the operation-level contract. A notation is advertised only
up to what is executable under a named rule version and a declared scope.

## Operations

| Operation | Meaning |
| --- | --- |
| `parse` | parse or construct a term |
| `compare` | decide the notation order under its rule version |
| `expand` | expand a limit term or give a fundamental sequence |
| `trace` | expose the parent, copied part, copies and added columns |
| `diagram` | render a mountain or expansion figure from computed records |
| `tex` | return a TeX fragment |
| `convert` | convert to another notation with a declared preserved relation |

Statuses are `supported`, `partial`, `planned` and `not-supported`. `partial`
always names its subdomain. `planned` means there is no executable rule yet;
a parse-only or render-only notation is listed separately and is not counted as
supporting expansion.

## Current rows

| Notation | Batch | Current state |
| --- | --- | --- |
| `nat` | baseline | parse, compare, TeX and finite bridges |
| `cnf` | baseline | parse, compare, expansion, trace, figures, TeX and finite bridges |
| `bms` | first | BMS4 default name; height-one only in this build; canonical primitive sequences bridge to CNF below ε₀, zero-row matrices additionally to `nat` |
| `bm33` | first | planned; separate rule version, not BMS4 |
| `0y` | first | planned; round-trip with BMS on a declared common domain |
| `bocf` | first | Buchholz ψ_ν with ν ≤ ω, including the singular Ω_ω: parse, compare, rank, TeX and the six-rule fundamental sequences for terms of cofinality ω; uncountable cofinality reports not-applicable; ψ_0-only terms below ε₀ also bridge to CNF |
| `mocf` | first | Madore ψ below ε_{Ω+1}: parse, compare, rank, TeX and the source fundamental-sequence rules 1–8, 10 and 11 for terms of cofinality ω; uncountable cofinality reports not-applicable; CNF bridges cover the pure ω^β subdomain below ε₀ |
| `1y` | second | planned |
| `omega-y` | second | planned |
| `zss-hydra` | second | planned |
| `projection` | second | planned; independent research module |
| `upms` | experimental | planned; replay only a sourced local case |
| `tbms` | experimental | planned; not interchangeable with BMS4 |
| `iii-y` | experimental | planned; the source says its formal definition is incomplete |

## Expansion gate

A notation moves to `supported` for expansion only when:

1. its rule version and source are pinned;
2. a source expansion can be replayed at a fixed index;
3. the parent, copied part, copies and added columns are recorded;
4. a typed error is returned outside the declared domain.

A conversion is accepted separately. It must state whether it preserves the
same expansion step, the order relation, or only a candidate ordinal
correspondence. A few matching examples do not establish order preservation
over a whole domain.

## First-batch samples

- BMS4 versus BM3.3: the same matrix, and the first copied item affected by the
  rule difference.
- 0-Y versus BMS: round-trip on the common domain, plus expand-then-convert
  against convert-then-expand.
- BOCF versus MOCF: the lifting sample and the Ω_ω–I_ω cases, recording whether
  a change is in a folding parameter, a folding subscript or an outer
  operation.
