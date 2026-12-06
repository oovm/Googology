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
| `bms` | first | BMS4 default name; height-one only in this build; `rank` is partial and exact on zero-row matrices and canonical primitive sequences, and other matrices are refused; canonical primitive sequences bridge to CNF below ε₀, zero-row matrices additionally to `nat` |
| `bm33` | first | planned; separate rule version, not BMS4 |
| `0y` | first | planned; round-trip with BMS on a declared common domain |
| `bocf` | first | Buchholz ψ_ν with ν ≤ ω, including the singular Ω_ω: parse, compare, rank, TeX and the six-rule fundamental sequences for terms of cofinality ω; uncountable cofinality reports not-applicable; ψ_0-only terms below ε₀ also bridge to CNF |
| `mocf` | first | Madore ψ below ε_{Ω+1}: parse, compare, rank, TeX and the source fundamental-sequence rules 1–8, 10 and 11 for terms of cofinality ω; uncountable cofinality reports not-applicable; CNF bridges cover pure ω^β terms below ε₀ and direct Veblen bridges cover countable ω/ψ sums plus ψ over uniform finite Ω-power sums |
| `hydra` | first | Kirby–Paris hydras below ε₀: parse, compare, rank, TeX, the ordinal fundamental sequences, a chop step that strictly decreases the ordinal and a bounded battle trace; the tree bridges to CNF in both directions |
| `goodstein` | first | Goodstein hereditary base representations below ε₀: parse, compare, rank, TeX, a one-step derivation that strictly decreases the ordinal rank, a bounded sequence trace, and CNF bridges in both directions; there is no fundamental sequence |
| `pss` | first | Pair Sequence System on the reduced two-row fragment: parse, lexicographic compare, the section 5.3 fundamental sequence and a `pss-to-bocf` translation for terms whose recursive `P` components are reduced and whose image is standard; no ordinal value, so rank is undecided |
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

## Derivation layer

`fgh@1`, `hardy@1` and `sgh@1` evaluate the fast-growing, Hardy and
slow-growing hierarchies. The engine uses the CNF value when one exists and
otherwise the Buchholz, Madore or direct Veblen value, so `nat`, `cnf`, `bms`,
`veblen`, `bocf`, `mocf`, `hydra` and `goodstein` reach the layer on their
bridged domains, including terms beyond ε₀ when a Buchholz or Madore image
exists and Veblen terms whose index is outside those bridges. `pss` has only
a translation into Buchholz terms, without an order-preservation claim, so it
does not reach this layer; the operation reports `bridge/out-of-domain`. Values
are bounded by `u64`; overflow, excessive recursion and uncountable limits
without a countable fundamental sequence are explicit outcomes. This layer
does not decide the `growth-strength` comparison kind.

## Cross-system coverage

Every ordered pair among `nat`, `cnf`, `bms`, `veblen`, `bocf`, `mocf`,
`hydra` and `goodstein` has an executable comparison path. The tests
`every_ordered_system_pair_decides_a_shared_finite_value` and
`every_ordinal_system_pair_decides_a_shared_omega_power` in
`projects/googology.rs/crates/googology/tests/engine.rs` compare the same values after
conversion:

- the finite ordinal `3`, written as `3`, `()()()`, `(()()())` or `g[4](3)`,
  decides every ordered pair including the eight same-system pairs;
- `ω^ω`, written as `ω^ω` in `cnf` and `mocf`, `(0)(1)(2)` in `bms`,
  `φ(0,ω)` in `veblen`, `ψ_0(ω)` in `bocf`, `(((())))` in `hydra` and
  `g[2](ω^ω)` in `goodstein`, decides every ordered pair among the seven
  ordinal systems.

`pss` has a translation into Buchholz through `pss-to-bocf`. On the fragment
whose recursive `P` components are reduced and whose image is standard, the
section 7.3 `Trans`/`Mark` map applies, for example `(0,0)(1,0)` → `ψ_0(1)` and
`(0,0)(1,1)` → `ψ_0(ψ_1(0))`. The source does not prove that the native
lexicographic order on `RTPS` is reflected by the image order, so the bridge is
available to `conv` but not to `compare`; a cross-system comparison reports
`bridge/out-of-domain`. Components that need the section 6.5 reduction map are
rejected in the same way.

The unordered pairs and the bridges they use:

| Pair | Bridges | Common fragment |
| --- | --- | --- |
| `nat`–`cnf` | `nat-to-cnf`, `cnf-to-nat` | finite ordinals |
| `nat`–`bms` | `nat-to-bms`, `bms-to-nat` | zero-row matrices |
| `nat`–`veblen` | via `cnf` | finite ordinals |
| `nat`–`bocf` | via `cnf` | finite ordinals |
| `nat`–`mocf` | via `cnf` | finite ordinals |
| `cnf`–`bms` | `cnf-to-bms`, `bms-to-cnf` | canonical primitive sequences below ε₀ |
| `cnf`–`veblen` | `cnf-to-veblen`, `veblen-to-cnf` | `φ_0`-only terms below ε₀ |
| `cnf`–`bocf` | `cnf-to-bocf`, `bocf-to-cnf` | `ψ_0`-only terms below ε₀ |
| `cnf`–`mocf` | `cnf-to-mocf`, `mocf-to-cnf` | pure `ω^β` terms below ε₀ |
| `bms`–`veblen` | via `cnf` | canonical primitive sequences below ε₀ |
| `bms`–`bocf` | via `cnf` | canonical primitive sequences below ε₀ |
| `bms`–`mocf` | via `cnf` | canonical primitive sequences below ε₀ |
| `veblen`–`bocf` | `veblen-to-bocf`, `bocf-to-veblen` | finite Veblen index fragment |
| `veblen`–`mocf` | `veblen-to-mocf`, `mocf-to-veblen` | `φ_0`/`φ_1` with `φ_0`-only arguments below ε₀; `φ_k(n)` for finite `k ≥ 2`; inverse countable sums and uniform Ω-power arguments |
| `bocf`–`mocf` | via `cnf` | `ψ_0`-only terms below ε₀ |
| `nat`–`hydra` | via `cnf` | finite ordinals |
| `cnf`–`hydra` | `cnf-to-hydra`, `hydra-to-cnf` | all ordinals below ε₀ |
| `bms`–`hydra` | via `cnf` | canonical primitive sequences below ε₀ |
| `veblen`–`hydra` | via `cnf` | `φ_0`-only terms below ε₀ |
| `bocf`–`hydra` | via `cnf` | `ψ_0`-only terms below ε₀ |
| `mocf`–`hydra` | via `cnf` | pure `ω^β` terms below ε₀ |
| `nat`–`goodstein` | via `cnf` | finite ordinals |
| `cnf`–`goodstein` | `cnf-to-goodstein`, `goodstein-to-cnf` | all ordinals below ε₀ |
| `bms`–`goodstein` | via `cnf` | canonical primitive sequences below ε₀ |
| `veblen`–`goodstein` | via `cnf` | `φ_0`-only terms below ε₀ |
| `bocf`–`goodstein` | via `cnf` | `ψ_0`-only terms below ε₀ |
| `mocf`–`goodstein` | via `cnf` | pure `ω^β` terms below ε₀ |
| `hydra`–`goodstein` | via `cnf` | all ordinals below ε₀ |

Growth strength stays `undecided` with `rule/unavailable` for every one of the
sixty-four ordered pairs. Terms outside a bridge's declared domain stay
`undecided` with `bridge/out-of-domain`; the matrix test
`ordinal_system_pairs_report_out_of_domain_on_unbridged_fragments` pins
`bocf ψ_0(Ω + 1)` versus `veblen φ(ω,0)`, `mocf ψ(Ω+1)` versus
`veblen φ(2,ω)`, and bare `mocf Ω` versus `veblen φ(2,ω)`. The formerly
out-of-domain pair `mocf ψ(0)` versus `bocf ψ_0(ψ_1(0))` is now decided as
equal through `veblen`. Pairs that involve
`nat` cannot produce an out-of-domain sample on the finite side, because every
finite integer has an embedding; their undecided cases arise on the ordinal
side and are reported by the same rule.

## First-batch samples

- BMS4 versus BM3.3: the same matrix, and the first copied item affected by the
  rule difference.
- 0-Y versus BMS: round-trip on the common domain, plus expand-then-convert
  against convert-then-expand.
- BOCF versus MOCF: the lifting sample and the Ω_ω–I_ω cases, recording whether
  a change is in a folding parameter, a folding subscript or an outer
  operation.
