# Rules and provenance

A rule is versioned, declares its domain, and states what it preserves. The
engine has no hidden rule. Cross-system rules are maintained separately from the
systems they connect.

## Systems

### `nat` version 1

- Domain: non-negative finite integers in decimal.
- Native comparison kind: `finite-size`.
- Fundamental sequence: unavailable (finite terms are not limits).
- Ordinal value: exact (the finite ordinal).
- Rules: `nat/decimal@1`, `nat/size-order@1`, `nat/finite-ordinal@1`,
  `nat/normalize@1`.

### `cnf` version 1

- Domain: Cantor normal form below ε₀.
- Native comparison kind: `ordinal-order`.
- Fundamental sequence: yes.
- Ordinal value: exact.
- Rules: `cnf/syntax@1`, `cnf/order@1`, `cnf/fundamental-sequence@1`,
  `cnf/ordinal-value@1`, `cnf/normalize@1`.

Syntax: `ω` (or `w`), powers with `^`, coefficients with `*` or `·`, sums with
`+`, and parentheses for composite exponents. Examples: `ω^2 + ω·2 + 7`,
`ω^(ω^2+1)`.

### `veblen` version 1 (binary Veblen normal form)

- Domain: finite sums of principal terms `φ_index(argument)` below the small
  Veblen ordinal.
- Native comparison kind: `ordinal-order`.
- Fundamental sequence: yes, for limits in the declared normal form.
- Ordinal value: exact under `veblen/ordinal-value@1`.
- Rules: `veblen/syntax@1`, `veblen/order@1`,
  `veblen/fundamental-sequence@1`, `veblen/ordinal-value@1`,
  `veblen/normalize@1`.

Syntax: `φ(α, β)`, `φ_α(β)`, `phi(α, β)`, `ω`, `ε`, decimal terms and sums
with `+`. Examples: `φ(1,0)`, `φ(0,φ(1,0))`, `φ(0,2) + 7`.

Normalization sorts principal terms into non-increasing order and collapses
fixed points: for example `φ_0(φ_1(0))` normalizes to `φ_1(0)`. Fundamental
sequences use `φ_α(β[n])` when `β` is a limit, the CNF convention
`φ_0(β+1)[n] = φ_0(β)·(n+1)`, and fixed-point iteration for successor indices.

### `bocf` version 1 (Buchholz ψ, ν ≤ ω)

- Domain: standard Buchholz `ψ_ν` terms with `Ω_0 = 1` and `ν ≤ ω`, where
  `Ω_ν` is the `ν`-th uncountable cardinal for `1 ≤ ν < ω` and `Ω_ω` is the
  singular limit `sup {Ω_n | n < ω}`. A principal `ψ_ν(α)` is
  accepted only when `α ∈ C_ν(α)`, the standard-form condition of Buchholz's
  1986 definition.
- Native comparison kind: `ordinal-order`.
- Fundamental sequence: the six rules listed for Buchholz ψ. A sum expands its
  last principal; `ψ_ω(0)[η] = ψ_η(0)`; `ψ_ν(β+1)[η] = ψ_ν(β)·η`; a countable-cofinality argument
  expands pointwise as `ψ_ν(β[η])`; a cardinal-cofinality argument larger than
  `ν` uses the rule-6 iteration `γ[0] = Ω_μ`, `γ[η+1] = ψ_μ(β[γ[η]])`,
  `ψ_ν(β)[η] = ψ_ν(β[γ[η]])`, where `μ` comes from `cof(β) = Ω_{μ+1}`. The
  observation index is the source's `η`, so index 0 yields the empty coefficient
  in rule 4. Terms of uncountable cofinality, such as `ψ_1(0)` and
  `ψ_1(ψ_1(0))`, have no ω-indexed sequence and report `rule/not-applicable`
  instead of a guessed approximation.
- Ordinal value: exact under `bocf/ordinal-value@1`.
- Rules: `bocf/syntax@1`, `bocf/order@1`, `bocf/fundamental-sequence@2`,
  `bocf/ordinal-value@1`, `bocf/normalize@1`.

Syntax: `ψ_ν(α)` or `psi_ν(α)`; `ψ(α)` means `ψ_0(α)`, `Ω` means `ψ_1(0)`,
`Ω_ν` means `ψ_ν(0)`, `Ω_ω` and `ψ_ω(0)` are the same term, `ω` means
`ψ_0(1)`; decimal finite terms and sums with `+`. Examples:
`ψ_0(ψ_1(0))` (ε₀), `ψ_0(ψ_1(0)+1)`, `ψ_0(ψ_1(ψ_1(0)))` (Γ₀), `Ω_2`,
`Ω_ω`, `Ω + 1`.

Comparison orders principal terms by subscript, then by argument, and sums
lexicographically. A term is canonical only when every argument lies in its own
closure: `ψ_0(ψ_0(ψ_1(0)))` denotes ε₀ again and is rejected as
`bocf/non-standard-term` instead of being rewritten. Subscripts too large to
represent are `bocf/out-of-domain`. The `cnf-to-bocf` and `bocf-to-cnf`
bridges cover the
`ψ_0`-only subdomain below ε₀. The `veblen-to-bocf` and `bocf-to-veblen`
bridges add `φ_0(β) = ψ_0(β)` for any `φ_0`-only `β`, the index-one identity
`φ_1(β) = ψ_0(Ω·(1+β))` with `ψ_1(γ) = Ω·ω^γ`, and
`φ_k(β) = ψ_0(Ω^k(1+β))` for `k ≥ 2` with finite `β`. This decides comparisons
such as `veblen φ(2,0)` versus `bocf ψ_0(ψ_1(ψ_1(0)))` (both ζ₀) and
`veblen φ(1,ω)` versus `bocf ψ_0(ψ_1(1))` (both ε_ω). A Veblen index above one
with an infinite second argument, or a `ψ_0` argument that is neither
elementary nor an all-`ψ_1` elementary sum, stays `undecided` with
`bridge/out-of-domain`.

Definition source: Buchholz (1986), as summarized at
<https://googology.fandom.com/wiki/Buchholz%27s_function>; the fundamental
sequences follow the six-rule list at
<https://neugierde.github.io/cantors-attic/Buchholz%27s_%CF%88_functions>. Only the `ν ≤ ω`
fragment is frozen in this build; the Mahlo extension and the `Ω_ω–I_ω`
comparison remain planned and are not implied by these rules.

### `mocf` version 1 (Madore ψ below ε_{Ω+1})

- Domain: standard Madore ψ terms `C(α) = ⋃_n C_n(α)` generated from
  `{0, 1, ω, Ω}` by addition, multiplication, exponentiation and
  `ξ ↦ ψ(ξ)` for `ξ < α`, with `ψ(α) = min {β < Ω : β ∉ C(α)}`. A term is a
  non-increasing sum of principal terms `Ω`, `Ω^n` with finite `n ≥ 2`,
  `ω^β`, and `ψ(β)`. A principal `ω^β` is accepted only when `β < ω^β` and
  `β` is not a positive finite multiple of `Ω`; a principal `ψ(β)` is
  accepted only when `β ∈ C(β)`.
- Native comparison kind: `ordinal-order`.
- Comparison: sums compare lexicographically. `Ω^m` orders by height, `ψ`
  by argument because `ψ` is strictly increasing on standard arguments, and
  `ω^α` by exponent. Since `Ω^n = ω^(Ω·n)` and `Ω = ω^Ω`, the cross-kind
  cases reduce to `ω^α < Ω^n ⟺ α < Ω·n` and `ω^α < Ω ⟺ α < Ω`.
- Standard-form decision: `β ∈ C(β)` is decided syntactically. The base
  contains `0, 1, ω, Ω` and the closure is under addition and exponentiation,
  so `β ∈ C(β)` holds exactly when every ψ-argument occurring in `β` is below
  `β`. For example `ψ(Ω)` is standard but `ψ(ψ(Ω))` is rejected, because
  `ψ(Ω) = ζ₀` and `Ω < ζ₀` fails.
- Ordinal value: exact under `mocf/ordinal-value@1`.
- Fundamental sequences: the source's rules 1–8, 10 and 11 at an observation
  index `η`. A sum expands its last principal; `ω^β` uses rule 2 for a limit
  exponent and rule 3 for a successor exponent; `ψ(0)` and `ψ(β+1)` iterate
  `x ↦ ω^x`; `ψ(β)` for a limit `β` uses rule 10 when `cof(β)=ω` and rule 11
  (`ψ(β[ψ(β)[n]])`) when `cof(β)=Ω`; `Ω^β` uses rule 7 for a successor
  exponent and rule 8 for an exponent of cofinality `Ω`. Rule 9 expands
  `ε_{Ω+1}`, which has no finite normal form in this fragment. Terms of
  cofinality `Ω`, such as `Ω` and `Ω^2`, have no ω-indexed sequence and report
  `rule/not-applicable`.
- Rules: `mocf/syntax@1`, `mocf/order@1`, `mocf/fundamental-sequence@1`,
  `mocf/ordinal-value@1`, `mocf/normalize@1`. The `cnf-to-mocf` and
  `mocf-to-cnf` bridges cover the pure `ω^β` subdomain below ε₀. The
  `veblen-to-mocf` and `mocf-to-veblen` bridges additionally cover
  `φ_0(β) = ω^β`, `φ_1(β) = ψ(β)` for a `φ_0`-only `β < ε₀`, and
  `φ_k(n) = ψ(Ω^{k-1}·(n+1))` for finite `k ≥ 2`. The inverse accepts sums of
  `ω^γ` and `ψ(β)` with `β,γ < ε₀`, plus the uniform finite `Ω`-power arguments
  of `ψ`; bare `Ω`, `Ω^n`, and mixed or transfinite `Ω`-power arguments are
  outside this bridge and report `bridge/out-of-domain`.

Syntax: `ω^α` or `omega^α`, `Ω` or `Omega`, `Ω^n` with finite `n`, `ψ(α)` or
`psi(α)`, decimal finite terms and sums with `+`. Examples: `ψ(0)` (ε₀),
`ψ(Ω)` (ζ₀), `ψ(Ω+1)`, `Ω^2`, `ω^(Ω+1)` (Ω·ω), `ψ(ω^(Ω+1))`.

Definition source:
<https://neugierde.github.io/cantors-attic/Madore%27s_%CF%88_function>.
The term, order, fundamental-sequence and ordinal-value fragment is frozen in
this build; the `Ω^β·γ` coefficient clause and bridges are separate rule
versions.

### `hydra` version 1 (Kirby–Paris hydras below ε₀)

- Domain: finite ordered rooted trees written with parentheses. `()` is the
  bare root and `(F)` is a root whose child forest is `F`, a concatenation of
  trees. The ordinal assignment is `o(node) = Σ_{c ∈ children} ω^{o(c)}`, so
  every hydra denotes an ordinal below ε₀.
- Native comparison kind: `ordinal-order`.
- Canonical form: two trees can share an ordinal (`1 + ω = ω`), so a parsed
  term is rewritten to the unique tree produced by the inverse of its Cantor
  normal form. `(()(()))` therefore normalizes to `((()))`, while the reversed
  order `((())())` is the successor `ω + 1` and stays distinct.
- Ordinal value: exact under `hydra/ordinal-value@1`; rank reports the Cantor
  normal form value.
- Fundamental sequences: the ordinal value is expanded by
  `cnf/fundamental-sequence@1` and the result is converted back to the
  canonical tree, giving a cofinal ω-sequence of the same ordinal. Zero and
  successor hydras report `rule/not-applicable`.
- Derivation: `hydra/step@1` chops the rightmost head. When its parent is not
  the root, the parent subtree after removal is copied the requested number of
  times and inserted immediately after the parent. The literal tree is
  preserved across steps and the ordinal value strictly decreases. The chop is
  not an ω-indexed fundamental sequence, so it is exposed as `step`, not `fs`.
  The bounded battle trace applies step `n` with `n` copies and stops at the
  bare root or at the requested step limit.
- Rules: `hydra/syntax@1`, `hydra/order@1`,
  `hydra/fundamental-sequence@1`, `hydra/ordinal-value@1`,
  `hydra/normalize@1`, `hydra/step@1`. The `hydra-to-cnf` and `cnf-to-hydra`
  bridges are total on the ordinals below ε₀, so hydras compare with every
  other ordinal system.

Syntax: concatenated parenthesized trees under one root. Examples: `()` (0),
`(())` (1), `(()()())` (3), `((()))` (ω), `((()()))` (ω²), `(((())))` (ω^ω),
`(((()))(()))` (ω^ω + ω).

Definition source:
<https://wiki.googology.top/index.php/Kirby-Paris_Hydra>.

### `goodstein` version 1 (hereditary base representations below ε₀)

- Domain: `g[b](E)` where `2 ≤ b ≤ 1000000` and `E` is a Cantor normal form
  whose coefficients are all below `b`. Reading `ω` as `b` evaluates `E` to the
  natural number written in hereditary base `b`; because every digit is below
  the base, the written representation is unique.
- Native comparison kind: `ordinal-order`. Two terms compare by the rank `E`,
  not by the evaluated natural number, so `g[3](ω)` and `g[2](ω + 1)` are
  ordered `ω < ω + 1`.
- Ordinal value: exact under `goodstein/ordinal-value@1`; rank reports `E`.
- Derivation: `goodstein/step@1` bumps the base to `b + 1`, evaluates `E` at
  the new base, subtracts one, and rewrites the result in hereditary base
  `b + 1`. The rank of the next term is strictly below the rank of the current
  term, which is the standard termination measure. The step is not an
  ω-indexed fundamental sequence, so `fs` reports `rule/not-applicable`. The
  bounded Goodstein sequence applies the step until the term denotes zero or
  the requested step limit is reached.
- Rules: `goodstein/syntax@1`, `goodstein/order@1`,
  `goodstein/ordinal-value@1`, `goodstein/normalize@1`,
  `goodstein/step@1`. The `goodstein-to-cnf` and `cnf-to-goodstein` bridges are
  total on the ordinals below ε₀, choosing the least base above every
  coefficient in the inverse direction.

Syntax examples: `g[4](3)` (rank 3), `g[3](ω)` (rank ω), `g[2](ω + 1)`
(rank ω + 1), `g[2](ω^ω + ω + 1)` (rank ω^ω + ω + 1; it evaluates to 7).
`g[2](2)` is rejected because the digit `2` is not below base `2`; its
hereditary spelling is `g[2](ω)`.

Definition source:
<https://en.wikipedia.org/wiki/Goodstein%27s_theorem>.

### `bms` version 1 (BM4 height-one standard forms)

- Domain: Bashicu Matrix System, fourth version (BM4), height-one standard
  forms. A height-one matrix starts with column 0 and each following entry is at
  most one greater than its predecessor. This is the Primitive Sequence
  subdomain used by this build.
- Native comparison kind: `ordinal-order` within the declared BM4 notation order.
  It is a notation order, not a claim of ordinal equality or of an imported
  well-order proof.
- Fundamental sequence: yes, for matrices whose last column has a 0-parent.
- Ordinal value: exact on zero-row matrices (the column count) and on canonical
  height-one Primitive Sequence forms, which convert to Cantor normal form
  below ε₀. A non-canonical sequence such as `(0)(0)(1)` is rejected instead of
  collapsed onto its canonical form.
- Rules: `bms/syntax@1`, `bms/order@1`, `bms/ordinal-value@1`,
  `bms/ordinal-value@2`, `bms/fundamental-sequence@1`, `bms/normalize@1`.

The height-one ordinal assignment is the PrSS isomorphism: each column is an
omega at the nesting depth of its value, and columns of equal depth form a sum
unless a lower column separates them. Canonicalization and the ordinal program
follow Fish's primitive-sequence analyzer,
<https://github.com/kyodaisuu/primseq>; the height-one expansion is Definition
1.1 of <https://arxiv.org/abs/2307.04606>.

The implementation follows Definition 1.1 of the BM4 formalization:

1. Columns are equal-length natural-number sequences.
2. All-zero bottom rows are removed.
3. Comparison is lexicographic with columns compared lexicographically.
4. Expansion finds the 0-parent of the last column, splits the matrix into a
   good part and a bad part, and appends `index + 1` copies of the bad part.
   The good part is every column before the parent; the bad part starts at the
   parent and ends at the column before the last. The last column itself is the
   boundary, not part of the copied bad part. Height-one matrices have no
   ascending rows above row zero.

After all-zero bottom rows are removed, columns with more than one entry, a
first column other than 0, or an adjacent jump greater than one are rejected as
`bms/out-of-domain`; they are not approximated by a standard height-one term.
A syntactically standard sequence that is not in canonical Primitive Sequence
form, such as `(0)(0)(1)`, is also rejected with its canonical form named in the
message; it is not silently rewritten.

### `pss` version 1 (reduced two-row pair sequences)

- Domain: pair sequences, i.e. non-empty lists of columns `(a,b)` of natural
  numbers, restricted to the reduced fragment `RTPS` of the cited
  formalization: condition (A) requires every column with a row parent to be
  the parent entry plus one, and condition (B) requires every column without a
  row-0 parent to have equal entries. Terms outside `RTPS` are rejected as
  `pss/out-of-domain`; they are not rewritten.
- Native comparison kind: `notation-order`, the declared lexicographic order
  (columns lexicographically, then length). It is not registered as an ordinal
  order and no ordinal value is registered for this fragment, so `rank` reports
  `rule/unavailable` and cross-system comparison stays undecided.
- Fundamental sequence: the recursive rule of section 5.3. A one-column term
  has no proper sequence. If the last column is `(0,0)`, the predecessor drops
  it. Otherwise let `i1` be the highest row whose last entry is positive. The
  row-0 parent is the rightmost earlier strictly smaller entry; the row-1
  parent is the rightmost earlier smaller row-1 entry that is `≤_M`-related to
  the last column in row 0. With no parent, the predecessor drops the last
  column. With parent `j0`, the good part is every column before `j0`, the bad
  part is `j0` through the column before the last, `δ_i` is the last minus the
  parent entry for `i < i1` and zero otherwise, and `index + 1` copies of the
  bad part, shifted by `k·δ`, are appended.
- Rules: `pss/syntax@1`, `pss/order@1`, `pss/fundamental-sequence@1`,
  `pss/normalize@1`.
- Structural maps: the rewrite crate implements the section 6.2-6.4 definitions
  `Pred`, `Derp`, `IncrFirst`, `P`, `IdxSum`, `TrMax`, `Br`, `FirstNodes` and
  `Joints`, together with the section 6.3 admissibility map, in the
  `pss_structure` module. They are structural maps over pair sequences and do
  not assign ordinals. Exhaustive small-term tests cover the stated
  decomposition, trunk and branch invariants.
- Reduction: the section 6.5 map `Red` is implemented in the `pss_reduce`
  module. It is total on non-empty pair sequences, preserves length and
  zero-ness, commutes with `Pred`, is `IncrFirst`-invariant, and its fixed
  points are exactly the reduced terms. Its output agrees with the reference
  implementation published with the paper on all 7380 terms of length at most
  four with entries at most two. The source additionally claims `Red` is
  idempotent with image `RTPS` for every term of `TPS`; the literal recursion
  does not satisfy those claims on degenerate non-standard terms. For example
  `Red((0,0)(0,2))` is `(0,0)(2,2)`, which is not reduced, and a second
  application gives `(0,0)(1,1)`. The implementation follows the stated
  recursion and documents this limitation.
- Translation: `Trans` and `Mark` of section 7.3 map a pair sequence into a
  Buchholz term. Non-reduced terms use clause 5, which applies `Red` until the
  reduced fragment is reached. Because the source idempotence claim fails on
  degenerate terms, a non-reduced fixed point or a run beyond the guard is
  reported as `bridge/out-of-domain` instead of being approximated. The image is
  accepted only when it satisfies the Buchholz standard-form condition. The
  registered bridge is `pss-to-bocf@1`.
  For example `(0,0)(1,0)` maps to `ψ_0(1)` (ω), `(0,0)(1,0)(1,0)` to `ψ_0(2)`
  (ω²), and `(0,0)(1,1)` to `ψ_0(ψ_1(0))` (ε₀). The source proves that the image
  is a Buchholz term and that fundamental sequences descend, but not that the
  native lexicographic order on the wider reduced fragment is reflected by the
  image order. The bridge is therefore a translation for `conv` only;
  `compare`, `rank` and the derivation layer do not use it. A
  recursive `P` component that is not reduced, or an image outside the standard
  fragment, reports `bridge/out-of-domain`. An exhaustive small-term test also
  checks that every supported fundamental step maps to a strictly smaller
  Buchholz term; children outside the standard image remain explicit
  out-of-domain cases.

Syntax examples: `(0,0)` (zero term), `(0,0)(1,1)`, `(0,0)(1,0)(2,0)`.
`(0,0)(2,0)` and `(0,0)(0,1)` are rejected because they violate the reduced
conditions.

Definition source: the local formalization "ペア数列の停止性" (2024),
sections 5.1–5.3 and 6.6.

## Derivation layer: fast-growing, Hardy and slow-growing hierarchies

`fgh/definition@1`, `hardy/definition@1` and `sgh/definition@1` are derivation
rules, not notation rules. They consume standard CNF terms below ε₀, standard
Buchholz terms, standard Madore ψ terms or binary Veblen terms and share the
limit rule

- `F_λ(n) = F_{λ[n]}(n)`, `H_λ(n) = H_{λ[n]}(n)` and `G_λ(n) = G_{λ[n]}(n)`,
  where `λ[n]` is the term's own CNF, Buchholz, Madore or Veblen expansion at
  observation index `n`. The notation layers use their own observation
  conventions; for
  example CNF `ω` expands to `1` at index 0, while Buchholz `ψ_0(1)` expands to
  `0` at index 0. The engine prefers a CNF image whenever one exists, so
  existing values below ε₀ keep the CNF convention.

They differ on zero and successors:

- fast-growing: `F_0(n) = n + 1`, `F_{α+1}(n) = F_α^{n+1}(n)`;
- Hardy: `H_0(n) = n`, `H_{α+1}(n) = H_α(n + 1)`;
- slow-growing: `G_0(n) = 0`, `G_{α+1}(n) = G_α(n) + 1`.

A term in another system is first converted through registered order-preserving
bridges to CNF when possible, then to Buchholz, then to Madore, and finally uses
the Veblen backend directly. `pss` has a
translation
into Buchholz terms but no order-preservation claim, so it does not supply an
ordinal input to this layer; the operation reports `bridge/out-of-domain`
instead of a guessed value. Values are `u64`:
`growth/value-overflow`, `growth/too-deep` and
`growth/no-fundamental-sequence` are explicit outcomes, and an exhausted work
budget reports `budget-exhausted`. An uncountable limit such as `ψ_1(0)` in
Buchholz or `Ω` in Madore has no countable fundamental sequence and reports the
last code.
Evaluating one index is not a `growth-strength` comparison; that kind remains
unavailable.

## Bridges

| Bridge | Domain | Preserves |
| --- | --- | --- |
| `bridge/nat-to-cnf@1` | Non-negative finite integers that fit the Cantor coefficient. | Finite ordinal value and order. |
| `bridge/cnf-to-nat@1` | CNF terms with no omega power of positive exponent. | Finite ordinal value and order. |
| `bridge/cnf-to-veblen@1` | CNF terms below ε₀. | Ordinal value and order. |
| `bridge/veblen-to-cnf@1` | Veblen terms whose principal indices are all zero. | Ordinal value and order. |
| `bridge/cnf-to-bocf@1` | Turns `ω^α` into `ψ_0(α)` below ε₀. | Ordinal value and order. |
| `bridge/bocf-to-cnf@1` | Buchholz terms using only `ψ_0`. | Ordinal value and order. |
| `bridge/cnf-to-mocf@1` | CNF terms below ε₀; each `ω^α` is already the Madore principal `ω^α`. | Ordinal value and order. |
| `bridge/mocf-to-cnf@1` | Madore terms whose principals are all `ω^β`, with no `Ω`, `Ω^n` or `ψ` at any depth. | Ordinal value and order. |
| `bridge/hydra-to-cnf@1` | Kirby–Paris hydras below ε₀. | Ordinal value and order. |
| `bridge/cnf-to-hydra@1` | CNF terms below ε₀; each `ω^β·c` becomes `c` child subtrees of ordinal `β`. | Ordinal value and order. |
| `bridge/goodstein-to-cnf@1` | Hereditary base representations below ε₀. | Ordinal rank and order. |
| `bridge/cnf-to-goodstein@1` | CNF terms whose maximum coefficient fits the base limit; the least admissible base is chosen. | Ordinal value and order. |
| `bridge/veblen-to-mocf@1` | Finite Veblen index; indices 0 and 1 accept a `φ_0`-only argument below ε₀, indices `k ≥ 2` a finite argument. | Ordinal value and order on that fragment. |
| `bridge/mocf-to-veblen@1` | Sums of `ψ(β)` and `ω^γ` with `β,γ < ε₀`; `ψ` also accepts uniform finite Ω-power sums. Excludes bare `Ω`, `Ω^n` and mixed arguments. | Ordinal value and order on that fragment. |
| `bridge/veblen-to-bocf@1` | Finite Veblen index; indices 0 and 1 accept a `φ_0`-only second argument, higher indices a finite one. | Ordinal value and order on that fragment. |
| `bridge/bocf-to-veblen@1` | `ψ_0` principals whose argument is elementary, all-`ψ_1` with elementary arguments, or a uniform finite Ω-power sum. | Ordinal value and order on that fragment. |
| `bridge/nat-to-bms@1` | Non-negative finite integers up to 100000, written as empty columns. | Finite ordinal value and order. |
| `bridge/bms-to-nat@1` | Zero-row matrices whose columns are all empty. | Finite ordinal value and order. |
| `bridge/bms-to-cnf@1` | Canonical height-one Primitive Sequence forms. | Ordinal value and order below ε₀. |

A comparison between different systems uses registered bridges only. The engine
tries shortest simple paths (for example `nat -> cnf -> bocf`) and reports the
bridge chain; `bridge` stays present for a single edge and `bridges` lists the
whole chain. Every edge must accept the value: if a path exists but no edge
applies, the result is `undecided` with `bridge/out-of-domain`; if no path
exists, it is `undecided` with `bridge/unregistered`. Out-of-domain input is
rejected rather than coerced.

## Comparison kinds

| Kind | Meaning | Who can decide it |
| --- | --- | --- |
| `finite-size` | Size of a finite integer. | `nat` alone. |
| `ordinal-order` | Order of ordinal terms. | `cnf`, `bms`, `veblen`, `bocf`, `mocf`, `hydra`, `goodstein`, and bridged pairs. |
| `notation-order` | Order of written notation without an ordinal interpretation. | `pss` alone. |
| `growth-strength` | Strength of a function-growth assignment. | No rule in this build. |

Requesting a kind a system does not have is an error
(`compare/kind-not-supported`). Requesting growth strength is an `undecided`
report, not a made-up bound.

## Sampling indices

Fundamental-sequence indices are non-negative `bigint` values and are
zero-based: index `0` is the first sample. A table that starts at `1` is an
index-origin presentation of the same rule, not a second rule. `sample()` keeps
the actual index, so a comparison of tables can show the shift directly.

## TeX and sample records

TeX does not add rules either. `toTex()` renders the parsed structure under the
same system rules; the fragment has no `$...$` or `\[...\]`, and the host chooses
KaTeX or MathJax. CNF powers, BMS matrices and finite integers each have one
renderer.

A `sample({ take })` record keeps:

- the original term and its pinned `ruleset`;
- the actual `bigint` index of every sample;
- the rule id that produced it;
- the truncation state, with a `stop` code and message when a rule or the budget
  stopped the run;
- for `bms`, the parent column, good part, bad part, copy count and added
  columns.

`take(n)` remains the plain-array shortcut and throws on a stop. A figure
consumes either form and never re-runs the expansion.

Community examples keep one executable script and one independent expected JSON
under `projects/googology.ts/packages/googology/examples/`. `gog example <id> --out <dir>` writes
the same `result.json`, `formula.tex` and SVGs that the homepage publishes.

## Figures

Figures do not add rules. They expose facts the engine already decided:

- A mountain figure for `bms` uses the height-one parent relation from
  `bms/fundamental-sequence@1`. Vertical position is the single column entry,
  not an ordinal rank or a growth-strength claim.
- An expansion figure uses `cnf/fundamental-sequence@1` or
  `bms/fundamental-sequence@1`. Either every child samples the same term, or
  each result becomes the next input. Missing rules and exhausted budgets are
  drawn as stop nodes, never as invented edges. A range cut by the figure limit
  is marked on the canvas as truncated.
- A comparison or ranking figure waits for `cmp` and `rank` capabilities. It
  must show the rule and each bound that is actually available, and must not
  draw a partial order as a total ranking.

The Rust core owns the levels, parent references, expansion records, rules and
source references. The project-local adapter maps those facts to stable node,
edge, label and highlight ids. Boost Plotter supplies primitives and SVG output;
it holds no notation knowledge. Animation is not part of this first figure
gate.

## External research claims

These are not engine rules and are not release criteria:

- Literature discusses the order type of the Primitive Sequence subdomain and of
  stronger matrix systems. This build implements the stated BM4 height-one
  syntax, order and expansion; it does not import a well-order proof into the
  build or release chain.
- Claims identifying a matrix system with a strong arithmetic or type system
  require independent verification. They are not product functionality and are
  not a default premise of `cmp`, `rank` or `fs`.
- An implementation retraction, a page warning or a blocked reproduction is not
  a mathematical counterexample. These are tracked separately in
  `documentation/research.md`.
- Lean development and termination proofs are outside build, run and release.
