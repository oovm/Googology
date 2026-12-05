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

### `bms` version 1 (BM4 height-one standard forms)

- Domain: Bashicu Matrix System, fourth version (BM4), height-one standard
  forms. A height-one matrix starts with column 0 and each following entry is at
  most one greater than its predecessor. This is the Primitive Sequence
  subdomain used by this build.
- Native comparison kind: `ordinal-order` within the declared BM4 notation order.
  It is a notation order, not a claim of ordinal equality or of an imported
  well-order proof.
- Fundamental sequence: yes, for matrices whose last column has a 0-parent.
- Ordinal value: unavailable in this build.
- Rules: `bms/syntax@1`, `bms/order@1`, `bms/fundamental-sequence@1`,
  `bms/normalize@1`.

The implementation follows Definition 1.1 of the BM4 formalization:

1. Columns are equal-length natural-number sequences.
2. All-zero bottom rows are removed.
3. Comparison is lexicographic with columns compared lexicographically.
4. Expansion finds the 0-parent of the last column, splits the matrix into a
   good part and a bad part, and appends `index + 1` copies of the bad part.
   Height-one matrices have no ascending rows above row zero.

After all-zero bottom rows are removed, columns with more than one entry, a
first column other than 0, or an adjacent jump greater than one are rejected as
`bms/out-of-domain`; they are not approximated by a standard height-one term.

## Bridges

| Bridge | Domain | Preserves |
| --- | --- | --- |
| `bridge/nat-to-cnf@1` | Non-negative finite integers that fit the Cantor coefficient. | Finite ordinal value and order. |
| `bridge/cnf-to-nat@1` | CNF terms with no omega power of positive exponent. | Finite ordinal value and order. |

A comparison between different systems uses a bridge only if one is registered.
If both directions exist, the engine tries the applicable one and reports which
bridge was used. Out-of-domain input is rejected rather than coerced.

## Comparison kinds

| Kind | Meaning | Who can decide it |
| --- | --- | --- |
| `finite-size` | Size of a finite integer. | `nat` alone. |
| `ordinal-order` | Order of ordinal terms. | `cnf`, `bms`, and bridged pairs. |
| `growth-strength` | Strength of a function-growth assignment. | No rule in this build. |

Requesting a kind a system does not have is an error
(`compare/kind-not-supported`). Requesting growth strength is an `undecided`
report, not a made-up bound.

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
- Lean development and termination proofs are outside build, run and release.
