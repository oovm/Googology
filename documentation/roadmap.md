# Delivery gates

## Gate 1 · first version usable — DONE

Acceptance surface:

- Finite integers and CNF below ε₀ are the baseline.
- BM4 height-one is the second ordinal route, with an explicit version and
  subdomain.
- Within-system comparison and fundamental sequences have independent expected
  samples.
- Budget exhaustion exits with code 3 and its own report.
- Inapplicable rules report `not-applicable`; no rule reports `undecided`.
- A built CLI reproduces the homepage examples.

## Gate 2 · cross-system usable — DONE

Acceptance surface:

- `bridge/nat-to-cnf@1` and `bridge/cnf-to-nat@1` with declared domains and
  preserved relation.
- `bridge/nat-to-bms@1` and `bridge/bms-to-nat@1` on the zero-row finite
  fragment.
- `bridge/bms-to-cnf@1` on canonical height-one primitive sequences, so the
  PrSS fragment compares with CNF, Veblen and BOCF through the ordinal bridge.
- `bridge/cnf-to-veblen@1`, `bridge/veblen-to-cnf@1`, `bridge/cnf-to-bocf@1`,
  `bridge/bocf-to-cnf@1`, `bridge/cnf-to-mocf@1`, `bridge/mocf-to-cnf@1`,
  `bridge/veblen-to-bocf@1`, `bridge/bocf-to-veblen@1`,
  `bridge/veblen-to-mocf@1` and `bridge/mocf-to-veblen@1`, so every unordered
  pair among the six earlier systems has an executable path. The Madore pair
  also reaches `φ_1` and finite higher-index Veblen fixed points directly,
  rather than only through the below-`ε₀` CNF path.
- `bridge/cnf-to-hydra@1`, `bridge/hydra-to-cnf@1`,
  `bridge/cnf-to-goodstein@1` and `bridge/goodstein-to-cnf@1`, so `hydra` and
  `goodstein` join the same matrix without changing an earlier rule. The
  translation-only `bridge/pss-to-bocf@1` is listed separately because it makes
  no order-preservation claim.
- Cross-system `cmp` and `conv`, including multi-edge paths with the full
  bridge chain in the report.
- Out-of-domain rejection (`bridge/out-of-domain`).
- Undecided reporting for unbridged pairs (`bridge/unregistered`); with every
  system pair connected, inapplicable paths now report
  `bridge/out-of-domain`.
- Independent samples: a shared finite value decides all sixty-four ordered
  pairs among the eight systems (`nat`, `cnf`, `bms`, `veblen`, `bocf`, `mocf`,
  `hydra`, `goodstein`), a shared `ω^ω` value decides all forty-nine ordered
  pairs among the seven ordinal systems, growth strength stays undecided for
  every pair, and three out-of-domain fragments are pinned in
  `projects/googology.rs/crates/googology/tests/engine.rs`.

The full scope is published under "Cross-system coverage" in `support.md`.

## Gate 3 · extension usable — DONE

Acceptance surface:

- New systems arrive only with versioned rules and reference samples.
- A new system supplies its own rules, capability declaration and necessary
  bridges.
- Existing systems need no rewrite.
- The homepage separates implemented rules from external research claims.

First extension delivered: `hydra`, the Kirby–Paris hydra system below ε₀. It
owns `hydra/syntax@1`, `hydra/order@1`, `hydra/fundamental-sequence@1`,
`hydra/ordinal-value@1`, `hydra/normalize@1` and the deterministic
`hydra/step@1`, declares its capability row and bridges to CNF through
`hydra-to-cnf@1` and `cnf-to-hydra@1`, so its ordered pairs with all six earlier
systems are decided without changing their rules.

Second extension delivered: `goodstein`, hereditary base representations below
ε₀. It owns `goodstein/syntax@1`, `goodstein/order@1`,
`goodstein/ordinal-value@1`, `goodstein/normalize@1` and the deterministic
`goodstein/step@1`, bridges to CNF both ways and therefore compares with every
earlier system. Its step is exposed as a derivation, not as a fundamental
sequence.

Third extension delivered: `pss`, reduced two-row pair sequences. It owns
`pss/syntax@1`, `pss/order@1`, `pss/fundamental-sequence@1` and
`pss/normalize@1` and declares its capability row. The section 6.5 reduction
map `Red` is implemented in `pss_reduce`. `pss_trans.rs` implements `Trans` and
`Mark` from section 7.3, including clause 5 for non-reduced terms, which applies
`Red` until the reduced fragment is reached with a guard, registered as
`pss-to-bocf@1`. The bridge is conversion-only: no order-preservation claim is
made for the wider reduced fragment, so `compare` and the derivation layer
report `bridge/out-of-domain`. No ordinal value is registered; an
order-preserving fragment remains the open part.

Derivation layer delivered: `fgh@1`, `hardy@1` and `sgh@1` evaluate the
fast-growing, Hardy and slow-growing hierarchies at a finite index. They prefer
the CNF image below ε₀ and otherwise run on Buchholz, Madore or direct Veblen
terms, so every bridged system reaches the layer on its order-preserving domain.
They are layers over the notation systems, not new notations, report uncountable
limits without a countable fundamental sequence, and do not decide
growth-strength comparisons.

The homepage check is satisfied. `Support` publishes the nine systems, the
operation matrix, the 21 bridges and all 69 implemented rule ids, and keeps
external research claims in a separate section. The three extensions need no
change to the earlier systems, and each supplies its own capability row and
bridges.

Candidate systems such as Y sequences are not shipped. The BM4 height-one
subdomain, the Kirby–Paris hydra and the Goodstein hereditary notation are the
three independent ordinal routes in this build.

## Non-goals

- No GUI or interactive workbench.
- No Lean, well-order proof or termination proof in build, run or release.
- No growth-strength conclusion from finite observation.
- No claim that a finite observation proves a notation system is well-ordered or
  terminating.
