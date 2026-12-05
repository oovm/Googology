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

## Gate 2 · cross-system usable — PARTIAL

Delivered:

- `bridge/nat-to-cnf@1` and `bridge/cnf-to-nat@1` with declared domains and
  preserved relation.
- `bridge/nat-to-bms@1` and `bridge/bms-to-nat@1` on the zero-row finite
  fragment.
- `bridge/bms-to-cnf@1` on canonical height-one primitive sequences, so the
  PrSS fragment compares with CNF, Veblen and BOCF through the ordinal bridge.
- Cross-system `cmp` and `conv` over that pair.
- Out-of-domain rejection (`bridge/out-of-domain`).
- Undecided reporting for unbridged pairs (`bridge/unregistered`); with every
  system pair connected, inapplicable paths now report
  `bridge/out-of-domain`.

Remaining:

- Publish the full cross-system support scope for additional pairs.
- Add independent samples for rule application, out-of-domain rejection and
  finite-observation insufficiency across every advertised pair.

## Gate 3 · extension usable — PENDING

Acceptance surface:

- New systems arrive only with versioned rules and reference samples.
- A new system supplies its own rules, capability declaration and necessary
  bridges.
- Existing systems need no rewrite.
- The homepage separates implemented rules from external research claims.

Candidate systems such as Y sequences are not shipped. The BM4 height-one
subdomain is the only second ordinal route in this build.

## Non-goals

- No GUI or interactive workbench.
- No Lean, well-order proof or termination proof in build, run or release.
- No growth-strength conclusion from finite observation.
- No claim that a finite observation proves a notation system is well-ordered or
  terminating.
