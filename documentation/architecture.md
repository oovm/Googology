# Architecture

## Layers

| Layer | Responsibility |
| --- | --- |
| `gog-core` | Notation systems, normalization, fundamental sequences, budgets, bridges, reasoning records. |
| `gog-napi` | Value mapping only: JSON requests in, JSON reports out. No mathematical rule. |
| `@wae/gog` | Argument parsing, display text, exit codes and the `.next()` observation stream. |
| VMZ homepage | Static install, examples, support matrix and rule provenance. No engine. |

## No universal AST

Each system owns its representation:

- `nat`: canonical decimal digits.
- `cnf`: descending `ω^exponent · coefficient` components, with recursive
  exponents below ε₀.
- `bms`: columns of equal height, restricted to BM4 height-one standard forms
  (0-prefixed, adjacent step at most +1).

The engine keeps an enum of opaque system values only for dispatch. Parsing a
term never requires converting it into another system's syntax.

## System capability

A system declares:

- its version and domain;
- its native comparison kind;
- whether fundamental sequences are implemented;
- whether an exact ordinal value is available;
- the rules it owns.

Adding a system means adding its own representation, normalization, expansion
rules and capability declaration. Existing systems do not get rewritten.

## Budgets

A budget counts rule applications and produced columns. It is passed into one
fundamental-sequence call. The observation stream in TypeScript subtracts the
consumed units and passes the remainder to the next `.next()` call.

Outcomes are distinct:

- `expanded`: the rule produced a smaller term;
- `not-applicable`: zero or a successor, or no 0-parent for a matrix;
- `budget-exhausted`: work ran out before a result;
- errors: malformed or out-of-domain input.

A budget is not a termination proof. Exhausting it is a normal outcome, not a
contradiction.

## Bridges

A bridge is a separate module with:

- a stable id and version;
- a source and target system;
- a declared domain;
- the relation it preserves.

A bridge is used only when both directions of a comparison have no other route.
If a conversion is outside the bridge domain, the operation is rejected; it is
not replaced by a heuristic. Systems with no bridge report
`bridge/unregistered`.

## Reasoning records

Every report includes:

- `rules`: the rule references used, with version, domain and preserved relation;
- `reasoning`: ordered steps with a statement and optional detail;
- `reason`: present when the judgement is `undecided` or `not-applicable`.

The CLI prints these records. The JSON mode exposes the same data.

## Deliberate exclusions

- No GUI or interactive workbench.
- No Lean development or termination proof in the build, run or release chain.
- No automatic cross-system comparison from parsing or expansion.
- No growth-strength claim from finite observation.
