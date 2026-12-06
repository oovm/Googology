# Architecture

## Layers

| Layer | Responsibility |
| --- | --- |
| `googology.types` | Shared identifiers, budgets, diagnostics and reasoning records. No rules or dependencies on other Googology crates. |
| `googology.ordinal` | Finite integers, CNF, Veblen, Buchholz and Madore. Owns each notation's representation and rules. |
| `googology.rewrite` | BM4, PSS, Hydra and Goodstein. Hydra and Goodstein use the CNF rank representation from `googology.ordinal`. |
| `googology.bridge` | Declared conversions and their domains, including PSS Trans/Mark. Uses the concrete types from the notation crates. |
| `googology.growth` | Bounded FGH, Hardy and slow-growing evaluation over supported ordinal terms. Accepts a typed ordinal; bridge selection belongs to `googology.engine`. |
| `googology.presentation` | TeX and figures over notation data and recorded observations. This crate alone consumes Boost Plotter. |
| `googology.engine` | Dispatches operations by `SystemId`, selects registered bridges, composes capability and rule metadata, and owns the diagram entry points that fill in each system's registered version. |
| `googology` | Public Rust facade. Declares the public namespaces and re-exports the crates that own them. No dispatch, registry, default parameter or mathematical rule. |
| `gog-napi` | Value mapping only: JSON requests in, JSON reports out. Depends on the `googology` facade. No mathematical rule. |
| `gog-wasm` | Browser value mapping only: JSON requests in, JSON reports out for `wasm32`. Depends on the `googology` facade. No mathematical rule. |
| `@sxo/googology` | SDK and CLI: per-system term modules, argument shaping, display text, exit codes and the lazy observation stream. |
| `@sxo/googology-unknown-wasm32` | Private workspace facade over `gog-wasm`; initializes the browser module and parses JSON. Not part of the SDK and not published. |
| VMZ homepage | Static install, examples, support matrix and rule provenance. Its browser client consumes the WASM workspace package. |

System IDs are exact kebab-case on Rust, Node-API, WASM and CLI boundaries.
The current nine IDs are single words; `bms` denotes BM4.

`googology/src` contains only module declarations and `pub use`. Consumers
reach the implementation crates through `googology::types`,
`googology::ordinal`, `googology::rewrite`, `googology::bridge`,
`googology::growth`, `googology::presentation` and `googology::engine`.
Anything that needs a function body, an `impl`, a registry, a default policy or
a delegation belongs to the crate that owns the behavior, not to the facade.

## No universal AST

Each system owns its representation:

- `nat`: canonical decimal digits.
- `cnf`: descending `ω^exponent · coefficient` components, with recursive
  exponents below ε₀.
- `bms`: columns of equal height, restricted to BM4 height-one standard forms
  (0-prefixed, adjacent step at most +1).
- `veblen`: descending sums of `φ_index(argument)` principal terms. Fixed
  points such as `φ_0(φ_1(0))` collapse to `φ_1(0)` during normalization.
- `bocf`: descending sums of Buchholz `ψ_ν(argument)` principal terms with
  `ν ≤ ω`. Standard-form input must satisfy `argument ∈ C_ν(argument)`;
  non-standard input is rejected rather than folded into another term.
- `mocf`: descending sums of Madore principal terms `ω^β`, `Ω`, finite `Ω^n`
  and `ψ(β)` below `ε_{Ω+1}`. Standard-form input must satisfy `β < ω^β` and
  `β ∈ C(β)`; non-standard input is rejected rather than folded into another
  term.
- `hydra`: a rooted ordered tree of parenthesized nodes, canonicalized to the
  unique tree produced by the inverse of its Cantor normal form ordinal.
- `goodstein`: `g[b](E)` pairs a base with a hereditary exponent expression
  whose digits are below `b`; its ordinal rank is `E` and its step rule bumps
  the base and strictly decreases that rank.
- `pss`: non-empty lists of two-entry columns restricted to the reduced
  fragment. The term records columns only; comparison is lexicographic and the
  section 5.3 expansion is owned by the Rust module. `googology.bridge/src/pss_trans.rs` owns `Trans`
  and `Mark` from section 7.3, translating both reduced and non-reduced terms
  into Buchholz terms; the non-reduced clause applies `Red` with a guard and
  reports a fixed point as out of domain. No ordinal value or order-preserving
  comparison is registered, so the value enum stores the term rather than a
  rank.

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
fundamental-sequence call. `fundamentalSequence` subtracts the consumed units
and passes the remainder to the next expansion. `take(n)` requests a finite
array and `at(index)` takes one `bigint` index; both are separate from the
budget. Iteration is lazy, so stopping early stops the work.

Outcomes are distinct:

- `expanded`: the rule produced a smaller term;
- `not-applicable`: zero or a successor, or no 0-parent for a matrix;
- `budget-exhausted`: work ran out before a result;
- errors: malformed or out-of-domain input.

A budget is not a termination proof. Exhausting it is a normal outcome, not a
contradiction.

## Diagnostics

A capability error is a typed enum, not a code and a prose string. The enum
declares its stable prefix once; the `Diagnostic` derive produces the wire code
from each variant name and serializes the named fields as the parameter object:

```rust
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "bms")]
pub enum BmsParseError {
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    #[diagnostic(code = "unsupported-height")]
    UnsupportedHeight { actual: usize, supported: Vec<usize> },
    OutOfDomain { reason: BmsDomainReason },
}
```

The wire object is `{ "code": "bms/unsupported-height", "params": { "actual": 3, "supported": [1] } }`.
Node-API and WASM serialize the same `DiagnosticReport`; the TypeScript layer
switches on `code` and reads `params`, never on a display message. Localized
prose is selected by the CLI and the homepage locale catalogs. `absolute` keeps
a code shared across capabilities, such as `input/empty`, unprefixed.

`BmsParseError` no longer needs a transitional wrapper: every parse failure has
its own variant and code. `GogError` remains for capability paths that have not
migrated yet; a boundary enum may wrap one with `#[diagnostic(transparent)]`,
which delegates to its diagnostic instead of introducing a second hand-written
code table. New code must start from the typed variant.

## Bridges

A bridge is a separate module with:

- a stable id and version;
- a source and target system;
- a declared domain;
- the relation it preserves.

A bridge is used only when both directions of a comparison have no other route.
If a conversion is outside the bridge domain, the operation is rejected; it is
not replaced by a heuristic. A pair with no registered path at all reports
`bridge/unregistered`; every system pair in this build now has at least one
declared path, so an inapplicable path reports `bridge/out-of-domain` instead.

## Derivations

A derivation record is a list of `ReasoningStep` values. Each step carries the
rule id, a `kind` from a closed enum (`parse`, `normalize`, `compare`,
`bridge`, `convert`, `expand`, `evaluate`, `step`, `value`) and a structured
parameter object owned by that rule. Callers localize the kind and read fields
such as `from`, `index` and `to`; they never parse an English sentence.

```json
{
  "rule": "bms/fundamental-sequence@1",
  "kind": "expand",
  "params": { "parent": 0, "bad": 1, "copies": 2, "from": "(0)", "index": 3, "to": "(0)" }
}
```

Normal stops stay structured as well: budget exhaustion, bridge
out-of-domain and rule non-applicability each keep their own reason code
instead of being folded into an error string.

## Growth layer

`googology.growth/src/lib.rs` is a derivation layer over standard CNF, Buchholz,
Madore and Veblen terms. It owns `fgh/definition@1`, `hardy/definition@1` and
`sgh/definition@1` and uses the term's own fundamental-sequence expansion; it
adds no notation rule. `Engine::growth` prefers a CNF image below ε₀, then
tries order-preserving bridge paths to Buchholz and Madore, and finally falls
back to the direct Veblen expansion, then runs the bounded recursion. The SDK exposes `fgh`, `hardy` and `sgh`; the CLI exposes
`gog fgh`, `gog hardy` and `gog sgh`. Value overflow, recursion depth, missing
countable fundamental sequences and budget exhaustion are distinct outcomes;
the layer never truncates a value.

## Parsed terms

`cnf.parse`, `bms.parse`, `veblen.parse`, `bocf.parse`, `mocf.parse`, `hydra.parse`, `goodstein.parse`, `pss.parse` and `nat.parse` return an immutable, system-typed term
with `system`, `ruleset` and normalized `text`. The ruleset is written
`system@version`. Persist these three fields and re-parse under the same
ruleset when loading; no other field carries hidden state. `parse` accepts an
explicit `{ version }`; a mismatch is reported as `rule/unavailable` with
`params.expected` and `params.actual`.

Same-system methods are typed, so a `BmsTerm` cannot be passed to
`cnf.compare`. The generic `compare(a, b)` is the only cross-system entry, and
it decides only through a registered bridge.

## Reasoning records

Every report includes:

- `rules`: the rule references used, with version, domain and preserved relation;
- `reasoning`: ordered steps, returned only when the caller passes `details: true`;
- `reason`: present when the judgement is `undetermined` or `not-applicable`.

The CLI prints these records. The JSON mode exposes the same data.

## TeX and sample records

`term.toTex()` asks the Rust core for a mathematical fragment; the TypeScript
layer never re-parses or re-normalizes text to typeset it. CNF powers, BMS
matrices and finite integers each have one renderer. The fragment excludes
`$...$` and `\[...\]` so the host chooses KaTeX, MathJax or another renderer.

`fundamentalSequence().sample({ take })` returns a record, not a stream. Each
entry keeps the original term, the actual `bigint` index, the pinned ruleset and
the rule id; a BMS entry also keeps the parent, good part, bad part, copies and
added columns. A rule stop or budget stop is stored in `stop`, with
`truncated = true`; `take(n)` remains the plain-array shortcut. The diagram
layer accepts either form and never re-runs an expansion.

`ExpansionTrace.toTex()` and `Sampling.toTex()` align a derivation into one
multi-line fragment. A community example is one executable script, one
independent expected JSON and one `gog example` command; the homepage publishes
the TeX, figures and explanation from that same run.

## Notation catalog

`src/catalog.ts` is the family-level registry. It names families, schemes,
methods, structures and functions, pins each scheme's version and scope, and
records nine capability layers from syntax to export. `NotationCatalog.register`
validates duplicate ids. The catalog is descriptive: executable rules remain in
the Rust core, and a `planned` or `evidence-gap` layer is never promoted by a
display-only entry.

## Support matrix

`src/capabilities.ts` is the operation-level contract shared by the CLI and the
homepage. It lists parse, compare, expansion, trace, figures, TeX and conversion
for every notation, with a version and scope. A planned row has no executable
rule; a partial row names its subdomain. The matrix is descriptive, not a
substitute for rule-level tests.

## Research ledger

The research ledger is separate from the executable examples. Each record names
a public source, the claim under audit, whether this build can reproduce it, the
first recorded divergence, the proof gaps and a checklist. The CLI exposes it
through `gog research`; the record type lives in `src/research.ts`.

A blocked record is data, not a failed command: the three-row and four-row cases
are blocked by `bms/out-of-domain` because the engine implements only BM4
height-one. No record is promoted to a mathematical counterexample without a
reproduced witness or a specific refuted sentence. BMZ is outside the ledger
until its definitions and revision order are verified.

## Deliberate exclusions

- No GUI or interactive workbench.
- No Lean development or termination proof in the build, run or release chain.
- No automatic cross-system comparison from parsing or expansion.
- No growth-strength claim from finite observation.
