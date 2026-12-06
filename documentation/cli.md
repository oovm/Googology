# CLI contract

`gog` is built by WAE and calls the native addon. It owns only argument parsing,
display text and exit codes.

## Operands

A term is written as `system:term`:

```sh
gog cmp nat:5 nat:100
gog fs cnf:"ω^2" --index 2
gog fs veblen:"φ(1,0)" --index 1
gog fs bms:"(0)(1)(2)" --index 2
```

Alternatively, pass `--system <id>` and write bare terms:

```sh
gog cmp "5" "100" --system nat
gog fs "ω^2" --system cnf --index 2
```

A bare term without `--system` is an error (`input/system-required`).

## Commands

### `cmp <left> <right>`

Options: `--system`, `--kind`.

`--kind` is one of `finite-size`, `ordinal-order`, `growth-strength` or
`notation-order` (aliases `size`, `ordinal`, `growth`, `notation`,
`lexicographic`). If omitted, the system's native kind is used. `notation-order`
is defined only inside a notation system; `pss` uses it natively. A cross-system
comparison uses a registered bridge and reports `compared_in`, `bridge` and the
converted operand.

```sh
gog cmp cnf:"ω^2" cnf:"ω*3 + 50"
gog cmp nat:5 cnf:ω
gog cmp bms:"(0)(1)" cnf:"ω"
```

The third example is `undecided`: no bridge connects BM4 and CNF. It exits 1
and prints `current rules cannot decide`.

### `rank <term>`

Options: `--system`, `--kind`.

- `nat` with `finite-size`: exact size.
- `nat` with `ordinal-order`: exact finite ordinal.
- `cnf` with `ordinal-order`: exact ordinal value.
- `bms` with `ordinal-order`: exact for zero-row matrices and canonical
  height-one Primitive Sequence forms; non-canonical sequences are rejected with
  `bms/out-of-domain` rather than rewritten.
- any system with `growth-strength`: `undecided` (no growth rules).

`rank` is a CLI command over the native core. It is not part of the first
stable author API; `rank` and `convert` return to the SDK once each has an
independent sample and rule set.

An exact report has a value and its rule. An interval report would need a
separate justification for each bound; this build does not fabricate one.

### `fs <term>`

Options: `--system`, `--index <n>` (default 0), `--steps <k>` (default 1),
`--budget <n>` (default 8192).

One step:

```sh
gog fs cnf:"ω^2" --index 2
# ω^2[2] = ω·3
```

A bounded stream:

```sh
gog fs bms:"(0)(1)(2)" --index 0 --steps 3
# (0)(1)(2)[0] = (0)(1)
# (0)(1)(2)[1] = (0)(1)(1)
# (0)(1)(2)[2] = (0)(1)(1)(1)
```

Outcomes:

- `expanded`: exit 0.
- `not-applicable` (zero, successor, or no 0-parent): exit 1.
- `budget-exhausted`: exit 3.

### `conv <term> --to <system>`

Options: `--system`, `--to`.

- Same system: canonical normalization, labelled with the system's
  `normalize` rule.
- Different systems: a registered bridge.
- No bridge: `undecided`, exit 1.
- Outside the bridge domain: rejected, exit 2.

```sh
gog conv nat:42 --to cnf
gog conv cnf:"42" --to nat
gog conv bms:"(0)(1)" --to cnf   # undecided
```

### `draw <term>`

Options: `--system`, `--kind <mountain|expansion>`, `--mode
<fundamental-sequence|continuous>`, `--take <n>` (default 4), `--index <n>`
(default 0), `--budget <n>` (default 8192), `--out <path>`, `--json`.

- `mountain` requires `bms`. It draws the declared levels, the parent reference
  of every column and the last-column boundary. Other systems fail with
  `diagram/unsupported` and exit 2.
- `expansion` with `fundamental-sequence` samples the same `α` at indices
  `0..take-1`. Every edge is labelled with its index.
- `expansion` with `continuous` feeds each result into the next step at the
  requested `--index`.

The SDK equivalents are `mountain(matrix)`, `expansion(samples)` and
`reduction(trace)` from `@sxo/googology/diagram`. `expansion` accepts a
`sample({ take })` record or a plain `take(n)` array. The last two consume
records the caller already computed and never re-run an expansion. A not-applicable
rule or a budget exhaustion is drawn as an explicit stop node
and reported in `summary.stop`. A truncated range is marked on the figure and
reported in `summary.truncated`. A rendered figure exits 0 even when it
contains a stop marker, because the stop is data, not a CLI failure.

Without `--out`, the SVG is written to stdout. With `--out`, the SVG is written
to the file; `--json` prints the summary instead of the SVG.

```sh
gog draw bms:"(0)(1)(2)(1)" --kind mountain --out mountain.svg --json
gog draw cnf:"ω^2" --kind expansion --take 4 --out samples.svg
gog draw cnf:"ω^2" --kind expansion --mode continuous --take 4 --out chain.svg
```

### `example <id>`

Options: `--out <dir>`, `--json`.

The first release examples are `cnf-index-conventions` and `bms-single-step`.
Each one is backed by one script and one independent expectation under
`projects/googology.ts/packages/googology/examples/`. `--out` writes `result.json`, `formula.tex`
and every figure to the directory:

```sh
gog example cnf-index-conventions --json
gog example bms-single-step --out projects/googology.ts/sites/homepage/public/examples/bms-single-step
```

The SDK exposes the same TeX with `term.toTex()`, `sampling.toTex()` and
`reduction.toTex()`. The fragment has no `$...$` or `\[...\]`; KaTeX or MathJax
is the host's choice.

These two examples are SDK and rendering checks. They are not mathematical
research results.

### `research [id]`

Without an id, lists the research ledger. With an id, prints one record:
public sources, the claim under audit, whether this build can reproduce it, the
first recorded divergence (if any), open proof gaps and the checklist.
`--json` returns the same data. `--out <dir>` writes `record.json` and, when the
record has a copy model, a deterministic `figure.svg`.

```sh
gog research
gog research bms-three-row-lifting
gog research bms-three-row-lifting --out research/bms-three-row-lifting
gog research bms4-part6 --json
```

The generated figure is a schematic of a transcribed copy model. It is not a
rule-derived expansion figure and does not fill an unexported parent chain.

A record with no reproduced divergence has no `firstDivergence`. A blocked
record names its blocker; the three-row and four-row cases are blocked by
`bms/out-of-domain` because this build implements only BM4 height-one. See
`documentation/research.md` for the state vocabulary and workflow.

### `catalog [family|scheme]`

Lists notation families, or one family's schemes, or one scheme's version,
scope, capability layers, sources and related research records. `--json`
returns the same data.

```sh
gog catalog
gog catalog matrix
gog catalog bms
gog catalog bocf --json
```

A family groups notations but does not merge their semantics. A `planned`
layer means no executable rule exists yet; `evidence-gap` means the
computational layer may exist while the proof obligation is open. See
`documentation/catalog.md`.

### `support`

Prints the operation-level support matrix: parse, compare, expansion, trace,
figures, TeX and cross-notation conversion. It also prints each notation's
version, scope and source. `--json` returns the same data.

```sh
gog support
gog support --json
```

A `planned` cell means no executable rule exists yet. A `partial` cell names
its subdomain; for `bms` the current subdomain is height-one. See
`documentation/support.md` for the gate.

### `systems`, `rules`, `version`

`systems` prints the versioned capability matrix and bridges. `rules` prints each
rule id, domain and preserved relation. `version` prints the native binding
version.

## Output modes

Every command accepts `--json`, which prints the full report from the core.
With `fs --steps`, JSON mode prints one object when there is one report and an
array otherwise.

## Exit codes

| code | meaning |
| --- | --- |
| 0 | decided or observed |
| 1 | current rules cannot decide, or the rule is not applicable |
| 2 | invalid input, usage, or out-of-domain rejection |
| 3 | observation budget exhausted |

Framework-level command/option errors also exit 2.

## Localization

Error codes come from the Rust error variants. The CLI maps a code to a locale
key under `cli.error.*` and appends the technical detail from the core. The
mathematical message is not parsed for control flow.
