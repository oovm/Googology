# @sxo/googology

`@sxo/googology` is the TypeScript SDK of OpenGoogology. Importing a notation
system selects it; parsing returns a term whose operations are typed. The same
package ships the `gog` command.

Every mathematical rule lives in the Rust capability crates; the TypeScript layer shapes
arguments, maps statuses and owns display text. A report names the rules and
the derivation that produced it.

## Install

```sh
pnpm add @sxo/googology
```

The platform addon is an optional dependency. Without it, commands report
`native/unavailable` instead of pretending to compute.

## SDK

```ts
import { cnf, compare } from '@sxo/googology';

const a = cnf.parse('ω^2 + 3');
const b = cnf.parse('ω^3');

cnf.compare(a, b); // 'less'
compare(a, b); // decided ordinal order, or a typed undetermined result

const sequence = b.fundamentalSequence();
sequence.at(5n); // the sixth sample, indexed from 0n
sequence.take(4).map(String); // a normal array

const samples = sequence.sample({ take: 4 });
samples.entries.map(({ index, term }) => ({ index, tex: term.toTex() }));

b.toString(); // canonical text
b.toTex(); // TeX fragment, no `$...$`
b.toJSON(); // { system, ruleset, text }

for (const term of sequence) {
    console.log(term.toString());
    if (term.text.length > 8) {
        break; // later samples are not computed
    }
}
```

`sample` keeps the original term, actual `bigint` indices, rule version and
truncation state. A rule or budget stop is recorded in `stop` instead of ending
the record silently. `take(n)` remains the plain-array shortcut; `sample()` is
for sharing, diagrams and review.

`parse` is synchronous and throws a structured `GoogologyError` for invalid
input. `tryParse` returns `{ ok: true, value }` or `{ ok: false, error }` and is
meant for user input:

```ts
const parsed = cnf.tryParse(input);
if (parsed.ok) {
    console.log(parsed.value.text);
} else {
    console.log(parsed.error.code);
}
```

A term records `system`, `ruleset` (`system@version`) and normalized `text`, and
`toString()` returns that text. Persist these fields and re-parse under the same
ruleset when loading. Pass `{ version }` to `parse` to reproduce a version
explicitly; a mismatch is `rule/unavailable` with `params.expected` and
`params.actual`.

`cnf.compare(a, b)` is typed: a `BmsTerm` is rejected at compile time. The
generic `compare(a, b)` is the only cross-system entry. It decides only where a
registered bridge applies; otherwise it returns `undetermined`. Finite-integer
size, ordinal order and growth strength keep separate semantics.

Same-system order is a plain `'less' | 'equal' | 'greater'`. A missing rule or
an exhausted budget throws a typed error; a sequence never ends silently as if
it were complete.

## Diagrams

Figures live on a subpath and consume facts the caller already holds:

```ts
import { bms, cnf } from '@sxo/googology/notation';
import { abyss, mountain, expansion, reduction } from '@sxo/googology/diagram';

const matrix = bms.parse('(0)(1)(2)(1)');
const ridge = abyss(matrix);
const peak = mountain(matrix);
const samples = expansion(cnf.parse('ω^2').fundamentalSequence().sample({ take: 4 }));
const steps = reduction(cnf.parse('ω^2').reduction({ take: 4 }));

ridge.toSvg();
peak.toSvg();
samples.toSvg();
steps.toSvg();
```

`gog draw` defaults to `abyss`. Use `--kind mountain` for the original word at the bottom. `abyss(term, options)` and `mountain(term, options)` share cell addresses, colours, views and tracking. For ω-Y, `summary.abyss.lanes.rows` keeps `index` (DFS address) separate from `label` (for example `ω×2+1`).

`abyss` and `mountain` accept terms from `bms` (single or multi-row), `pss`, `prss`, `0-y`, `1-y` and `w-y`. Both directions use the same compact layout: numbers themselves are nodes, original column positions and depth rows are kept, and a vertical leg plus a diagonal leg connect a child to its parent. `abyss(term, { view, track })` switches the BMS/0-Y matrix/numbers readings in place or highlights a visible column's parent chain; on the other systems `view` is rejected. The drawing window is bounded (32 columns, 24 slices) and reports both true totals and `truncated`, marking a cutoff as a display window rather than the real end. `expansion` accepts a sample record or a plain array and draws supplied samples with their original indices, including wide or non-contiguous ones; `reduction` draws recorded steps and stop markers; `block(system, input, record)` draws a supplied block-expansion record without re-running it in three aligned rows (input, copy, output), marking changed/removed input columns and non-zero delta at the affected copy cells, and never calls a nonzero delta verbatim. None of them re-runs an expansion, so a script can filter, check or save the records first. Each figure exposes `toSvg()` and a readable `summary` with the ruleset, drawn range, stop and truncation state. A computation stop (`not-applicable`, `budget-exhausted`, `cancelled` or `resource-limit`) keeps `truncated` false and uses its own stop code; if display clipping happens too, the computation stop and its code are preserved and the clipping note is appended. SVG output still goes through Boost Plotter; its scene types are not public.

`ExpansionTrace.toTex()` and `Sampling.toTex()` align a whole derivation into
one fragment. TeX is mathematical content only; KaTeX or MathJax is the host's
choice.

## SDK examples

The two executable examples check the SDK, TeX and figure paths. They are not
mathematical research results.

```sh
gog example cnf-index-conventions --json
gog example bms-single-step --out examples/bms-single-step
```

Each example has one script, one independent expectation and one reproduction
command under `examples/`. `--out` writes `result.json`, `formula.tex` and the
figures.

## Research ledger

```sh
gog research
gog research bms-three-row-lifting
gog research bms-three-row-lifting --out research/bms-three-row-lifting
gog research bms4-part6 --json
```

A record names its public source, the claim under audit, whether this build can
reproduce it, the first recorded divergence and the open proof gaps. A missing
cofinality proof stays a proof gap; it is not written as a counterexample.
`--out` writes `record.json` and, for a copy model, a deterministic
`figure.svg`. The three-row figure shows the transcribed column family
`(2,1,0) → (3,2,0) → (4,3,0)`, the first constant-fold difference at `k=1`,
and the open ordinal parameter; it is not an engine expansion.

The three-row and four-row records are currently blocked by
`bms/out-of-domain`, because this build implements only BM4 height-one. The
ledger also keeps implementation retractions separate from mathematical claims.
See `documentation/research.md` in the repository.

## Notation catalog

```sh
gog catalog
gog catalog matrix
gog catalog bms
gog catalog bocf --json
gog catalog mocf --json
```

The catalog groups modern Googology schemes by family and records nine
capability layers per scheme: syntax, construction/equality, comparison,
expansion/rewrite, termination/well-order evidence, ordinal interpretation,
conversion fidelity, diagrams and export. A family does not merge rule versions;
`planned` and `evidence-gap` are not silent support claims.

## Support matrix

```sh
gog support
gog support --json
```

The matrix lists `parse`, `compare`, expansion, trace, figures, `toTex()` and
conversion for every notation, with its version and scope. `bms` is BMS4 by
default and is currently partial at height-one. MOCF expands terms of
cofinality ω with the source fundamental-sequence rules 1–8, 10 and 11;
uncountable cofinality is not-applicable, and CNF bridges cover its pure `ω^β`
subdomain below ε₀. BM3.3, 0-Y and the later batches are
`planned` until their rules and source samples are pinned.
A parse-only or render-only notation is not counted as supporting expansion.

## Commands

```sh
gog cmp nat:5 nat:100
gog cmp cnf:"ω^2" cnf:"ω*3 + 50"
gog fs cnf:"ω^2" --index 2
gog fs bms:"(0)(1)(2)" --index 2 --steps 3
gog rank cnf:"ω^2 + 1" --kind ordinal
gog conv nat:42 --to cnf
gog draw bms:"(0)(1)(2)(1)" --kind abyss --out abyss.svg --json
gog example cnf-index-conventions
gog research
gog support
gog catalog
gog systems
gog rules
```

A bare term needs `--system <id>`; `system:term` is explicit.

## Exit codes

| code | meaning |
| --- | --- |
| 0 | decided or observed |
| 1 | current rules cannot decide, or the rule is not applicable |
| 2 | invalid input, usage, or out-of-domain rejection |
| 3 | observation budget exhausted |

## Contract

- Finite-integer size, ordinal-term order and function-growth strength are three
  different comparisons. `rank --kind growth` is undetermined in this build
  because no growth rules are registered.
- A finite observation never claims that a notation is well-ordered or that a
  search terminates.
- A cross-system comparison is available only through a registered bridge with a
  declared domain and preserved relation.
- `convert` only runs inside the declared domain of a registered rule; an
  approximation is never presented as an equivalence.

See the repository documentation for the rule table and the gate roadmap.
