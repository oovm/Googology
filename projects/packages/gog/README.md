# @sxo/googology

`@sxo/googology` is the TypeScript SDK of OpenGoogology. It compares finite
integers, Cantor normal forms below epsilon-zero and BM4 height-one standard
forms, derives exact ranks where a rule exists, and observes fundamental
sequences on demand. The same package ships the `gog` command.

Every mathematical rule lives in `gog-core`; the TypeScript layer shapes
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
import { Googology } from '@sxo/googology';

const gog = new Googology();
const a = await gog.parse('ω^2 + 3', { system: 'cnf' });
const b = await gog.parse('ω^3', { system: 'cnf' });

const result = await gog.compare(a, b);
if (result.status === 'decided') {
    console.log(result.order); // 'less'
}

for await (const { index, term } of gog.fundamentalSequence(b, { take: 3 })) {
    console.log(index, term.text);
}
```

`parse` returns an immutable `Term` with `system`, `ruleset` (`system@version`)
and normalized `text`. Persist those three fields; re-parse with the same
ruleset when loading. Text input always names its system, so one string never
acquires two meanings silently.

The first stable path is `parse → compare → fundamentalSequence`. The
`fundamentalTerm`, `rank` and `convert` operations are available where this
build has independent samples and rules for them.

Results keep normal mathematical unknowns in the return value
(`decided`, `undetermined`, `budget_exhausted`). Operation failures throw
`GoogologyError` with a stable `code` and structured `params`; neither the SDK
nor the CLI parses an error message.

## Commands

```sh
gog cmp nat:5 nat:100
gog cmp cnf:"ω^2" cnf:"ω*3 + 50"
gog fs cnf:"ω^2" --index 2
gog fs bms:"(0)(1)(2)" --index 2 --steps 3
gog rank cnf:"ω^2 + 1" --kind ordinal
gog conv nat:42 --to cnf
gog systems
gog rules
```

A bare term needs `--system <id>`; `system:term` is explicit.

`fundamentalSequence` is a bounded, on-demand observation stream. An
inapplicable rule and budget exhaustion throw typed errors; the stream never
ends silently as if it were complete. Stopping early stops the work.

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
