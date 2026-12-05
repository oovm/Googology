# @wae/gog

`gog` is the command-line surface of OpenGoogology. It compares finite integers,
Cantor normal forms below epsilon-zero and BM4 height-one standard forms, derives
exact ranks where a rule exists, and observes fundamental sequences on demand.

The package is a thin Node-API client. Every mathematical rule lives in
`gog-core`; the TypeScript layer handles arguments, display text and exit codes.

## Install

```sh
pnpm add @wae/gog
```

The platform addon is an optional dependency. Without it, commands report
`native/unavailable` instead of pretending to compute.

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

## Exit codes

| code | meaning |
| --- | --- |
| 0 | decided or observed |
| 1 | current rules cannot decide, or the rule is not applicable |
| 2 | invalid input, usage, or out-of-domain rejection |
| 3 | observation budget exhausted |

## Contract

- Finite-integer size, ordinal-term order and function-growth strength are three
  different comparisons. `rank --kind growth` is undecided in this build because
  no growth rules are registered.
- A finite observation never claims that a notation is well-ordered or that a
  search terminates.
- A cross-system comparison is available only through a registered bridge with a
  declared domain and preserved relation.
- Every report names its rules and derivation steps.

See the repository documentation for the rule table and the gate roadmap.
