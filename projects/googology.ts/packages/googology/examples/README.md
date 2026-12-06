# SDK examples

Each directory entry is one executable script, one independent expectation and
one CLI reproduction command. The homepage publishes the TeX, SVG and
explanation from the same run. These cases check the SDK and rendering paths;
they are not research results.

The research ledger is separate. Run `gog research` and read
`documentation/research.md` for the claims under audit, blocked reproductions
and open proof obligations.

| Example | Question | Script | Expectation |
| --- | --- | --- | --- |
| `cnf-index-conventions` | The same `α[n]`: why do two tables differ by one term? | `cnf-index-conventions.ts` | `cnf-index-conventions.expected.json` |
| `bms-single-step` | Which columns does this BMS step copy? | `bms-single-step.ts` | `bms-single-step.expected.json` |

## Run

```sh
pnpm --filter @sxo/googology example:cnf
pnpm --filter @sxo/googology example:bms
```

The CLI reproduces the same facts and can write the publishable artifacts:

```sh
pnpm gog example cnf-index-conventions --json
pnpm gog example bms-single-step --out projects/googology.ts/sites/homepage/public/examples/bms-single-step
```

`--out` writes `result.json`, `formula.tex` and every figure (`mountain.svg`,
`expansion.svg`).

## Provenance policy

- A case is published only when its rule or reference is traceable. These two
  SDK checks cite `documentation/rules.md`; they do not settle a research claim.
- `cnf-index-conventions` compares index origins of the same registered rule. It
  does not claim that a second convention agrees beyond the shown rows.
- `bms-single-step` reads the parent, good part, bad part and added columns from
  the Rust rule record, not from a re-derived picture.
- The bridge and literature-reading cases are deferred until a registered rule
  and a checked source exist.
