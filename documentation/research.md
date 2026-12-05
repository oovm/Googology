# Research ledger

The research ledger records public material that is being checked. It is not a
table of results. A record can cite a paper, a wiki page, a commit or a tool,
but it does not become a mathematical conclusion until the rule version, the
reproduction and the proof obligation are all accounted for.

Run `gog research` to list the records and `gog research <id>` to read one.
`--json` returns the same record as data. `--out <dir>` writes `record.json`
and, for a case with a copy model, a deterministic `figure.svg`:

## What a record contains

- `state`: what the source actually establishes;
- `claim`: the sentence under audit, with a source label;
- `reproduction`: whether this build can reproduce it, and the blocker if not;
- `firstDivergence`: the first recorded step where two runs or two rules differ;
- `whatItWouldRefute`: the specific sentence a witness would refute;
- `proofGaps`: the obligations that are still open;
- `checklist`: the steps needed before a verdict;
- `sources` and `notes`.

A record with no reproduced divergence leaves `firstDivergence` absent. A
missing cofinality proof is a proof gap, not a counterexample.

## States

| State | Meaning |
| --- | --- |
| `implementation-retracted` | A maintainer removed or replaced implementation support. This is not a mathematical refutation. |
| `implementation-divergence-unreproduced` | A patch or report names a difference, but the old and new outputs were not rerun under a pinned rule. |
| `community-claim-unverified` | A community source gives an ordinal expression or a correspondence, but this build has not independently checked it. |
| `source-marked-erroneous` | A source marks an analysis as containing errors, without naming the first wrong equation or a witness. |

## First records

| Id | Source subject | Current state |
| --- | --- | --- |
| `bms-three-row-lifting` | `(0)(1,1,1)(2,1)(1,1,1)` and the community `ψ((Ω_ω)²)` claim | Claim unverified; expansion blocked by the height-one engine. |
| `bms4-part6` | Four-row analysis from `(0)(1,1,1,1)` | Source marked erroneous; first wrong equation not found. |
| `bms4-part7` | Four-row analysis from `(0)(1,1,1,1)(2,2)` | Source marked erroneous; first wrong equation not found. |
| `bms4-retraction` | Cream-CN commit `32ec486` | Implementation support retracted; no minimal matrix found. |
| `yseq-parent-1212` | koteitan/yseq commit `463a124` on input `1,2,1,2` | Implementation difference named; runs not reproduced. |

```sh
gog research bms-three-row-lifting
gog research bms-three-row-lifting --out research/bms-three-row-lifting
```

The first figure is a schematic of the transcribed copy model, not a
rule-derived expansion figure. It shows the selected `(2,1,0)` column, the
`F(k) = (2 + k, 1 + k, 0)` copy family, the first constant-fold difference at
`k=1` on row 2, and the still-open ordinal question. It does not draw a parent
chain that this build cannot compute.

The three-row and four-row records cannot be expanded by this build. The `bms`
system implements only the BM4 height-one subdomain, so a matrix such as
`(0)(1,1,1)` is rejected as `bms/out-of-domain` before expansion. The copy
columns are transcribed from the public note and marked as such.

## Workflow

1. Pin the public source and the exact notation version.
2. Transcribe a reference expansion before changing the engine.
3. Export the matrix, parent edges, copied columns and each column change.
4. Record the first step where two runs or two rules differ.
5. Decide whether that step refutes a specific sentence or only exposes a
   missing proof.
6. Keep the verdict separate from implementation support.

## Boundaries

- A whole-system result does not give a fixed-height subdomain calibration.
- A finite expansion match does not prove cofinality or an exact ordinal.
- A tool output is not a criterion unless its domain and rule version match the
  case.
- BMZ is not in this ledger. Its definitions, revision order and retraction
  record have not been verified.
