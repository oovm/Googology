# OpenGoogology

An extensible Googology toolbox for large-number and ordinal notations. A Rust
core owns notation systems, normalization, fundamental sequences, budgets and
reasoning records. `@sxo/googology` is the TypeScript SDK and ships the `gog`
CLI over that core. The product homepage is a static VMZ site; its browser
client uses `@sxo/googology-unknown-wasm32`, which wraps the same core for
`wasm32` and is published alongside the SDK.

**Status:** first version usable (Gate 1), with the first cross-system bridge
(`nat` ↔ `cnf`). No GUI. No Lean or termination proof in the build, run or
release chain.

## What works

- Finite integers (`nat`), Cantor normal form below ε₀ (`cnf`) and binary
  Veblen normal form below the small Veblen ordinal (`veblen`).
- Buchholz `ψ_ν` standard forms with `ν ≤ ω`, including `Ω_ω` (`bocf`): parse,
  compare, rank and the sourced six-rule fundamental sequences; `ψ_0`-only
  terms below ε₀ also convert to CNF.
- BM4 height-one standard forms (`bms`), the Primitive Sequence subdomain.
- Madore `ψ` normal forms below `ε_{Ω+1}` (`mocf`): parse, compare, rank and the
  sourced fundamental sequences for terms of cofinality ω; pure `ω^β` terms
  below ε₀ also convert to CNF.
- Kirby–Paris hydras below ε₀ (`hydra`): canonical parenthesized trees with
  exact ordinal comparison, cofinal fundamental sequences, total CNF bridges
  and recorded chop chains drawn with the step-chain figure mode.
- Goodstein hereditary base representations below ε₀ (`goodstein`): exact
  ordinal rank, total CNF bridges, a one-step derivation that strictly
  decreases the rank and recorded step-chain figures (no fundamental sequence).
- Reduced two-row pair sequences (`pss`): lexicographic comparison and the
  section 5.3 fundamental sequence, plus a `pss-to-bocf` translation by `Trans`
  and `Mark` on the fragment whose recursive components are reduced; no ordinal
  value is registered.
- 0-Y numeric words (`0-y`): leading-one positive words with lexicographic
  comparison, a block-copy expansion rebuilt from the BM4 tape and TeX output.
  The standard generated domain is a subset of the accepted words; membership is
  not decided and no ordinal value or bridge is registered.
- 1-Y numeric words (`1-y`): leading-one positive words expanded by the official
  `whYmountain` mountain, diagonal bad-root and Mt.Fuji numerical rules, with
  lexicographic notation order and a layered abyss figure. Only finite
  numerical expansion is claimed; no ordinal value or bridge is registered.
- ω-Y numeric words (`w-y`): leading-one positive words expanded by the official
  `StudyAndExpandSequence` default setting (`legBasedAscension=false`), kept
  distinct from 0-Y and 1-Y, with lexicographic notation order and a `dim=1`
  contour-slice abyss figure. No ordinal value or bridge is registered.
- Derivation hierarchies (`fgh@1`, `hardy@1`, `sgh@1`): `F_α(n)`, `H_α(n)` and
  `G_α(n)` evaluated on CNF below ε₀, Buchholz/Madore terms beyond it or direct
  Veblen terms, with explicit overflow, depth, missing-fundamental-sequence and
  budget outcomes.
- CNF ↔ Veblen bridges on the shared domain; Veblen → CNF only for
  `φ_0`-only terms.
- Veblen ↔ BOCF on finite Veblen indices, using `φ_k(β) = ψ_0(Ω^k(1+β))`;
  indices 0 and 1 also accept infinite `β` below ε₀.
- Veblen ↔ MOCF on `φ_0(β) = ω^β`, `φ_1(β) = ψ(β)` below ε₀ and
  `φ_k(n) = ψ(Ω^{k-1}·(n+1))` for finite `k ≥ 2`; the inverse also accepts
  countable mixed `ω`/`ψ` sums, but excludes bare `Ω` and mixed Ω arguments.
- `pss` → BOCF by `Trans`/`Mark` from section 7.3 on the reducible fragment,
  for example `(0,0)(1,0)` → `ψ_0(1)` and `(0,0)(1,1)` → `ψ_0(ψ_1(0))`. This is
  a conversion only; the source's order-preservation claim is not established
  on the wider reduced fragment, so `compare` does not use it.
- `cmp` within a system and across registered bridges.
- `rank` as an exact size or ordinal value, or an explicit refusal.
- `fs` as a bounded, on-demand fundamental-sequence observation.
- `conv` as same-system normalization or a registered bridge.
- `diagram` as deterministic SVG plus a machine-readable summary, for BMS,
  PSS, PrSS, 0-Y, 1-Y and ω-Y abyss figures, layered block figures and the two
  expansion readings (samples and continuous chain).
- Every report names its rule ids, domains and derivation steps.
- The first stable SDK path is per-system imports:
  `cnf.parse → cnf.compare` (or the generic `compare`),
  `term.fundamentalSequence().take(4)`, and `abyss(matrix).toSvg()` from
  `@sxo/googology/diagram`.

The three comparison kinds stay separate: **finite-integer size**, **ordinal-term
order** and **function-growth strength**. A finite observation never claims a
well-order or a termination result.

## Build from source

Requires Rust, Node 22.6+, pnpm 10, and the WAE CLI (installed as a workspace
dependency).

```sh
git clone https://github.com/oovm/Googology.git
cd Googology
pnpm install
pnpm exec wae native build
pnpm build:ts
pnpm gog version
```

The published packages are `@sxo/googology` (with platform addons
`@sxo/googology-<os>-<arch>`) and `@sxo/googology-unknown-wasm32`. This release
is version `0.0.0`; publish from the matching `v0.0.0` tag through the
`publish-npm` workflow. The first-time npm bootstrap and troubleshooting steps
are in [documentation/release.md](documentation/release.md).

## Browser WASM

The homepage consumes `@sxo/googology-unknown-wasm32`, which wraps the same
Rust core for the browser. It is not part of `@sxo/googology` and is published
at the same version.

```sh
pnpm build:wasm
pnpm --filter @sxo/googology-homepage build
```

`projects/googology.rs/exports/googology.wasm` owns the wasm-bindgen exports;
`projects/googology.ts/platforms/googology-unknown-wasm32` owns module initialization and JSON framing. The
generated `pkg/` directory is a build artifact.

## SDK

```ts
import { bms, cnf, compare, fgh, hardy, sgh, veblen } from '@sxo/googology';
import { abyss, mountain, expansion, reduction } from '@sxo/googology/diagram';
import { parseSamplingRecord, toSamplingRecord } from '@sxo/googology/operations';

const a = cnf.parse('ω^2 + 3');
const b = cnf.parse('ω^3');
const e = veblen.parse('φ(1,0)');

cnf.compare(a, b); // 'less'
veblen.compare(veblen.parse('ω'), e); // 'less'
compare(a, b); // decided, undetermined or budget_exhausted
compare(a, e); // decided in veblen through cnf-to-veblen@1
fgh(cnf.parse('2'), 2n); // F_2(2) = 23
fgh(bms.parse('(0)(1)'), 1n); // F_ω(1) = 7, bridged through bms-to-cnf@1
hardy(cnf.parse('ω'), 2n); // H_ω(2) = 5
sgh(cnf.parse('ω'), 2n); // G_ω(2) = 3

const sampling = b.fundamentalSequence().sample({ take: 4 });
sampling.entries.map(({ index, term }) => ({ index, tex: term.toTex() }));
const samplingRecord = toSamplingRecord(sampling);
expansion(parseSamplingRecord(JSON.parse(JSON.stringify(samplingRecord)))).toSvg();

const plain = b.fundamentalSequence().take(4); // still a normal array
const ridge = abyss(bms.parse('(0)(1)(2)(1)')); // original word at the top
const peak = mountain(bms.parse('(0)(1)(2)(1)')); // same addresses, word at the bottom
const chain = reduction(b.reduction({ take: 4 }));
expansion(sampling).toSvg();
expansion(plain).toSvg();
ridge.toSvg();
chain.toSvg();

a.toTex(); // TeX fragment, no `$...$`
a.toJSON(); // { system, ruleset, text }
chain.toTex(); // multi-line derivation
```

Figures consume already-computed records; they never re-run an expansion. TeX
is content only; KaTeX or MathJax is the host's choice.

## Examples

```sh
pnpm gog cmp nat:5 nat:100
# 5 < 100

pnpm gog fs cnf:"ω^2" --index 2
# ω^2[2] = ω·3

pnpm gog fs veblen:"φ(1,0)" --index 1
# φ_1(0)[1] = φ_0(1)

pnpm gog cmp nat:5 cnf:ω
# 5 < ω   (bridge: nat-to-cnf@1)

pnpm gog rank cnf:"ω^2 + 1" --kind ordinal
# exact ordinal rank: ω^2 + 1

pnpm gog fs bms:"(0)(1)(2)" --index 2
# (0)(1)(2)[2] = (0)(1)(1)(1)

pnpm gog fgh cnf:"2" --index 2
# F_2(2) = 23

pnpm gog fgh bms:"(0)(1)" --index 1
# F_ω(1) = 7   (bridge: bms-to-cnf@1)

pnpm gog hardy cnf:"ω" --index 2
# H_ω(2) = 5

pnpm gog sgh cnf:"ω" --index 2
# G_ω(2) = 3

pnpm gog draw bms:"(0)(1)(2)(1)" --kind abyss --out abyss.svg --json
pnpm gog draw w-y:1,6,30,155,575,1046,867 --out omega-abyss.svg
pnpm gog draw w-y:1,6,30,155,575,1046,867 --kind mountain --out omega-mountain.svg
pnpm gog draw cnf:"ω^2" --kind expansion --mode fundamental-sequence --take 4 --out samples.svg
pnpm gog draw cnf:"ω^2" --kind expansion --mode continuous --take 4 --out chain.svg
pnpm gog draw cnf:"ω^2" --kind expansion --mode continuous --take 4 --trace-out expansion-trace.json --out chain.svg --json
pnpm gog draw cnf:"ω^2" --kind expansion --trace expansion-trace.json --out replayed-chain.svg --json
pnpm gog draw cnf:"ω^2" --kind expansion --mode fundamental-sequence --indices 2,7 --sampling-out sampling-record.json --out samples.svg --json
pnpm gog draw cnf:"ω^2" --kind expansion --sampling sampling-record.json --out replayed-samples.svg --json
pnpm gog draw w-y:"1,2,4,5,4" --kind expansion --mode continuous --index 2 --take 3 --leg-based-ascension --trace-out omega-y-trace.json --out omega-y-chain.svg
pnpm gog draw goodstein:"g[2](ω + 1)" --kind expansion --steps 2 --out goodstein-steps.svg --json

pnpm gog trace goodstein:"g[2](ω + 1)" --max-steps 2 --out goodstein-trace.json
pnpm gog draw goodstein:"g[2](ω + 1)" --kind expansion --trace goodstein-trace.json --out replayed-steps.svg --json

pnpm gog example cnf-index-conventions --json
pnpm gog example bms-single-step --out projects/googology.ts/sites/homepage/public/examples/bms-single-step

pnpm gog research
pnpm gog research bms-three-row-lifting
pnpm gog research bms-three-row-lifting --out research/bms-three-row-lifting

pnpm gog support
pnpm gog catalog
pnpm gog catalog matrix
```

The two `example` commands are SDK and rendering checks, not mathematical
results. The research ledger records public sources, claims under audit,
reproduction blockers, first divergences and open proof gaps. A blocked
three-row or four-row case is data: this build still implements only BM4
height-one.

## Exit codes

| code | meaning |
| --- | --- |
| 0 | decided or observed |
| 1 | current rules cannot decide, or the rule is not applicable |
| 2 | invalid input, usage, or out-of-domain rejection |
| 3 | observation budget exhausted |

## Documentation

- [Architecture](documentation/architecture.md)
- [CLI contract](documentation/cli.md)
- [Rules and provenance](documentation/rules.md)
- [Research ledger](documentation/research.md)
- [Graham's hypercube problem — research archive](documentation/graham-cube/README.md)
- [Notation support matrix](documentation/support.md)
- [Notation catalog](documentation/catalog.md)
- [Development](documentation/development.md)
- [Lean developer guide](documentation/lean/README.md)
- [Delivery gates](documentation/roadmap.md)

The user-facing homepage lives under `projects/googology.ts/sites/homepage`.

MPL-2.0.
