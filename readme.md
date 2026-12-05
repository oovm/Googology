# OpenGoogology

An extensible Googology toolbox for large-number and ordinal notations. A Rust
core owns notation systems, normalization, fundamental sequences, budgets and
reasoning records. `gog` is a thin WAE CLI over that core, and the product
homepage is a static VMZ site.

**Status:** first version usable (Gate 1), with the first cross-system bridge
(`nat` ↔ `cnf`). No GUI. No Lean or termination proof in the build, run or
release chain.

## What works

- Finite integers (`nat`) and Cantor normal form below ε₀ (`cnf`).
- BM4 height-one standard forms (`bms`), the Primitive Sequence subdomain.
- `cmp` within a system and across registered bridges.
- `rank` as an exact size or ordinal value, or an explicit refusal.
- `fs` as a bounded, on-demand fundamental-sequence observation.
- `conv` as same-system normalization or a registered bridge.
- Every report names its rule ids, domains and derivation steps.

The three comparison kinds stay separate: **finite-integer size**, **ordinal-term
order** and **function-growth strength**. A finite observation never claims a
well-order or a termination result.

## Build from source

Requires Rust, Node 22.6+, pnpm 10, and the WAE CLI (installed as a workspace
dependency).

```sh
git clone https://github.com/nyar-os/OpenGoogology.git
cd OpenGoogology
pnpm install
pnpm exec wae native build
pnpm build:ts
node projects/packages/gog/dist/cli.js version
```

The published package target is `@wae/gog`; npm publication is gated and not
enabled in this source build.

## Examples

```sh
node projects/packages/gog/dist/cli.js cmp nat:5 nat:100
# 5 < 100

node projects/packages/gog/dist/cli.js fs cnf:"ω^2" --index 2
# ω^2[2] = ω·3

node projects/packages/gog/dist/cli.js cmp nat:5 cnf:ω
# 5 < ω   (bridge: nat-to-cnf@1)

node projects/packages/gog/dist/cli.js rank cnf:"ω^2 + 1" --kind ordinal
# exact ordinal-order rank: ω^2 + 1

node projects/packages/gog/dist/cli.js fs bms:"(0)(1)(2)" --index 2
# (0)(1)(2)[2] = (0)(1)(1)(1)
```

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
- [Development](documentation/development.md)
- [Delivery gates](documentation/roadmap.md)

The user-facing homepage lives under `projects/sites/homepage`.

MPL-2.0.
