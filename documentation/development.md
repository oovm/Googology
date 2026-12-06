# Development

## Prerequisites

- Rust toolchain (the workspace builds with stable).
- Node 22.6 or newer.
- pnpm 10.
- WAE CLI, provided by the workspace dev dependency `@wae/wae`.

## Install

```sh
pnpm install
```

For an offline machine with a populated pnpm store:

```sh
pnpm install --offline --no-frozen-lockfile
```

## Build

```sh
# Rust core and Node-API crate
cargo build --workspace

# Native addon for the current host, staged into projects/googology.ts/platforms/googology-<target>
pnpm exec wae native build

# TypeScript package
pnpm build:ts
```

If the host target is not detected, pass it explicitly:

```sh
pnpm exec wae native build --target win32-x64
```

## Test

```sh
# core unit and integration tests
cargo test --workspace --offline

# TypeScript build and smoke tests (native addon required for the second test)
pnpm --filter @sxo/googology run test

# homepage
pnpm --filter @sxo/googology-homepage run check
pnpm --filter @sxo/googology-homepage run build
```

## CLI smoke test

```sh
pnpm gog cmp nat:5 cnf:ω
pnpm gog fs cnf:"ω^2" --index 2
pnpm gog rank cnf:"ω^2 + 1" --kind ordinal
pnpm gog fs bms:"(0)(1)(2)" --index 2
```

For an unstaged addon, set `GOG_NATIVE` to the built `.node` file.

## Adding a system

1. Add the system to the appropriate capability crate under `projects/googology.rs/crates/` with its own
   representation, parser, normalizer and fundamental-sequence rules.
2. Define the canonical kebab-case ID in `googology.types/src/system.rs`, declare
   rule metadata in the owning crate, and register dispatch and capabilities
   in `googology.engine/src/engine.rs` and `googology.engine/src/systems.rs`.
3. Add only the bridges it genuinely needs, each with a domain and preserved
   relation.
4. Add independent expected samples for comparison and expansion.
5. Update `documentation/rules.md` and the VMZ support page.

Existing systems must not be rewritten to admit the new one.

## Diagnostics

- Define the failure as a typed enum in the capability crate that owns it, and
  derive `Diagnostic` with the crate prefix. The variant name becomes the
  kebab-case code; use `code` only when the code must differ.
- Give variants named fields. The derive serializes those fields as `params`;
  do not construct a code or a message at the call site.
- Mark a single-field boundary variant `transparent` when it wraps an error
  that is not migrated yet. Do not keep a second hand-written code table.
- Use `#[diagnostic(code = "input/empty", absolute)]` only for a code shared
  across capabilities; every other code keeps the capability prefix.
- Bindings serialize `DiagnosticReport` as `{ code, params }`. TypeScript
  switches on `code` and localizes from `params`; the wire object has no
  `message`.

## Derivations

- Build a step with `ReasoningStep::new(rule, StepKind, params)`.
- `params` is the rule's own structured fact set, not a sentence. Put values
  such as `from`, `index` and `to` in named fields.
- Add a `StepKind` variant only when the step has a genuinely different shape.
  Localized labels live in the TypeScript locale catalogs.

## Commits

- Work on `dev`.
- Commit in logical blocks; do not pile up unrelated changes.
- Commit subjects are English only and contain no colon.
- Do not push unless explicitly requested.
