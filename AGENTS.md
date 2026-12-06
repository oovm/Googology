# Agent guide

OpenGoogology is an extensible Googology toolbox. Read the maintainer docs before
changing rules.

## Invariants

- The Rust core owns every mathematical rule. The N-API layer only maps values;
  the TypeScript layer owns arguments, display text and exit codes.
- Each system keeps its own representation. Do not introduce a universal term
  AST.
- Cross-system comparison exists only through a registered bridge with a version,
  domain and preserved relation.
- Keep finite-integer size, ordinal-term order and growth strength separate.
- A finite observation is not a well-order or termination proof.
- No GUI and no Lean/termination proof in build, run or release.

## Workflow

- Work on `dev`.
- Run `cargo test -p googology-core --offline` and the TypeScript smoke test before
  committing.
- Update `documentation/rules.md` and the VMZ support page when a rule or domain
  changes.
- Commit in logical blocks with English subjects and no colon.
- Do not push unless explicitly requested.
