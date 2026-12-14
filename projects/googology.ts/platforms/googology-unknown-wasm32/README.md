# @sxo/googology-unknown-wasm32

Browser-only WebAssembly facade for the OpenGoogology core. It is a private
workspace package: it is not part of `@sxo/googology` and is not published to
npm in this stage.

```sh
pnpm --filter @sxo/googology-unknown-wasm32 build
```

`wae.config.ts` owns the delivery: `wae wasm build` runs wasm-pack into
`target/googology-wasm`, and `wae wasm stage` replaces `pkg/` with a clean copy
of that output. `wae wasm smoke` verifies the four wasm-pack files and runs
`tests/smoke.mjs` against them. The hand-written facade in `src/index.js`
initializes the module once and passes typed JS objects straight to the Rust
exports. Mathematical integers cross the boundary as `bigint`.

`pkg/.gitignore` is wasm-pack's generated marker; npm and pnpm would honour it
while packing and drop the wasm payload, so `prepack` removes it and refuses to
pack a package without exactly one `*_bg.wasm`. A packed tarball therefore loads
in an empty project with `loadGoogologyWasm({ module_or_path: bytes })`.

```ts
import { parse, fs, tex, diagramMountain } from '@sxo/googology-unknown-wasm32';

const term = await parse({ operand: { system: 'cnf', term: 'omega^2 + omega' } });
const step = await fs({ system: 'cnf', term: 'omega^2 + omega', index: 0n });
const formula = await tex({ system: 'cnf', term: 'omega^2 + omega' });
const figure = await diagramMountain({ term: '(0)(1)(2)' });
```

The package owns only browser transport and initialization. Notation rules,
comparison, expansion, TeX and figures stay in the Rust capability crates.
