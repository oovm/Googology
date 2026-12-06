# @sxo/googology-wasm

Browser-only WebAssembly facade for the OpenGoogology core. It is a private
workspace package: it is not part of `@sxo/googology` and is not published to
npm in this stage.

```sh
pnpm --filter @sxo/googology-wasm build
```

The build writes the wasm-bindgen output to `pkg/` (ignored by git). The
hand-written facade in `src/index.js` initializes the module once and parses the
JSON strings returned by the Rust exports.

```ts
import { parse, fs, tex, diagramMountain } from '@sxo/googology-wasm';

const term = await parse({ operand: { system: 'cnf', term: 'omega^2 + omega' } });
const step = await fs({ system: 'cnf', term: 'omega^2 + omega', index: 0 });
const formula = await tex({ system: 'cnf', term: 'omega^2 + omega' });
const figure = await diagramMountain({ term: '(0)(1)(2)' });
```

The package owns only browser transport and initialization. Notation rules,
comparison, expansion, TeX and figures stay in `googology-core`.
