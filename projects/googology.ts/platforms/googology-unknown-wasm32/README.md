# @sxo/googology-unknown-wasm32

WebAssembly facade for the OpenGoogology core. It is published alongside the
SDK at the same version (`0.0.0` in this release). It loads in the browser over
HTTP and in Node from bytes.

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
import { parse, fs, tex, diagramAbyss, diagramMountain } from '@sxo/googology-unknown-wasm32';

const term = await parse({ system: 'cnf', term: 'omega^2 + omega' });
const step = await fs({ system: 'cnf', term: 'omega^2 + omega', index: 0n });
const formula = await tex({ system: 'cnf', term: 'omega^2 + omega' });
const figure = await diagramAbyss({ system: 'bms', term: '(0)(1)(2)' });
const peak = await diagramMountain({ system: 'w-y', term: '1,4,16' }); // 1, 2, 3, ω, ω+1, ω×2, ω²
```

The package owns only browser transport and initialization. Notation rules,
comparison, expansion, TeX and figures stay in the Rust capability crates.

## 分发承诺

`@sxo/googology-unknown-wasm32` 与 SDK 使用同一版本号和同一提交发布，承诺按下面三条执行。

- **来源。** 产物只由同一提交的 `wae wasm build` 生成：wasm-pack 0.15.0、仓库
  钉住的 nightly 工具链、目标 `wasm32-unknown-unknown`，源码为
  `projects/googology.rs/exports/googology.wasm`；`wae wasm stage` 再把它干净
  复制到本包的 `pkg/`。`tests/smoke.mjs` 与 `tests/parity.mjs` 只认这份产物。
- **获取方式。** 可从 npm 与 `@sxo/googology` 同版本安装，也可使用仓库内的
  workspace 依赖，或 `pnpm --filter @sxo/googology-unknown-wasm32 pack` 打出的
  tarball，与同一提交的 SDK、平台 addon 一起装进空项目。`pack:check` 要求
  tarball 同时含胶水、`*_bg.wasm`、声明与浏览器合同页；安装态用字节初始化，
  浏览器用 HTTP 加载。
- **SDK 兼容关系。** 包版本与 SDK 工作区保持一致（本版本 `0.0.0`），wire 类型由
  同一提交的 addon `__waeTypes` 生成。不同提交或不同版本的 SDK 与 WASM tarball
  混用不受支持：`node scripts/generate-wire-declarations.mjs --check` 会发现声明
  漂移，加载时的胶水/`.wasm` 版本不一致会直接失败。发布前以实际打包产物重跑
  空项目门，保证注册表下载内容与本地 tarball 一致。

