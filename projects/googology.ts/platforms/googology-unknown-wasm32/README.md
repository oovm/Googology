# @sxo/googology-unknown-wasm32

WebAssembly facade for the OpenGoogology core. It is a private workspace
package: it is not published to npm in this stage. It loads in the browser over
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
import { parse, fs, tex, diagramMountain } from '@sxo/googology-unknown-wasm32';

const term = await parse({ operand: { system: 'cnf', term: 'omega^2 + omega' } });
const step = await fs({ system: 'cnf', term: 'omega^2 + omega', index: 0n });
const formula = await tex({ system: 'cnf', term: 'omega^2 + omega' });
const figure = await diagramMountain({ term: '(0)(1)(2)' });
```

The package owns only browser transport and initialization. Notation rules,
comparison, expansion, TeX and figures stay in the Rust capability crates.

## 私有产物的分发承诺

只要这个包仍是 `private`，它就没有注册表入口，承诺按下面三条执行。

- **来源。** 产物只由同一提交的 `wae wasm build` 生成：wasm-pack 0.15.0、仓库
  钉住的 nightly 工具链、目标 `wasm32-unknown-unknown`，源码为
  `projects/googology.rs/exports/googology.wasm`；`wae wasm stage` 再把它干净
  复制到本包的 `pkg/`。`tests/smoke.mjs` 与 `tests/parity.mjs` 只认这份产物。
- **获取方式。** 不从 npm 安装，只随仓库走：仓库内的 workspace 依赖，或
  `pnpm --filter @sxo/googology-unknown-wasm32 pack` 打出的 tarball，与同一提交
  的 SDK、平台 addon 一起装进空项目。`pack:check` 要求 tarball 同时含胶水、
  `*_bg.wasm`、声明与浏览器合同页；安装态用字节初始化，浏览器用 HTTP 加载。
- **SDK 兼容关系。** 包版本随 SDK 工作区（`0.0.0`），wire 类型由同一提交的
  addon `__waeTypes` 生成。不同提交的 SDK 与 WASM tarball 混用不受支持：
  `node scripts/generate-wire-declarations.mjs --check` 会发现声明漂移，
  加载时的胶水/`.wasm` 版本不一致会直接失败。若日后要公开发布，先以注册表
  下载的实际包重跑空项目门，再补充版本对齐规则。

