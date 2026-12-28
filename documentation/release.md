# 发布流程

发布对象是 7 个非 private 的 npm 包：`@sxo/googology`、`@sxo/googology-unknown-wasm32` 以及 5 个平台原生包 `@sxo/googology-{win32-x64,darwin-x64,darwin-arm64,linux-x64,linux-arm64}`。`@sxo/googology-homepage` 和仓库根包不发布。版本号以根 `package.json`、各子包 `package.json` 与 Cargo workspace 为准，发布时必须一致。

当前仓库版本为 `0.0.0`，用于首次占位认领（`nifty publish --access public --placeholder`）；包名认领并配好 Trusted Publisher 后再升到正式版本（从 `0.0.1` 起）走常规发布。

## 发布前检查

在 `dev` 上完成并推送版本与变更，确认对应提交的 CI 全绿：

```sh
pnpm install --frozen-lockfile
pnpm build:ts
cargo +nightly fmt --all --check
cargo +nightly clippy --workspace --all-targets -- -D warnings
cargo +nightly test --workspace --offline
pnpm --filter @sxo/googology run test
pnpm --filter @sxo/googology-unknown-wasm32 run test
pnpm --filter @sxo/googology-homepage run check
```

打 annotated tag 并推送，例如 `v0.0.0`，由 `.github/workflows/publish-npm.yml` 在 5 个平台构建原生 addon、构建并冒烟测试 WASM、最后执行 `nifty publish`。该 workflow 是唯一受信任发布入口，文件名、GitHub Environment `NPM_PUBLISH` 与仓库 `oovm/Googology` 必须和 Trusted Publisher 配置一致。

## 首次发布与认领包名

npm 的 Trusted Publisher 只能配置在已经存在的包上。全新包第一次发布需要先用有 `@sxo` 发布权限的 npm 账号登录并认领包名，再配置 Trusted Publisher：

```sh
npm login
pnpm install --frozen-lockfile
pnpm build:ts
pnpm exec nifty publish --access public --placeholder
pnpm exec nifty trust
```

`--placeholder` 会把尚无 registry version 的非 private 包以 `0.0.0` 发布，用于占用包名。`nifty trust` 按 `nifty.config.ts` 的 `trust.npm` 写入 Trusted Publisher：仓库 `oovm/Googology`、workflow `publish-npm.yml`、environment `NPM_PUBLISH`。`nifty trust` 使用 npm registry API，需要当前 npm 登录态；如账号启用了 2FA，按 CLI 提示提供 `--otp` 或 `--totp-secret`。

首次发布也可以改用仓库 Secret `NPM_TOKEN`（具备 `@sxo` 包 publish 权限、可绕过发布 2FA 的 npm token）：在仓库 Secrets 添加后重推发布 tag 或重跑包含该提交的 workflow，workflow 检测到非空 `NPM_TOKEN` 时会用 token 发布；未配置时走 GitHub Actions OIDC。正式包发布并配置好 Trusted Publisher 后建议删除该 Secret，使发布回到 OIDC。

## 常规发布

1. 同步升级根包、子包与 Cargo workspace 版本并刷新 `Cargo.lock`、`pnpm-lock.yaml`。
2. 在 `dev` 提交并推送，等待 Rust、TypeScript、Lean CI 成功。
3. 推送新版本的 annotated tag，例如 `v0.0.0`。
4. 观察 `publish-npm` 全流程成功，再核验 registry：

```sh
npm view @sxo/googology version
npm view @sxo/googology-unknown-wasm32 version
for target in win32-x64 darwin-x64 darwin-arm64 linux-x64 linux-arm64; do
  npm view "@sxo/googology-${target}" version
done
```

## 常见失败

- `ENEEDAUTH` / `npm OIDC/trusted publish failed`：包尚未在 npm 创建，或该包尚未配置 Trusted Publisher，或 workflow 的仓库、文件名、environment 与 npmjs 配置不一致。先按上文认领包名并执行 `nifty trust`；CI 也应先完成 `npm install --global npm@11` 以支持 Trusted Publisher。
- `Command "nifty" not found`：确认根 `package.json` 的 devDependencies 含 `@doki-land/nifty` 且已执行 `pnpm install --frozen-lockfile`。
- macOS arm64 发布任务排队或工具链卡住：矩阵使用显式 `macos-15` runner 和 `dtolnay/rust-toolchain@stable`，不要回退到会挂起 setup 的 Rust 工具链 action。
- WASM 发布包缺少 `pkg/gog_wasm_bg.wasm`：CI 在发布前用 `pnpm exec wae wasm build` 重新构建并暂存到包目录，本地检查也须先执行同一命令。