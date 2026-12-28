# 开发指南

下列工具用于构建和测试产品。独立的形式化证明工程见 [Lean 开发指南](lean/README.md)。

## 环境要求

- Rust 稳定版工具链。
- Node.js 22.6 或更新版本、pnpm 10。
- WAE CLI，由工作区开发依赖 `@wae/wae` 提供。

## 安装依赖

在仓库根目录执行：

```sh
pnpm install
```

离线机器已有完整的 pnpm 缓存时可执行：

```sh
pnpm install --offline --no-frozen-lockfile
```

## 构建

```sh
# Rust 核心和 Node-API crate
cargo build --workspace

# 构建宿主平台的原生模块，放入 projects/googology.ts/platforms/googology-<target>
pnpm exec wae native build

# TypeScript 包
pnpm build:ts
```

若自动探测宿主目标失败，可显式指定：

```sh
pnpm exec wae native build --target win32-x64
```

## 测试

```sh
# 核心单元测试与集成测试
cargo test --workspace --offline

# TypeScript 构建和冒烟测试（第二项测试需要原生模块）
pnpm --filter @sxo/googology run test

# 官网检查与构建
pnpm --filter @sxo/googology-homepage run check
pnpm --filter @sxo/googology-homepage run build
```

## CLI 冒烟测试

```sh
pnpm gog cmp nat:5 cnf:ω
pnpm gog fs cnf:"ω^2" --index 2
pnpm gog rank cnf:"ω^2 + 1" --kind ordinal
pnpm gog fs bms:"(0)(1)(2)" --index 2
```

如果原生模块尚未放入平台包目录，将 `GOG_NATIVE` 指向已构建的 `.node` 文件。

## 接入新记号系统

1. 在 `projects/googology.rs/crates/` 下选择对应的功能 crate，定义该体系自己的数据表示、解析器、正规化和基本列规则。
2. 在 `googology.types/src/system.rs` 中用小写连字符形式定义规范 ID。规则元数据由实现所在的 crate 声明；在 `googology.engine/src/engine.rs` 和 `googology.engine/src/systems.rs` 中注册分派逻辑和能力。
3. 只添加确有需求的跨体系桥接，并逐条声明适用域和保持的关系。
4. 为比较和展开添加可独立核对预期结果的样例。
5. 同步更新 [规则表](rules.md) 和 VMZ 官网支持页。

新增记号系统不应要求重写已有体系。

## 诊断

- 在负责该功能的 crate 中用枚举表示失败类型，并带上 crate 前缀派生 `Diagnostic`。变体名默认转换成小写连字符错误码；仅在需要不同拼写时指定 `code`。
- 使用具名字段。派生代码把字段序列化为 `params`，调用点不拼接错误码或消息。
- 对尚未迁移的错误，在包装它的单字段边界变体上标记 `transparent`，避免维护第二份手写错误码表。
- 只有跨功能共用的错误码才使用 `#[diagnostic(code = "input/empty", absolute)]`；其他错误码保留所属功能的前缀。
- 绑定层把 `DiagnosticReport` 序列化为 `{ code, params }`。TypeScript 根据 `code` 和 `params` 生成本地化消息，传输对象不含 `message`。

## 推导记录

用 `ReasoningStep::new(rule, StepKind, params)` 构造单步记录。`params` 保存该规则的结构化事实，将 `from`、`index`、`to` 等值放进具名字段，不存整句说明。只有步骤结构确实不同时才增加 `StepKind` 变体。本地化标签放在 TypeScript 的语言资源中。

## 提交约定

在 `dev` 分支按逻辑单元提交，避免混入无关修改。提交标题使用英文且不含冒号。只有明确要求时才推送。

## 发布

npm 包版本、tag、Trusted Publisher 首次认领与发布核验见[发布流程](release.md)。
