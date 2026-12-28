# 架构与职责

## 分层

| 模块 | 职责 |
| --- | --- |
| `googology.types` | 定义共用标识符、预算、诊断和推导记录。不实现数学规则，不依赖其他 Googology crate。 |
| `googology.ordinal` | 实现有限整数、CNF、Veblen、Buchholz 和 Madore 的表示及规则。 |
| `googology.rewrite` | 实现 BM4、0-Y、PSS、Hydra 和 Goodstein。0-Y 从数值词重建矩阵带并按块复制展开；Hydra 与 Goodstein 复用 `googology.ordinal` 的 CNF 排名。 |
| `googology.bridge` | 声明转换及适用域，包括 PSS 的 Trans/Mark，直接使用各记号 crate 的具体类型。 |
| `googology.growth` | 对具备明确类型的序数项做有界 FGH、Hardy 和慢增长层级求值。由 `googology.engine` 选择桥接路径。 |
| `googology.presentation` | 根据记号数据和已有观测记录生成 TeX 与图形。只有该 crate 依赖 Boost Plotter。 |
| `googology.engine` | 按 `SystemId` 分派操作，选择已注册的桥，汇总能力与规则元数据，为绘图入口填入各体系注册的版本。 |
| `googology.wire` | 两个绑定共享的请求结构与整数路径谓词；不依赖宿主，Node-API 与 WASM 都按同一份字段类型校验请求。 |
| `googology` | Rust 公共门面，只声明命名空间并重新导出相应 crate。 |
| `gog-napi` | 依赖 `googology` 门面，只映射值；请求和报告都是 JS 对象，数学整数以 `bigint` 传输。 |
| `gog-wasm` | 面向 `wasm32` 的浏览器值映射，依赖同一门面；请求和报告都是 JS 对象，数学整数以 `bigint` 传输。 |
| `@sxo/googology` | SDK 和 CLI，提供分体系的项模块、参数整理、显示文本、退出码和惰性观测流。 |
| `@sxo/googology-unknown-wasm32` | 与 SDK 同版本发布的 WASM 包，包装 `gog-wasm`，初始化浏览器模块并直接传递对象。不属于 SDK，但单独发布。 |
| VMZ 官网 | 静态展示安装方法、示例、支持矩阵和规则来源。浏览器端使用同仓库构建的 WASM 包。 |

Rust、Node-API、WASM 和 CLI 使用完全相同的小写连字符系统 ID，例如 `0-y`、`1-y`、`w-y`；`bms` 专指 BM4。

`googology/src` 只包含模块声明与 `pub use`。调用方通过 `googology::types`、`googology::ordinal`、`googology::rewrite`、`googology::bridge`、`googology::growth`、`googology::presentation` 和 `googology::engine` 访问实现。函数体、`impl`、注册表、默认策略及委托逻辑由负责该行为的 crate 实现。

## 各体系的数据表示

引擎只通过枚举分派不透明的系统值。解析一个项时不需要先转换成其他体系的语法，也不要求使用统一 AST。

- `nat`：规范十进制数字串。
- `cnf`：按指数降序排列的 `ω^exponent · coefficient` 分量，指数递归表示且低于 ε₀。
- `bms`：等高列，限 BM4 一行标准形。首项为 0，相邻项最多增加 1。
- `veblen`：由 `φ_index(argument)` 主项按非增顺序组成的和。正规化会消去不动点别名，例如将 `φ_0(φ_1(0))` 化为 `φ_1(0)`。
- `bocf`：Buchholz 主项 `ψ_ν(argument)` 的非增和，其中 `ν ≤ ω`。参数必须满足 `argument ∈ C_ν(argument)`，不满足时拒绝输入。
- `mocf`：`ε_{Ω+1}` 以下的 Madore 主项非增和。主项包括 `ω^β`、`Ω`、有限次幂 `Ω^n` 和 `ψ(β)`。幂项和坍缩项分别检查 `β < ω^β` 和 `β ∈ C(β)` 等条件，拒绝非标准输入。
- `hydra`：以括号表示的有序有根树，通过 Cantor 正规形逆映射得到唯一规范树。
- `goodstein`：`g[b](E)` 将底数与各位数字均小于 `b` 的遗传指数表达式配对。序数排名为 `E`，单步规则提升底数并严格降低排名。
- `pss`：约化域内非空的二元列序列。项只记录列，按字典序比较。Rust 模块实现来源第 5.3 节的展开；`googology.bridge/src/pss_trans.rs` 实现第 7.3 节的 `Trans` 和 `Mark`，将约化和非约化项转换为 Buchholz 项。非约化分支在保护条件下应用 `Red`，若停在非约化不动点则报告超出适用域。当前未注册序数值或保序比较，因此值枚举保存项本身。
- `0-y`：首项为 1 的正整数词，单独的 `0` 是空词。比较按书写词的字典序。展开时按逐行差分重建 BM4 矩阵带，插入末列活动行选中的块，删去待处理末列并读回数值。形式化的标准生成域是接受词的子集，成员判定未实现；未注册序数值或比较桥，因此值枚举保存词本身。

## 系统能力声明

每个系统声明版本、适用域、原生比较种类、基本列支持情况、是否提供精确序数值和所属规则。接入新体系时补齐自己的表示、正规化、展开和能力声明，不重写既有体系。

## 预算与停止条件

一次基本列调用接收工作预算，按规则应用次数和生成的列数计费。`fundamentalSequence` 扣除本次消耗，将余额传给下一次展开。`take(n)` 请求有限数组，`at(index)` 接收一个 `bigint` 指标，两者都不替代预算。迭代按需执行，提前结束迭代就停止计算。

| 结果 | 含义 |
| --- | --- |
| `expanded` | 规则生成了更小的项 |
| `not-applicable` | 零、后继，或矩阵没有 0-父列 |
| `budget-exhausted` | 得出结果前预算耗尽 |
| 错误 | 输入格式错误或超出适用域 |

预算耗尽是正常的停止原因。预算限制不能代替终止性证明。

## 统一执行器

`googology.engine::vm` 只负责状态转移的调用方式。程序声明状态、指令、一步规则和事件，驱动器决定下一步从哪里读状态、下一条指令从哪里取：

| 模式 | 状态来源 | 指令来源 |
| --- | --- | --- |
| 取样 `sample` | 每次从源项出发 | 请求中的指标表 |
| 连续执行 `run` | 上一步的结果 | 请求中的指标表 |
| 固定指标归约 `reduction` | 上一步的结果 | 同一指标重复 |

每次尝试先计一单位预算，失败不提交半个状态或半条成功边。只有成功一步才更新当前项并写入路径。输入表用完即 `completed`，规则确认终态才 `halted`。基本列、Goodstein 单步和 Hydra 斩首都走同一循环。取样、运行与归约在 N-API 和 WASM 中各只跨绑定一次。

`run` 返回执行报告；`toRunRecord` 把它转成可持久化记录：源项与规则版本固定，计划中的宽整数写成十进制字符串，保存初始预算和首个未提交偏移。`replayRunRecord` 重新执行并逐项比较规则集、状态、预算、每一步的输入/输出/规则与停止原因；规则版本过期会在执行前拒绝，差异以 `mismatches` 返回而不是静默采用新结果。

## 诊断协议

各功能模块用具名枚举变体表示错误。枚举统一声明稳定前缀，`Diagnostic` 派生宏从变体名生成错误码，并把具名字段序列化为参数对象：

```rust
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "bms")]
pub enum BmsParseError {
    #[diagnostic(code = "input/empty", absolute)]
    Empty,
    #[diagnostic(code = "unsupported-height")]
    UnsupportedHeight { actual: usize, supported: Vec<usize> },
    OutOfDomain { reason: BmsDomainReason },
}
```

上例对应的传输对象为 `{ "code": "bms/unsupported-height", "params": { "actual": 3, "supported": [1] } }`。Node-API 和 WASM 序列化同一份 `DiagnosticReport`；TypeScript 按 `code` 分派并读取 `params`。CLI 和官网分别从语言资源选择文案，不依赖显示文本执行分支。`absolute` 让 `input/empty` 等跨模块共用的错误码免加前缀。

`BmsParseError` 已为每类解析失败定义独立变体和错误码。尚未迁移的功能仍可能返回 `GogError`，边界枚举可用 `#[diagnostic(transparent)]` 转交原有诊断，无须另写错误码表。新增代码直接定义具名变体。

## 跨体系桥接

每条桥是独立模块，声明稳定 ID、版本、源体系、目标体系、适用域和保持的关系。保持关系是机器可读的 `ordinal` 或 `image`，没有声明就不授予序数资格。跨体系比较只走声明了 `ordinal` 的路径；转换默认也要求 `ordinal`，只有显式要求 `image` 时才返回构造像。

比较、转换和增长输入都会检查同一请求下的全部可用路径。所有路径给出相同关系或相同目标项时，按最短路径选择并记录；若结果不一致，报告 `bridge/conflict`，列出争议路径，不静默采用其中一条。

完全没有已注册路径时报告 `bridge/unregistered`。已有路径但输入或所需关系超出适用域时报告 `bridge/out-of-domain`。仅支持转换的路径不能用于推断比较结果。

## 推导步骤

推导记录是按执行顺序排列的 `ReasoningStep` 列表。每步包含规则 ID、封闭枚举 `kind` 和由规则定义的结构化参数。可用种类为 `parse`、`normalize`、`compare`、`bridge`、`convert`、`expand`、`evaluate`、`step`、`value`。调用方本地化步骤名称并读取 `from`、`index`、`to` 等字段，无须解析英文句子。

```json
{
  "rule": "bms/fundamental-sequence@1",
  "kind": "expand",
  "params": { "parent": 0, "bad": 1, "copies": 2, "from": "(0)", "index": 3, "to": "(0)" }
}
```

预算耗尽、超出桥接适用域、规则不适用等正常停止情况也保留各自的原因码。

## 增长层级

`googology.growth/src/lib.rs` 在标准 CNF、Buchholz、Madore 和 Veblen 项上实现 `fgh/definition@1`、`hardy/definition@1` 和 `sgh/definition@1`。它复用各项自己的基本列，不增加记号规则。`Engine::growth` 优先选择 ε₀ 以下的 CNF 表示，其次尝试通向 Buchholz、Madore 的保序桥，最后直接使用 Veblen 展开。

求值不再依赖原生递归栈，而是使用显式帧机器：待求值项、返回后加一和固定次数重复分别是一帧。`steps` 到限时状态为 `running`，报告携带可序列化的控制状态；预算耗尽同样保留当前帧。`growth_resume` 接收该状态并继续，因此跨请求续算不必从头重算。一次不限步数的调用仍会直接得到 `evaluated`。

SDK 暴露 `fgh`、`hardy`、`sgh` 与 `resumeGrowth`，CLI 对应 `gog fgh`、`gog hardy`、`gog sgh`。值溢出、递归过深、缺少可数基本列和预算耗尽分别报告，不静默截断结果。

## 已解析的项

TypeScript 包提供两个互不铺平的公开入口。`@sxo/googology/notation` 只导出带版本的读取器和项类，`@sxo/googology/operations` 只导出接受已解析项的运算。项本身带 `compare`、`rank` 和 `convert`，因此只导入 `notation` 也能继续计算；`run`、增长函数和规则目录只在 `operations` 中出现。两个入口共用同一份内部实现，未在任一侧解析字符串猜体系。

`cnf.parse`、`bms.parse`、`veblen.parse`、`bocf.parse`、`mocf.parse`、`hydra.parse`、`goodstein.parse`、`pss.parse`、`zeroY.parse` 和 `nat.parse` 返回带体系类型的不可变项。持久化只需保存 `system`、`ruleset` 和 `text`，其中规则集写作 `system@version`。加载时用 `termFromRecord` 按原规则集重新解析，普通 JSON 对象不再被当作可执行项。Hydra 的 `text` 保留写出的树形，比较、排名和基本列读取同一棵树的规范形。

`parse` 接受显式 `{ version }`。版本不匹配时返回 `rule/unavailable`，提供 `params.expected` 和 `params.actual`。同体系方法受静态类型约束，例如 `cnf.compare` 不接受 `BmsTerm`。跨体系比较统一使用 `compare(a, b)`，只通过已注册的桥判定。

## 报告字段

- `rules`：实际使用的规则引用，含版本、适用域及保持的关系。
- `reasoning`：有序推导步骤，仅在传入 `details: true` 时返回。
- `reason`：判定为 `undetermined` 或 `not-applicable` 时提供。

CLI 文本和 JSON 模式均使用这些结构化记录。

## Node-API 传输

绑定直接收发 JS 对象。两个绑定共享 `googology-wire` 里的请求结构、整数路径谓词与报告结构：请求在反序列化前按路径检查宽整数，报告按同一批路径写回，数学整数以 `bigint` 传输，不经过 `f64`：

- 基本列与增长指标、增长值，以及增长状态中的指标、余量与待处理值；
- 推导步骤的参数，包括 `index`、`value`、`copies`、`repetitions`、`remaining`；
- 驱动事件中的指标与复制份数，以及 BMS 展开记录的 `copies`。

转换本身由 WAE 提供：Node 端用 `js_to_json_with` / `json_to_js_with`，WASM 端用 `require_bigint_paths` / `json_to_js_with`；应用只声明哪些路径是宽整数。请求里的宽整数字段只接受 `bigint`（缺省或 `null` 表示未给出），数字与字符串在进入领域之前就被拒绝，错误里带字段路径。十进制字符串只保留在明确需要持久化的边界：重放记录的导入导出和 CLI 的 JSON 输出。WASM 与 Node 一样收发 JS 对象，不再封装 JSON 文本。`H_0(n) = n` 用作独立判据：在 2⁵³−1、2⁵³、2⁵³+1 上，Rust、Node 和 WASM 的顶层值、嵌套推导与停止偏移都按精确整数核对。CLI 的 `--index` 按 `bigint` 解析，JSON 输出把精确整数写成十进制字符串。

## TeX 与采样记录

`term.toTex()` 调用 Rust 核心输出数学片段，TypeScript 不重新解析或正规化。CNF 幂、BMS 矩阵、有限整数各有一个渲染器。片段不含 `$...$` 或 `\[...\]`，宿主自行选择 KaTeX、MathJax 等渲染工具。

`fundamentalSequence().sample({ take })` 返回记录。每项保留原始项、实际 `bigint` 指标、锁定的规则集和规则 ID。BMS 还记录父列、好部、坏部、副本数和新增列。规则或预算导致停止时写入 `stop` 并置 `truncated = true`。`take(n)` 仍返回普通数组。绘图层接受两种形式，直接消费已有结果。

`ExpansionTrace.toTex()` 和 `Sampling.toTex()` 把推导排成对齐的多行片段。每个社区样例包含一份可执行脚本、一份独立预期 JSON 和一条 `gog example` 命令。官网发布同一次运行产生的 TeX、图形和说明。

## 记号目录与支持矩阵

`src/catalog.ts` 按族登记方案、方法、结构和函数，锁定每个方案的版本与适用域，记录从语法到导出的九层能力。`NotationCatalog.register` 检查重复 ID。展示条目不能把 `planned` 或 `evidence-gap` 自动提升为已支持，实际规则仍由 Rust 核心实现。

`src/capabilities.ts` 是 CLI 和官网共用的操作级约定，按版本和适用域列出解析、比较、展开、轨迹、图形、TeX 和转换。计划项没有可执行规则，部分支持项须注明子域。能力矩阵不能替代规则测试。

## 研究记录与范围限制

`src/research.ts` 定义研究记录，`gog research` 读取它们。每条记录列出公开来源、待核查主张、复现条件、首次差异、证明缺口和核查清单，与可执行样例分开维护。

运行时仅支持 BM4 一行子域，因此三行、四行案例受阻于 `bms/out-of-domain`。读取受阻记录本身仍可成功。需要可复现见证或明确被反驳的命题，才能标记数学反例。BMZ 的定义和版本顺序核实前不纳入记录。

产品不提供 GUI 或交互工作台。Lean 与终止性证明独立于产品构建、运行和发布。解析或展开不会自动触发跨体系比较，有限观测不能推出增长强度。
