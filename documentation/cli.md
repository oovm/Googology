# CLI 接口约定

[命令注册与报告映射](../projects/googology.ts/packages/googology/src/cli.ts)由 TypeScript 维护。CLI 解析参数、调用 SDK 或原生服务、选择输出格式并设置退出码。比较、正规化、展开和预算消耗由 Rust 核心决定。修改接口时，先确定改动属于哪一层，再核对对应报告和退出码。

## 从参数到报告

1. WAE 的 `actionCtx` 取得位置参数和选项，`guard` 统一处理异常。[operand.ts](../projects/googology.ts/packages/googology/src/operand.ts) 负责分离体系与项，`parseInput` 把结果交给 `parseTerm`。单项或左操作数缺少体系时返回 `input/system-required`。比较时，右操作数未指明体系且没有 `--system`，会继承左项的体系。
2. [systems.ts](../projects/googology.ts/packages/googology/src/systems.ts) 提供类型化操作。[service.ts](../projects/googology.ts/packages/googology/src/service.ts) 提供 CLI 所需的原生报告。修改字段时同时核对 [types.ts](../projects/googology.ts/packages/googology/src/types.ts)、命令的映射函数以及文本和 JSON 两条输出路径。
3. 业务结果由各命令的渲染函数或 `fsExit` 决定退出码。抛出的 [GoogologyError](../projects/googology.ts/packages/googology/src/errors.ts) 由 `guard` 写入标准错误。两条路径分别测试，不能通过解析显示文本判断结果。

## 计算命令

| 命令 | 调用与映射 | 需要保持的语义 |
| --- | --- | --- |
| `cmp` | `compare(..., { details: true })` → `renderCompare` | 省略种类时使用原生比较。跨体系时保留转换路径和规则依据，记号次序只在同体系内比较。 |
| `rank` | `service.rank` → `mapRank` → `renderRank` | `nat` 默认取 `finite-size`，其余默认取 `ordinal-order`。核心的 `undecided` 映射为 `undetermined`；区间的上下界分别附依据。 |
| `fs` | `service.fs` → `mapFs` → `fsExit` | 对同一输入递增指标，逐次传递剩余预算。保留第一条停止报告，随即结束。`--leg-based-ascension` 只对 `w-y` 有效并选择规则 `w-y/fundamental-sequence@2`，其他体系传入返回非法参数错误。 |
| `step` | `service.step` → `mapStep` → `renderStep` | 执行一步确定性推导。九头蛇按书写树解析（`hydra.parse`），保留字面形状；`--copies` 只适用于九头蛇，默认 1。状态为 `stepped`、`finished` 或 `not-applicable`；前两者退出码 0，后者退出码 1。 |
| `trace` | `hydra.battle` / `goodstein.sequence` → `mapTrace` → `renderTrace`、`toDerivationTraceRecord` | 运行有限步推导轨迹。`--max-steps` 默认 100，范围 1–10000；只接受有确定性推导器的九头蛇与 Goodstein，其他体系返回 `rule/not-applicable`。轨迹完成或达到步数上限都以 0 退出并在 `reason` 中区分。`--out <path>` 把带 `schema: 1` 的推导记录写成格式化 JSON（至少一条已展开步骤）；`--json` 仍输出原轨迹 JSON，仅 `--out` 且非 `--json` 时打印 `wrote <path>`。 |
| `fgh`、`hardy`、`sgh` | 同名 SDK 函数 → `renderGrowth` | 分别计算快增长、Hardy、慢增长层级的一个值。保留层级、指标、序数和桥接依据。单点求值不能判定增长率的最终支配关系。 |
| `conv` | `service.convert` → `mapConvert` → `renderConvert` | `--to` 必须指向已注册体系。默认要求序数保持，`--require image` 接受构造像。`prss` ↔ `cnf` 只在规范原始序列片段上转换，非规范词返回 `bridge/out-of-domain`（如 `1,1,2` 提示规范词 `1,2`）。成功时使用目标体系和正规化结果，保留 `bridge` 与 `bridges`；未转换的报告映射为 `undetermined`。 |

`kindOption` 负责把 `size`、`ordinal`、`growth`、`notation` 和 `lexicographic` 等别名映射为比较种类。修改比较种类时，核对[适用域和桥接条件](rules.md)。支持转换并不自动意味着保序。

`fs` 和三种层级求值的默认指标为 0，默认预算为 8192。`fs` 的 `--steps` 默认为 1，不能小于 1。`--index` 按 `bigint` 解析，可到 `u64` 上限；JSON 输出把精确整数写成十进制字符串。JSON 形状取决于**实际返回的报告数**：一条输出对象，多条输出数组。请求三步但第一步即停止时仍是对象。

## 图形、样例和元数据

| 入口 | 维护位置 | 回归检查 |
| --- | --- | --- |
| `draw` | [diagram.ts](../projects/googology.ts/packages/googology/src/diagram.ts)、`drawLayers`、`drawExpansion`、`drawBlock` | 默认深渊图 `abyss` 与山脉图 `mountain` 都接受 `bms`、`pss`、`prss`、`0-y`、`1-y` 和 `w-y`；数字本身是节点，保留原始列位与深度层次，竖腿和斜腿连接父项。`--track` 按从 0 起算的列号追踪；`--view` 只用于 `0-y` 与 `bms` 的 `numbers`/`matrix` 原位对读，其他体系传入 `view` 返回 `diagram/invalid-option`。块记录图消费 `--record` 指向的已保存记录，或按 `--index <n>` 直接采样术语取得块记录，以对齐的输入、副本和输出三行绘制，输入行区分好/坏/删除列，非零增量标在受影响的副本格旁；直接采样不把绘制重新当作一次展开推理。`--leg-based-ascension` 可配合 `w-y` 的基本列与块图入口，规则版本随之记为 `@2`；只允许 `--kind expansion|block` 且仅限 `w-y`。基本列模式采样同一项并支持 `--take` 或 `--indices <i,j,...>`；`--index <n>` 保持 `u64` 精确值并作为单指标采样。连续模式将结果作为下次输入，使用一个 `--index` 与 `--take`；`--trace-out <path>` 仅配合 `--kind expansion` 和显式 `--mode continuous`，在构造连续轨迹后以格式化 JSON 写出 `schema: 1` 的 `ExpansionTraceRecord`（观察下标为精确十进制 `u64` 字符串），可与 `--take`、`--index`、`--budget`、`--leg-based-ascension`、`--out`、`--json` 搭配，不能与 `--trace`、`--steps`、`--record`、`--indices`、`--view`、`--track` 组合。`nat` 和 `goodstein` 没有基本列规则，未给 `--steps` 的展开图返回 `diagram/unsupported`。`--steps <n>` 仅配合 `--kind expansion` 和 `goodstein`/`hydra`：运行有界推导记录（Goodstein 序列或 Hydra 战斗），再把已记录步骤交由 `reduction(trace)` 绘制；此时输出 `mode=steps`，边标签为 `#1`、`#2`…，规则只列实际步骤使用的 `goodstein/step@1` 或 `hydra/step@1`，不能与 `--index`、`--indices`、`--mode`、`--record`、`--trace`、`--take`、`--budget` 组合；步数上限不是数学停机，不画停止标记。`--trace <path>` 仅配合 `--kind expansion`，统一读取两类 `schema: 1` 记录：对象含 `start` 时按 `gog trace --out` 保存的推导记录解析，含 `source` 时按 `--mode continuous --trace-out` 保存的连续展开记录解析；两类记录都先做严格结构与链式校验，再仅消费记录重画（推导链输出 `mode=steps`，连续链输出 `mode=continuous` 并保留记录中的观察下标标签），不调用 `sequence()`/`battle()` 或基本列重算；不能与 `--steps`、`--record`、`--index`、`--indices`、`--mode`、`--take`、`--budget`、`--trace-out` 组合，位置项与 `--system` 必须与记录的体系及起点/源项一致，其他形状、缺字段、断链、跳号、错误规则或篡改字段均返回 `diagram/invalid-option`。图形消费已有记录，保留 `summary.stop` 与 `summary.truncated`：计算停止（规则不适用、预算耗尽、取消、资源上限）用短停止标记，与显示裁剪分别标记；列或切片被裁剪时默认不高亮可见末列，并标明显示窗口不是真实末列。计算停止与裁剪同时发生时保留计算 stop 的 code 与消息，并追加裁剪说明。`--sampling-out <path>` 仅配合 `--kind expansion` 与显式 `--mode fundamental-sequence`，在正常计算并生成取样图后写出格式化 `schema: 1` 的 `SamplingRecord`（条目观察下标与快照中的 `copies` 为规范十进制 `u64` 字符串，保留顺序与重复指标）；可与 `--take`、`--indices`、`--index`、`--budget`、`--leg-based-ascension`、`--out`、`--json` 搭配，不能与 `--steps`、`--record`、`--trace`、`--trace-out`、`--view`、`--track`、`--sampling` 组合，图生成或记录校验失败时不写出残缺文件。`--sampling <path>` 仅配合 `--kind expansion`，先以 `parseSamplingRecord` 做严格结构与规则身份校验，再只消费记录重画基本列取样图（`mode=fundamental-sequence`，保留记录中的指标标签、规则、停止节点与 `truncated`），不调用 `sample()` 或任何基本列规则；不能与 `--steps`、`--record`、`--trace`、`--trace-out`、`--sampling-out`、`--indices`、`--index`、`--mode`、`--take`、`--budget`、`--leg-based-ascension` 组合，位置项与 `--system` 必须与记录的体系及 `source` 一致，缺字段、非法下标、错误规则、未知规则或篡改结构均返回 `diagram/invalid-option`。 |
| `example` | [examples.ts](../projects/googology.ts/packages/googology/src/examples.ts)、[独立预期](../projects/googology.ts/packages/googology/examples/) | 核对 `result.json`、`formula.tex` 和 SVG。TeX 片段不带数学环境分隔符。 |
| `research` | [研究记录](research.md)、[research-figure.ts](../projects/googology.ts/packages/googology/src/research-figure.ts) | 只输出记录中已有的证据。三行提升案例已由有限 BM4 引擎在指标 2 上计算复制列族与升迁格；复制模型示意图不是实际展开轨迹，序数主张仍未证明；没有复现的差异不填 `firstDivergence`。 |
| `catalog`、`support` | [记号目录](catalog.md)、[支持矩阵](support.md) | 方案状态、版本和子域必须一致。目录收录不代表可执行。 |
| `systems`、`rules`、`version` | [systems.ts](../projects/googology.ts/packages/googology/src/systems.ts) | 核对绑定实际返回的体系、桥、规则版本与适用域，避免另存一份常量表。 |

`gog draw w-y:1,6,30,155,575,1046,867` 默认向下画深渊图，加 `--kind mountain` 则向上画山脉图。图上行标从 `1` 读至 `ω`、`ω×2` 等。`--json` 中 `kind` 记录方向，两个方向均从 `abyss.lanes.rows[].label` 读取显示行标，`index` 仍为原切片地址。

`draw` 默认将 SVG 写到标准输出。`--out` 负责文件写入，`--json` 使标准输出改为摘要。两者同时使用时应能同时得到 SVG 文件与可解析的 JSON。绘图成功即返回 0，即使图中记录了展开停止。`--mode`、`--budget`、`--index` 和 `--indices` 按图种限制：`--mode` 与 `--indices` 只用于 `--kind expansion`；`--kind abyss` 与 `--kind mountain` 不接受指标或模式；`--kind block` 接受 `--index`/`--budget` 但拒绝 `--indices` 与 `--mode`；`--leg-based-ascension` 只用于 `w-y` 且仅配 `--kind expansion|block`。`--indices` 与 `--take` 互斥，连续模式只接受单个 `--index`。`--indices`、`--index` 与大整数指标在 JSON 中按十进制字符串输出，不经过 `Number` 截断。`--sampling` 与 `--sampling-out` 只用于 `--kind expansion`：前者只回放已保存的 `SamplingRecord`，后者保存由基本列采样产生的记录且必须显式指定 `--mode fundamental-sequence`。

## 退出码与本地化

| 码 | 正常报告 | 异常路径 |
| --- | --- | --- |
| 0 | 判定、求值、观测或渲染成功 | 无 |
| 1 | 当前规则无法判定、基本列不适用等 | `rule/*`、`native/error`、`internal` 及非领域异常 |
| 2 | 无 | 用法错误、非法参数、未知体系及其他输入错误 |
| 3 | 基本列的 `budget-exhausted` 或层级求值的 `budget_exhausted` | `budget/exhausted` |

新增错误码时核对 `errorKeys`、`exitCode`、[中文资源](../projects/googology.ts/packages/googology/locales/zh-CN/cli.json)和[英文资源](../projects/googology.ts/packages/googology/locales/en-US/cli.json)。错误码和结构化参数是程序接口，展示语言可以改变。特别注意：返回一份无法转换的报告与抛出域外错误经过不同路径，不能统一改成同一退出码。

## 回归用例

先按[开发指南](development.md)构建原生模块和 TypeScript 包，运行[冒烟测试](../projects/googology.ts/packages/googology/tests/smoke.test.ts)。涉及命令映射时，再从构建后的 CLI 核对以下场景。检查标准输出、标准错误和进程退出码，避免只对比本地化文本。

| 输入 | 预期 |
| --- | --- |
| `gog cmp nat:5 100 --json` | 右项继承 `nat`，左项较小，退出码 0 |
| `gog cmp bms:"(0)(1)" cnf:ω --json` | 规范一行原始序列经桥接与 ω 相等，退出码 0 |
| `gog fs bms:"(0)(1)(2)" --index 0 --steps 3 --json` | 三条结果依次为 `(0)(1)`、`(0)(1)(1)`、`(0)(1)(1)(1)`，退出码 0 |
| `gog fs cnf:0 --steps 3 --json` | 一条停止报告，退出码 1 |
| `gog fs cnf:ω --steps 0` | 标准错误含 `cli/invalid-number`，退出码 2 |
| `gog step 'hydra:(()(()))' --copies 2 --json` | 书写树一步砍伐得到 `(()()()())`，保留砍伐前后序数，退出码 0 |
| `gog step goodstein:'g[2](ω + 1)' --json` | 得到 `g[3](ω)`，退出码 0 |
| `gog step cnf:1 --json` | 报告 `not-applicable`，退出码 1 |
| `gog trace goodstein:'g[2](ω + 1)' --max-steps 2 --json` | 两条轨迹项，首项 `g[3](ω)`，`reason` 为 `step-limit`，退出码 0 |
| `gog trace goodstein:'g[2](ω + 1)' --max-steps 2 --out trace.json` | 写出 `schema: 1` 推导记录，标准输出 `wrote trace.json`，退出码 0 |
| `gog trace cnf:1` | 标准错误含 `rule/not-applicable`，退出码 1 |
| `gog draw cnf:ω^2 --kind expansion --indices 2,9007199254740993 --budget 1000 --json` | 两条采样指标精确保留为 `"2"` 与 `"9007199254740993"`，退出码 0 |
| `gog draw goodstein:"g[2](ω + 1)" --kind expansion --steps 2 --json` | `mode=steps`，三节点两条 `#n` 边，规则含 `goodstein/step@1`，退出码 0 |
| `gog draw goodstein:"g[2](ω + 1)" --kind expansion --trace trace.json --json` | 从保存的推导记录回放相同步进链，不重新推导，退出码 0 |
| `gog draw cnf:"ω^2" --kind expansion --mode continuous --take 4 --index 2 --trace-out expansion-trace.json --out chain.svg --json` | 写出 `schema: 1` 连续展开记录（`index` 为 `"2"`）与连续图，退出码 0 |
| `gog draw cnf:"ω^2" --kind expansion --trace expansion-trace.json --json` | 仅消费连续记录回放，`mode=continuous`，与直接连续图摘要和 SVG 一致，退出码 0 |
| `gog draw cnf:"ω^2" --kind expansion --mode fundamental-sequence --indices 2,7 --sampling-out sampling.json --out sampling.svg --json` | 写出 `schema: 1` 取样记录与取样图（指标 `"2"`、`"7"`），退出码 0 |
| `gog draw cnf:"ω^2" --kind expansion --sampling sampling.json --json` | 仅消费取样记录回放，`mode=fundamental-sequence`，与直接取样图摘要和 SVG 一致，退出码 0 |
| `gog draw cnf:"ω^2" --kind expansion --sampling sampling.json --mode fundamental-sequence` | `--sampling` 与重算选项互斥，标准错误含 `diagram/invalid-option`，退出码 2 |
| `gog draw hydra:"(()(()))" --kind expansion --steps 2 --json` | `mode=steps`，规则含 `hydra/step@1`，不混入基本列规则，退出码 0 |
| `gog draw goodstein:"g[2](1)" --kind expansion` | 未给 `--steps` 时标准错误含 `diagram/unsupported`，不猜测基本列，退出码 2 |
