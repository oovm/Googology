# 记号支持矩阵

`gog support` 按操作列出能力。每项能力必须绑定规则版本和适用域，支持范围以实际可执行的操作为准。

本矩阵的冻结账本是 [features.json](features.json)。它逐体系记录版本、适用域、可用操作、规则 id、代表性样例、域外拒绝与独立 oracle，并由 `googology/tests/features.rs` 和 `packages/googology/tests/features.test.ts` 对照实时注册表逐项执行。注册表、文档或行为任何一侧漂移都会使测试失败。研究结论、证明工作树和计划中的体系不写入账本。

## 操作

| 操作 | 含义 |
| --- | --- |
| `parse` | 解析或构造项 |
| `compare` | 按指定规则版本判定记号次序 |
| `expand` | 展开极限项或给出基本列 |
| `trace` | 提供父列、复制区域、副本数和新增列 |
| `diagram` | 根据已有记录绘制深渊图（abyss）、展开图或分层块记录图 |
| `tex` | 返回 TeX 片段 |
| `convert` | 转换到其他记号体系，声明所保持的关系 |

状态为 `supported`（支持）、`partial`（部分支持）、`planned`（计划中）和 `not-supported`（不支持）。部分支持项必须列出子域。计划项尚无可执行规则；只能解析或渲染的记号另列，不计入展开支持。

## 各体系的实现范围

| 记号 | 批次 | 能力和限制 |
| --- | --- | --- |
| `nat` | 基础 | 解析、比较、TeX 和有限序数桥接。 |
| `cnf` | 基础 | 解析、比较、展开、轨迹、展开图、TeX 和有限序数桥接。 |
| `veblen` | 已实现 | 二元 Veblen 正规形的解析、比较、序数排名、极限项基本列、展开图及适用域内的桥接。 |
| `bms` | 首批 | 默认指 BMS4。第 1 版运行规范一行原始序列：`rank` 只对零行矩阵和该子域提供精确值，可桥接到 ε₀ 以下的 CNF。第 2 版接受至多 16 行的多行标准形并按官方方程展开，比较只声明字典序 `notation-order`；多行排名未定、桥接拒绝；深渊图支持单行与多行矩阵，展开图与块记录图也可用。非标准矩阵一律拒绝。 |
| `bm33` | 首批 | 计划中；单独定义规则版本，不能与 BMS4 混用。 |
| `0-y` | 首批 | 0-Y 数值词，首项为 1。支持解析、字典序比较和数值块复制展开；未注册序数值，排名无法判定，没有转换，提供深渊图、展开图与块记录图。 |
| `bocf` | 首批 | Buchholz ψ_ν，ν ≤ ω，含奇异极限 Ω_ω。支持解析、比较、排名、TeX 和共终度为 ω 时的六条基本列规则；不可数共终度返回不适用。展开图只覆盖共终度为 ω 的可用展开。ε₀ 以下仅含 ψ_0 的项可桥接到 CNF。 |
| `mocf` | 首批 | ε_{Ω+1} 以下的 Madore ψ。支持解析、比较、排名、TeX 和来源规则 1 至 8、10、11；不可数共终度不适用。展开图只覆盖共终度为 ω 的可用展开。CNF 桥覆盖 ε₀ 以下纯 ω^β 项；Veblen 直连桥覆盖可数的 ω 幂项与 ψ 项之和，以及参数为同次有限 Ω 幂之和的 ψ 项。 |
| `hydra` | 首批 | ε₀ 以下的 Kirby–Paris Hydra。支持解析、比较、排名、TeX、序数基本列、基本列展开图与记录驱动的斩首步进链、严格降低序数的斩首步骤、有界战斗轨迹和双向 CNF 转换。 |
| `goodstein` | 首批 | ε₀ 以下的 Goodstein 遗传进位表示。支持解析、比较、排名、TeX、严格降低序数排名的单步推导、有界序列轨迹、记录驱动的步进链图和双向 CNF 转换；无基本列，也不把步进链画成基本列展开。 |
| `pss` | 首批 | 约化二行二元序列。支持解析、字典序比较和来源第 5.3 节的基本列；提供深渊图、展开图与块记录图。只有递归 `P` 分量均已约化且像为标准项时，才支持 `pss-to-bocf` 转换。未注册序数值，排名无法判定。 |
| `prss` | 首批 | 标准原始序列：首项为 1，后续每项为正整数且不超过前一项加一。支持解析、字典序比较、最近父规则基本列，以及深渊图、展开图和块记录图。非空项偏移一后恰好为 Fish 分析器规范原始序列的片段可经 `prss-to-cnf` / `cnf-to-prss` 转 CNF、排名并参与跨体系比较与增长求值；非规范词不获得序数值，跨体系与转换返回 `bridge/out-of-domain`。 |
| `1-y` | 第二批 | 以 1 开头的正整数值词，按官方 whYmountain 山脉构造、对角坏根与 Mt.Fuji 数值规则展开。支持解析、字典序记法比较、基本列、深渊图、展开图与块记录图；不声明序数解释、标准域成员性或终止性。 |
| `w-y` | 第二批 | 以 1 开头的正整数值词，按官方 StudyAndExpandSequence 两套设置展开：默认 `legBasedAscension=false`，显式选择 `legBasedAscension=true` 使用独立规则版本 `@2`。支持解析、字典序记法比较、基本列、深渊图、展开图与块记录图；不声明序数解释、标准域成员性或终止性。 |
| `zss-hydra`、`projection` | 第二批 | 计划中。 |
| `upms`、`tbms`、`iii-y` | 实验 | 计划中，均与已实现体系分开登记。 |

图种可用性以 [features.json](features.json) 的 `diagrams` 账本为准：`abyss` 图覆盖 `bms`、`pss`、`prss`、`0-y`、`1-y`、`w-y`，统一以数字本身作节点，保留原列位与深度层次，竖腿和斜腿连接父项。BMS 与 0-Y 支持原位切换 `numbers`/`matrix` 读法与 `track`，其他体系传入 `view` 返回 `diagram/invalid-option`。有基本列规则的体系提供展开图（`bocf`、`mocf`、`pss`、`0-y`、`1-y`、`w-y` 为部分覆盖）；`hydra` 另有规则斩首的记录驱动步进链，`goodstein` 仅提供规则步进链（`expansion` 标记为部分覆盖）。步进链使用 `mode=steps` 与 `#n` 步号标签，不冒充基本列指标 `[i]`，也不把步数上限画成数学停机。块记录图覆盖 `bms`、`pss`、`prss`、`0-y`、`1-y`、`w-y`，以对齐的输入、副本和输出三行呈现，保留好/坏/删除列及非零增量；`w-y` 的块图按所选设置标明 `w-y/fundamental-sequence@1` 或 `@2`。没有对应图种时 API 返回 `diagram/unsupported`，不猜测形状。

推导记录可与图一起保存：`DerivationTraceRecord` 带 `schema: 1`，由 `toDerivationTraceRecord` 生成，`parseDerivationTraceRecord` 与 `diagram.reduction` 共用严格校验，只接受 `goodstein`/`hydra`、匹配已安装版本且非空的 `ruleset`、非空步骤、从 1 连续递增的步号、首尾衔接的 `from`/`result`、`text === result`、`status === "expanded"` 与对应的 `*/step@1` 规则身份；`finished` 必须与 `reason === "finished"` 一致。校验只检查结构与链式关系，不解析项也不重跑数学规则；`gog draw --trace` 与 Rust 展示层只消费通过校验的记录，篡改或断链返回 `diagram/invalid-option`。

连续展开记录以 `schema: 1` 保存为 `ExpansionTraceRecord`，由 `toExpansionTraceRecord` 从 `ExpansionTrace` 生成，观察下标 `index` 以无前导零的规范十进制 `u64` 字符串保存；`parseExpansionTraceRecord`、`diagram.reduction` 与 Rust 展示层共用同一套连续性校验。记录只接受已安装且具有基本列规则的体系（拒绝 `nat` 与 `goodstein`）、等于已安装版本的 `ruleset`、非空 `source` 与非空步骤、全链一致的观察下标，以及首步 `from === source`、后续 `from` 衔接上一步 `result` 的链式关系；`expanded` 步必须带非空 `result` 和已注册的该体系 `*/fundamental-sequence@*` 规则，停止状态（`not-applicable`、`budget-exhausted`、`cancelled`、`resource-limit`）只能位于末步且不得带 `result` 或 `rule`。校验只检查结构、链式关系与规则注册身份，不解析项也不重跑基本列；`gog draw --mode continuous --trace-out` 保存记录，`gog draw --trace` 按 `start` 或 `source` 区分两类记录并仅消费已保存记录重画。`w-y` 的 `legBasedAscension` 记录可引用 `w-y/fundamental-sequence@2`，其 `ruleset` 仍固定为已安装的 `w-y@1`。

基本列取样记录以 `schema: 1` 保存为 `SamplingRecord`，由 `toSamplingRecord` 从 `Sampling` 生成，`parseSamplingRecord`、`diagram.expansion(record)` 与 Rust 展示层 `samples_figure` 共用校验边界。顶层锁定已安装且具有基本列的体系（拒绝 `nat`/`goodstein`）、当前 `system@version` 的 `ruleset`、非空 `source`、布尔 `truncated` 与条目数组（空条目必须带 `stop`）；条目 `index` 为规范十进制 `u64` 字符串并保留原顺序与重复值，`term` 与 `rule` 非空，`rule` 必须是该体系已注册的 `*/fundamental-sequence@*` 规则。可选 `bms`/`y`/`block` 快照按公开结构逐字段校验，`copies` 等大整数同样保存为规范十进制字符串；`stop` 的 `code` 仅允许 `budget/exhausted`、`rule/not-applicable`、`operation/aborted`、`resource/output-limit`，`message` 非空，`atIndex` 若存在须为规范 `u64` 字符串。校验只检查结构、下标、快照形状与规则身份，不解析项、不重算基本列，也不证明推导正确；`gog draw --mode fundamental-sequence --sampling-out` 保存记录，`gog draw --sampling` 仅消费记录重画，冲突、体系/源项不符或篡改均返回 `diagram/invalid-option`。`w-y` 的 `legBasedAscension=true` 条目可携带 `w-y/fundamental-sequence@2` 与块快照 `rule`，其 `ruleset` 仍为 `w-y@1`；BMS 多行条目可携带 `bms/fundamental-sequence@2`。

## 展开验收条件

将展开能力标为 `supported` 前，须锁定规则版本与来源，按固定指标复现来源中的展开，记录父列、复制部分、副本数和新增列，并在超出适用域时返回类型化错误。

转换单独验收。必须说明保持的是同一步展开、次序关系，还是仅有候选序数对应。少数样例吻合不能证明整个域上的保序性。

## 推导层

`fgh@1`、`hardy@1` 和 `sgh@1` 分别计算快增长、Hardy 和慢增长层级。引擎优先使用 CNF 值，再尝试 Buchholz、Madore 或直接使用 Veblen。因此 `nat`、`cnf`、`bms`、`veblen`、`bocf`、`mocf`、`hydra`、`goodstein` 均可在各自的保序桥接域内进入推导层。存在 Buchholz 或 Madore 像时可处理超出 ε₀ 的项，桥接域外的 Veblen 下标可使用直接后端。

`pss` 到 Buchholz 只支持翻译，未声明保序，推导返回 `bridge/out-of-domain`。`0-y` 没有到序数体系的桥，推导层同样返回未定。数值限于 `u64`；溢出、递归过深、不可数极限没有可数基本列均单独报告。推导层不判定 `growth-strength`。

<a id="cross-system-coverage"></a>

## 跨体系覆盖

除 `pss` 与 `0-y` 外，上述八个已实现体系的任意有序对都有可执行比较路径。[引擎测试](../projects/googology.rs/crates/googology/tests/engine.rs) 中的 `every_ordered_system_pair_decides_a_shared_finite_value` 和 `every_ordinal_system_pair_decides_a_shared_omega_power` 验证转换后的同值比较：

- 有限序数 `3` 写作 `3`、`()()()`、`(()()())` 或 `g[4](3)`。包括八个同体系对在内，64 个有序对均可判定。
- `ω^ω` 在 `cnf` 和 `mocf` 中写作 `ω^ω`，在 `bms` 中为 `(0)(1)(2)`，在 `veblen` 中为 `φ(0,ω)`，在 `bocf` 中为 `ψ_0(ω)`，在 `hydra` 中为 `(((())))`，在 `goodstein` 中为 `g[2](ω^ω)`。七个序数体系的 49 个有序对均可判定。

`pss-to-bocf` 使用来源第 7.3 节的 `Trans` 和 `Mark`，例如 `(0,0)(1,0)` → `ψ_0(1)`、`(0,0)(1,1)` → `ψ_0(ψ_1(0))`。来源没有证明像上的次序能反映整个 `RTPS` 的原生字典序，所以该桥声明为 `image`，默认 `conv` 报告 `bridge/image-only`，只有显式选择 `image` 关系时才返回构造像。它不参与 `compare`，跨体系比较报告 `bridge/out-of-domain`。递归分量的约化要求见[规则表](rules.md)。

下表按无序对列出路径和共同适用域：

| 体系对 | 桥接路径 | 共同适用域 |
| --- | --- | --- |
| `nat`–`cnf` | `nat-to-cnf`, `cnf-to-nat` | 有限序数 |
| `nat`–`bms` | `nat-to-bms`, `bms-to-nat` | 零行矩阵 |
| `nat`–`veblen` | 经 `cnf` | 有限序数 |
| `nat`–`bocf` | 经 `cnf` | 有限序数 |
| `nat`–`mocf` | 经 `cnf` | 有限序数 |
| `cnf`–`bms` | `cnf-to-bms`, `bms-to-cnf` | ε₀ 以下规范原始序列 |
| `cnf`–`veblen` | `cnf-to-veblen`, `veblen-to-cnf` | ε₀ 以下仅含 `φ_0` 的项 |
| `cnf`–`bocf` | `cnf-to-bocf`, `bocf-to-cnf` | ε₀ 以下仅含 `ψ_0` 的项 |
| `cnf`–`mocf` | `cnf-to-mocf`, `mocf-to-cnf` | ε₀ 以下纯 `ω^β` 项 |
| `bms`–`veblen` | 经 `cnf` | ε₀ 以下规范原始序列 |
| `bms`–`bocf` | 经 `cnf` | ε₀ 以下规范原始序列 |
| `bms`–`mocf` | 经 `cnf` | ε₀ 以下规范原始序列 |
| `veblen`–`bocf` | `veblen-to-bocf`, `bocf-to-veblen` | 有限 Veblen 下标子域 |
| `veblen`–`mocf` | `veblen-to-mocf`, `mocf-to-veblen` | `φ_0`、`φ_1` 的参数仅含 `φ_0` 且低于 ε₀；有限 `k ≥ 2` 的 `φ_k(n)`；逆向接受可数序数之和及同次 Ω 幂参数 |
| `bocf`–`mocf` | 经 `cnf` | ε₀ 以下仅含 `ψ_0` 的项 |
| `nat`–`hydra` | 经 `cnf` | 有限序数 |
| `cnf`–`hydra` | `cnf-to-hydra`, `hydra-to-cnf` | ε₀ 以下全部序数 |
| `bms`–`hydra` | 经 `cnf` | ε₀ 以下规范原始序列 |
| `veblen`–`hydra` | 经 `cnf` | ε₀ 以下仅含 `φ_0` 的项 |
| `bocf`–`hydra` | 经 `cnf` | ε₀ 以下仅含 `ψ_0` 的项 |
| `mocf`–`hydra` | 经 `cnf` | ε₀ 以下纯 `ω^β` 项 |
| `nat`–`goodstein` | 经 `cnf` | 有限序数 |
| `cnf`–`goodstein` | `cnf-to-goodstein`, `goodstein-to-cnf` | ε₀ 以下全部序数 |
| `bms`–`goodstein` | 经 `cnf` | ε₀ 以下规范原始序列 |
| `veblen`–`goodstein` | 经 `cnf` | ε₀ 以下仅含 `φ_0` 的项 |
| `bocf`–`goodstein` | 经 `cnf` | ε₀ 以下仅含 `ψ_0` 的项 |
| `mocf`–`goodstein` | 经 `cnf` | ε₀ 以下纯 `ω^β` 项 |
| `hydra`–`goodstein` | 经 `cnf` | ε₀ 以下全部序数 |

64 个有序对的增长强度比较均返回 `undecided`，原因是 `rule/unavailable`。桥已注册但不适用于给定项时，返回 `undecided` 和 `bridge/out-of-domain`。测试 `ordinal_system_pairs_report_out_of_domain_on_unbridged_fragments` 固定了以下三个域外案例：

- `bocf ψ_0(Ω + 1)` 与 `veblen φ(ω,0)`；
- `mocf ψ(Ω+1)` 与 `veblen φ(2,ω)`；
- 单独的 `mocf Ω` 与 `veblen φ(2,ω)`。

`mocf ψ(0)` 和 `bocf ψ_0(ψ_1(0))` 现可经 `veblen` 判等。涉及 `nat` 的样例中，每个有限整数在数学上都有嵌入；检查域外案例时应区分序数一侧的表示限制和实现中的数值上限。

## 首批对照样例

- BMS4 与 BM3.3：固定相同矩阵，定位受规则差异影响的首个复制项。
- 0-Y 与 BMS：比对同一矩阵带的读数与展开输出。产品已实现 0-Y 数值词自身的重建、复制和读数；与 BMS 的桥接尚未注册，往返对照仍待共同域证明。
- BOCF 与 MOCF：记录提升样例和 Ω_ω 至 I_ω 的案例，区分折叠参数、折叠下标和外层操作的变化。
