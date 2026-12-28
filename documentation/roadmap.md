# 交付验收标准

## 第一阶段：基础功能可用（已完成）

- 以有限整数和 ε₀ 以下的 CNF 为基线，为 BM4 一行子域明确声明版本和适用域。
- 同体系比较和基本列均有独立预期样例。
- 预算耗尽有独立报告，退出码为 3。已有规则不适用时报告 `not-applicable`，缺少判定规则时报告 `undecided`。
- 构建后的 CLI 能复现官网样例。

## 第二阶段：跨体系操作可用（已完成）

每条桥都声明适用域和保持的关系。以下按覆盖范围列出验收对象：

- 有限序数：`bridge/nat-to-cnf@1`、`bridge/cnf-to-nat@1`；零行矩阵子域上的 `bridge/nat-to-bms@1`、`bridge/bms-to-nat@1`。
- 规范一行原始序列：`bridge/bms-to-cnf@1` 和 `bridge/cnf-to-bms@1`，使高度一行 BM4 子域可通过序数桥与 CNF、Veblen 和 BOCF 比较。
- PrSS 规范原始序列：`bridge/prss-to-cnf@1` 和 `bridge/cnf-to-prss@1`，仅覆盖项偏移一后恰好为 Fish 分析器规范原始序列的片段；直接接入 `conv`、`cmp`、`rank` 与增长求值，非规范词不获得序数值。
- CNF 与其他序数项：`bridge/cnf-to-veblen@1`、`bridge/veblen-to-cnf@1`、`bridge/cnf-to-bocf@1`、`bridge/bocf-to-cnf@1`、`bridge/cnf-to-mocf@1`、`bridge/mocf-to-cnf@1`。
- Veblen 直连：`bridge/veblen-to-bocf@1`、`bridge/bocf-to-veblen@1`、`bridge/veblen-to-mocf@1` 和 `bridge/mocf-to-veblen@1`。早期六个体系的每个无序对都有可执行路径。Madore 直连还覆盖 `φ_1` 和部分有限高下标的 Veblen 不动点，超出仅依赖 ε₀ 以下 CNF 的范围。
- 树与遗传进位表示：`bridge/cnf-to-hydra@1`、`bridge/hydra-to-cnf@1`、`bridge/cnf-to-goodstein@1` 和 `bridge/goodstein-to-cnf@1`。两者接入已有矩阵，无须改变原规则。
- `bridge/pss-to-bocf@1` 只执行转换，单列验收，不声明保序。转换请求默认要求序数保持，因此该桥只在显式要求 `image` 时执行。

跨体系 `cmp` 和 `conv` 支持多步路径，报告须保留完整桥接链。未注册路径时以 `bridge/unregistered` 报告无法判定；已有路径但输入超出适用域时报告 `bridge/out-of-domain`。

独立样例用同一个有限值覆盖 `nat`、`cnf`、`bms`、`veblen`、`bocf`、`mocf`、`hydra`、`goodstein` 的 64 个有序对；同一个 `ω^ω` 覆盖七个序数体系的 49 个有序对。各对的增长强度均保持无法判定。[引擎测试](../projects/googology.rs/crates/googology/tests/engine.rs) 另固定三个域外案例。具体路径见[跨体系覆盖](support.md#跨体系覆盖)。

## 第三阶段：记号扩展可用（已完成）

新体系需要自带版本化规则、参考样例、能力声明和必要的桥接。接入不要求重写已有体系。官网分开展示已实现规则和外部研究主张。

### Kirby–Paris Hydra

`hydra` 支持 ε₀ 以下的树，声明 `hydra/syntax@1`、`hydra/order@1`、`hydra/fundamental-sequence@1`、`hydra/ordinal-value@1`、`hydra/normalize@1` 和确定性步骤 `hydra/step@1`。它通过 `hydra-to-cnf@1`、`cnf-to-hydra@1` 与 CNF 双向转换，可在共同域上与此前六个体系比较。

### Goodstein 遗传进位表示

`goodstein` 的规则包括 `goodstein/syntax@1`、`goodstein/order@1`、`goodstein/ordinal-value@1`、`goodstein/normalize@1` 和确定性步骤 `goodstein/step@1`。在 ε₀ 以下的声明域内可双向桥接 CNF，与各体系比较。单步操作属于推导，不作为基本列提供；有界序列记录现可经 `diagram.reduction(trace)` 或 `gog draw ... --kind expansion --steps <n>` 绘制为 `mode=steps` 的步进链，边标签使用步号 `#n`，不绘制基本列指标，也不把步数上限当作数学停机。Hydra 的规则斩首同样进入该步进模式，与基本列展开图分开记录规则。

### 二元序列

`pss` 支持约化的二行二元序列，声明 `pss/syntax@1`、`pss/order@1`、`pss/fundamental-sequence@1`、`pss/normalize@1` 及相应能力。`pss_reduce` 实现来源第 6.5 节的 `Red`。`pss_trans.rs` 实现第 7.3 节的 `Trans` 和 `Mark`，含非约化项的第 5 条：在保护条件下重复应用 `Red`，直至进入约化域。

`pss-to-bocf@1` 仅支持转换。更广的约化域尚未证明保序，跨体系 `compare` 和推导层报告 `bridge/out-of-domain`。默认 `conv` 请求也因此报告 `bridge/image-only`，只有显式要求 `image` 关系时才返回转换像。尚未注册序数值，保序子域仍待确定。

### 0-Y 数值词

`0-y` 支持以 1 开头的正整数词，声明 `0-y/syntax@1`、`0-y/order@1`、`0-y/fundamental-sequence@1` 和 `0-y/normalize@1`。比较按书写词的字典序。展开按逐行差分重建 BM4 矩阵带，复制末列活动行选中的块，删去待处理末列并读回数值，与 Lean `Googology/Y/Zero.lean` 的 `mountain`、`grow` 和 `word` 对应。

形式化的标准生成域由种子 `[1,h+1]` 和同一指令归纳生成。产品接受所有首项为 1 的正整数词，不判定生成域成员，不在域外声称终止，也不注册序数值或转换桥。超过 100000 行或 100000 列的矩阵带返回 `0-y/too-large`。

### 增长层级求值

`fgh@1`、`hardy@1`、`sgh@1` 按有限指标求快增长、Hardy 和慢增长层级的值。优先使用 ε₀ 以下的 CNF 表示，其次使用 Buchholz、Madore 或直接使用 Veblen 项。有保序桥的系统可在适用域内进入推导层。没有可数基本列的不可数极限会得到明确报告。层级求值不增加新记号，也不判定增长强度。

### 官网与产品范围

官网支持页已发布十三个体系、操作矩阵、23 条桥和 93 个已实现的规则 ID，另设外部研究主张章节。各扩展均提供独立能力与规则身份，无须改写原体系。除 BM4 一行子域、Kirby–Paris Hydra、Goodstein 遗传记号、0-Y 与 PrSS 外，1-Y 和 ω-Y 数值词现已提供官方有限数值展开、字典序记法比较、独立规则/错误码、紧凑深渊图示与记录驱动的块图；ω-Y 同时实现官方 `legBasedAscension=true` 显式变体（规则 `w-y/fundamental-sequence@2`），与默认 `@1` 分开记录；两者均不声明序数解释、标准域成员性或终止性。绘图侧已按深渊图整改统一为 `abyss` 入口：数字本身作节点，保留原始列位与深度层次，BMS/0-Y 支持原位 `numbers`/`matrix` 切换；块图改为对齐的输入、副本与输出三行并只标出非零增量；绘图窗口限 32 列/24 切片并报告真实总数与裁剪窗口，计算停止不被显示裁剪覆盖。运行记录保存与回放已补全 BMS 父列、块宽、候选列、增量和新增列等字段，篡改任一字段都会报告不匹配。研究账本的三行提升案例已更新：有限 BM4 引擎在指标 2 上算得 `(2,1,0)→(3,2,0)→(4,3,0)` 的复制族与升迁格，对应序数标定仍未证明。

## 不在验收范围内的事项

产品不提供 GUI 或交互工作台。Lean、良序及终止性证明独立于构建、运行和发布。有限观测不能证明增长强度、良序性或终止性。
