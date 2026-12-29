# 数学规则与依据

每条规则都要声明版本、适用域和保持的性质。引擎没有隐式规则。跨体系桥接与具体记号的规则分开维护。

本文件的产品能力账本见 [features.json](features.json)：每个体系的版本、域、操作、样例与拒绝都由测试对照实时注册表执行，本文与账本不一致时以测试为准。

## 记号系统

<a id="nat-version-1"></a>

### `nat` 第 1 版：有限整数

- 适用域：十进制非负有限整数。
- 原生比较：`finite-size`。有限项不是极限项，不提供基本列。
- 序数值：对应的有限序数，结果精确。
- 规则：`nat/decimal@1`、`nat/size-order@1`、`nat/finite-ordinal@1`、`nat/normalize@1`。

<a id="cnf-version-1"></a>

### `cnf` 第 1 版：Cantor 正规形

- 适用域：ε₀ 以下的 Cantor 正规形。
- 原生比较：`ordinal-order`。支持基本列和精确序数值。
- 规则：`cnf/syntax@1`、`cnf/order@1`、`cnf/fundamental-sequence@1`、`cnf/ordinal-value@1`、`cnf/normalize@1`。

`ω` 也可写成 `w`。用 `^` 表示幂、`*` 或 `·` 表示系数、`+` 表示和，复合指数用括号包围。例如 `ω^2 + ω·2 + 7`、`ω^(ω^2+1)`。

<a id="veblen-version-1-binary-veblen-normal-form"></a>

### `veblen` 第 1 版：二元 Veblen 正规形

- 适用域：由小 Veblen 序数以下的 `φ_index(argument)` 主项构成的有限和。
- 原生比较：`ordinal-order`。对规定正规形中的极限项提供基本列，按 `veblen/ordinal-value@1` 给出精确值。
- 规则：`veblen/syntax@1`、`veblen/order@1`、`veblen/fundamental-sequence@1`、`veblen/ordinal-value@1`、`veblen/normalize@1`。

支持 `φ(α, β)`、`φ_α(β)`、`phi(α, β)`、`ω`、`ε`、十进制项和用 `+` 连接的和。例如 `φ(1,0)`、`φ(0,φ(1,0))`、`φ(0,2) + 7`。

正规化将主项排成非增顺序，消去不动点别名，例如将 `φ_0(φ_1(0))` 化为 `φ_1(0)`。参数 `β` 为极限时取 `φ_α(β[n])`；零下标后继参数沿用 CNF 的约定 `φ_0(β+1)[n] = φ_0(β)·(n+1)`；后继下标使用不动点迭代。

### `bocf` 第 1 版：Buchholz ψ，ν ≤ ω

适用域是 `Ω_0 = 1`、`ν ≤ ω` 的标准 Buchholz `ψ_ν` 项。`1 ≤ ν < ω` 时 `Ω_ν` 是第 `ν` 个不可数基数，`Ω_ω` 是奇异极限 `sup {Ω_n | n < ω}`。主项 `ψ_ν(α)` 必须满足 Buchholz 1986 年定义中的标准形条件 `α ∈ C_ν(α)`。

原生比较为 `ordinal-order`，精确序数值由 `bocf/ordinal-value@1` 给出。规则为 `bocf/syntax@1`、`bocf/order@1`、`bocf/fundamental-sequence@2`、`bocf/ordinal-value@1` 和 `bocf/normalize@1`。

**语法与比较。** 接受 `ψ_ν(α)` 或 `psi_ν(α)`、十进制有限项和加法。`ψ(α)` 表示 `ψ_0(α)`，`Ω` 表示 `ψ_1(0)`，`Ω_ν` 表示 `ψ_ν(0)`，`Ω_ω` 与 `ψ_ω(0)` 相同，`ω` 表示 `ψ_0(1)`。例如 `ψ_0(ψ_1(0))`（ε₀）、`ψ_0(ψ_1(0)+1)`、`ψ_0(ψ_1(ψ_1(0)))`（ζ₀）、`Ω_2`、`Ω_ω` 和 `Ω + 1`。

主项先比较下标，再比较参数；和按字典序比较。只有每个参数都属于自身闭包时，项才是标准形。`ψ_0(ψ_0(ψ_1(0)))` 仍表示 ε₀，但输入会被拒绝并返回 `bocf/non-standard-term`，不自动改写。下标超出可表示范围时报告 `bocf/out-of-domain`。

**基本列。** 和只展开最后一个主项；`ψ_ω(0)[η] = ψ_η(0)`；`ψ_ν(β+1)[η] = ψ_ν(β)·η`。共终度为 ω 的参数逐点展开为 `ψ_ν(β[η])`。参数的共终度对应更高基数时，按规则 6 迭代：由 `cof(β) = Ω_{μ+1}` 确定 `μ`，取 `γ[0] = Ω_μ`、`γ[η+1] = ψ_μ(β[γ[η]])` 和 `ψ_ν(β)[η] = ψ_ν(β[γ[η]])`。

观测指标直接使用 `η`，所以规则 4 在指标 0 时系数为零。`ψ_1(0)`、`ψ_1(ψ_1(0))` 等不可数共终度的项没有以 ω 为指标的基本列，返回 `rule/not-applicable`，不猜测近似值。

**桥接。** `cnf-to-bocf` 和 `bocf-to-cnf` 覆盖 ε₀ 以下仅含 `ψ_0` 的子域。`veblen-to-bocf` 和 `bocf-to-veblen` 还提供以下对应：

- 仅含 `φ_0` 的 `β` 满足 `φ_0(β) = ψ_0(β)`。
- 下标 1 使用 `φ_1(β) = ψ_0(Ω·(1+β))`，其中 `ψ_1(γ) = Ω·ω^γ`。
- `k ≥ 2` 且 `β` 有限时，`φ_k(β) = ψ_0(Ω^k(1+β))`。

因此 `veblen φ(2,0)` 与 `bocf ψ_0(ψ_1(ψ_1(0)))` 都是 ζ₀；`veblen φ(1,ω)` 与 `bocf ψ_0(ψ_1(1))` 都是 ε_ω。Veblen 下标大于 1 且第二参数无限，或 `ψ_0` 的参数既非初等项也非参数均为初等项的纯 `ψ_1` 之和时，比较返回 `undecided` 和 `bridge/out-of-domain`。

本版本只固定 `ν ≤ ω` 的片段，Mahlo 扩展、`Ω_ω–I_ω` 比较仍在计划中。

### `mocf` 第 1 版：ε_{Ω+1} 以下的 Madore ψ

**适用域。** 从 `{0, 1, ω, Ω}` 出发，依次对加法、乘法、幂以及参数满足 `ξ < α` 的 `ξ ↦ ψ(ξ)` 取闭包，得到 `C(α) = ⋃_n C_n(α)`。定义 `ψ(α) = min {β < Ω : β ∉ C(α)}`。标准项是 `Ω`、有限 `n ≥ 2` 的 `Ω^n`、`ω^β` 和 `ψ(β)` 等主项按非增顺序构成的和。`ω^β` 要求 `β < ω^β` 且 `β` 不是 `Ω` 的正有限倍；`ψ(β)` 要求 `β ∈ C(β)`。

**比较与标准形。** 原生比较为 `ordinal-order`。和按字典序比较，`Ω^m` 比较幂次，`ψ` 在标准参数上严格递增，因此比较参数，`ω^α` 比较指数。由 `Ω^n = ω^(Ω·n)` 和 `Ω = ω^Ω`，不同主项之间的比较归约为 `ω^α < Ω^n ⟺ α < Ω·n` 和 `ω^α < Ω ⟺ α < Ω`。

实现从语法判定 `β ∈ C(β)`：检查 `β` 中每个 ψ 的参数是否都严格小于 `β`。例如 `ψ(Ω)` 是标准项，但 `ψ(ψ(Ω))` 被拒绝，因为 `ψ(Ω) = ζ₀`，而 `Ω < ζ₀` 不成立。

**基本列。** 观测指标为 `η`。规则如下：

- 和展开最后一个主项。`ω^β` 的极限指数用规则 2，后继指数用规则 3。
- `ψ(0)` 和 `ψ(β+1)` 迭代 `x ↦ ω^x`。极限参数的 `ψ(β)` 在 `cof(β)=ω` 时用规则 10，在 `cof(β)=Ω` 时按规则 11 取 `ψ(β[ψ(β)[n]])`。
- `Ω^β` 对后继指数用规则 7，对共终度为 `Ω` 的指数用规则 8。规则 9 展开 `ε_{Ω+1}`，它在此片段内没有有限正规形。
- `Ω` 和 `Ω^2` 等共终度为 `Ω` 的项没有以 ω 为指标的基本列，返回 `rule/not-applicable`。

**规则与桥接。** `mocf/syntax@1`、`mocf/order@1`、`mocf/fundamental-sequence@1`、`mocf/ordinal-value@1`（精确值）、`mocf/normalize@1`。`cnf-to-mocf` 和 `mocf-to-cnf` 覆盖 ε₀ 以下的纯 `ω^β` 子域。`veblen-to-mocf` 和 `mocf-to-veblen` 还支持 `φ_0(β) = ω^β`、参数 `β < ε₀` 仅含 `φ_0` 时的 `φ_1(β) = ψ(β)`，以及有限 `k ≥ 2` 时的 `φ_k(n) = ψ(Ω^{k-1}·(n+1))`。逆向接受 `β,γ < ε₀` 的 `ω^γ` 与 `ψ(β)` 之和，以及参数为同次有限 `Ω` 幂之和的 `ψ`。单独的 `Ω`、`Ω^n`、混合或超限 `Ω` 幂参数返回 `bridge/out-of-domain`。

**语法。** `ω^α` 或 `omega^α`、`Ω` 或 `Omega`、有限 `n` 的 `Ω^n`、`ψ(α)` 或 `psi(α)`、十进制有限项及加法。示例：`ψ(0)`（ε₀）、`ψ(Ω)`（ζ₀）、`ψ(Ω+1)`、`Ω^2`、`ω^(Ω+1)`（Ω·ω）、`ψ(ω^(Ω+1))`。

当前版本固定项、次序、基本列和序数值的适用范围，`Ω^β·γ` 系数条款和桥接另行管理规则版本。

### `hydra` 第 1 版：ε₀ 以下的 Kirby–Paris Hydra

**表示。** 用括号书写有限有序有根树。`()` 是只有根的树，`(F)` 表示子森林为 `F` 的根，森林由多棵树连接而成。按子节点的原有顺序求序数和 `o(node) = Σ_{c ∈ children} ω^{o(c)}`，每棵树对应 ε₀ 以下的序数。

**比较与正规化。** 原生比较为 `ordinal-order`。两棵树可能表示相同序数，例如 `1 + ω = ω`。比较、排名与基本列以 Cantor 正规形的逆映射确定唯一规范树，因此 `(()(()))` 与 `((()))` 同值。解析与斩首保留写出的树形：`hydra.parse` 给出的 `text` 是原树，`(()(()))` 不会再被改写成 `((()))`。子树顺序反过来时，`((())())` 表示后继 `ω + 1`，二者不同。`hydra/ordinal-value@1` 给出精确值，排名返回 Cantor 正规形。

**基本列与斩首。** `cnf/fundamental-sequence@1` 展开序数值，再转回规范树，得到在原极限序数中共终的 ω 序列。零和后继返回 `rule/not-applicable`。

`hydra/step@1` 斩去最右边的头。若其父节点不是根，则把删除后剩下的父子树复制指定次数，紧接在原父子树之后插入。各步保留实际树形，序数值严格下降。斩首由 `step` 提供，不作为 ω 指标的 `fs`。有界战斗轨迹在第 `n` 步复制 `n` 次，直至只剩根或达到步数上限。

规则：`hydra/syntax@1`、`hydra/order@1`、`hydra/fundamental-sequence@1`、`hydra/ordinal-value@1`、`hydra/normalize@1`、`hydra/step@1`。`hydra-to-cnf` 和 `cnf-to-hydra` 覆盖 ε₀ 以下的序数，使 Hydra 能在共同域上与其他序数体系比较。

示例：`()`（0）、`(())`（1）、`(()()())`（3）、`((()))`（ω）、`((()()))`（ω²）、`(((())))`（ω^ω）、`(((()))(()))`（ω^ω + ω）。

### `goodstein` 第 1 版：ε₀ 以下的遗传进位表示

**表示。** `g[b](E)` 要求 `2 ≤ b ≤ 1000000`，且 Cantor 正规形 `E` 的每一层系数都小于 `b`。将 `ω` 解释为 `b`，即可把 `E` 求值为以 `b` 为底的遗传进位自然数。每位数字严格小于底数，保证写法唯一。

**比较。** 原生比较 `ordinal-order` 按排名 `E` 判定，不按代入底数后的自然数判定。例如 `g[3](ω)` 和 `g[2](ω + 1)` 按 `ω < ω + 1` 排序。`goodstein/ordinal-value@1` 以 `E` 为精确序数值。

**推导。** `goodstein/step@1` 把底数改为 `b + 1`，按新底数计算 `E`，减一后按 `b + 1` 重写成遗传进位表示。下一项的排名严格小于当前项的排名，这是标准的终止性度量。单步不是基本列，`fs` 返回 `rule/not-applicable`。有界序列反复执行单步，直至得到零或达到步数上限。

规则：`goodstein/syntax@1`、`goodstein/order@1`、`goodstein/ordinal-value@1`、`goodstein/normalize@1`、`goodstein/step@1`。`goodstein-to-cnf` 和 `cnf-to-goodstein` 在声明的 ε₀ 以下子域双向转换。逆向选择严格大于所有系数的最小合法底数，并受底数上限约束。

示例：`g[4](3)`（排名 3）、`g[3](ω)`（排名 ω）、`g[2](ω + 1)`（排名 ω + 1）、`g[2](ω^ω + ω + 1)`（排名 ω^ω + ω + 1，自然数值为 7）。`g[2](2)` 的数字 `2` 不小于底数 `2`，应写为 `g[2](ω)`。

<a id="bms-version-1-bm4-height-one-standard-forms"></a>

### `bms` 第 1 版：BM4 一行标准形

运行时采用 Bashicu 矩阵系统第四版（BM4）的一行原始序列子域。矩阵首列为 0，后一项至多比前一项大 1。原生比较 `ordinal-order` 按声明的 BM4 记号次序执行。该次序本身不构成序数同一性或良序性的证明。末列有 0-父列时提供基本列。

零行矩阵的精确序数值为列数；规范一行原始序列可转换为 ε₀ 以下的 Cantor 正规形。拒绝 `(0)(0)(1)` 等非规范序列，不自动改成其他表示。

规则：`bms/syntax@1`、`bms/order@1`、`bms/ordinal-value@1`、`bms/ordinal-value@2`、`bms/fundamental-sequence@1`、`bms/normalize@1`。

一行赋值按森林读取：每列代表嵌套在相应深度的 ω，列值表示深度。同深度的列构成和，除非中间出现更浅的列。

1. 每列是等长的自然数序列。
2. 删除底部全零行。
3. 列内按字典序比较，再按列序列的字典序比较矩阵。
4. 找到末列的 0-父列。父列之前是好部，从父列到倒数第二列是坏部。保留好部并接上 `index + 1` 份坏部。末列只是边界，不复制。一行矩阵在第 0 行以上没有需要提升的行。

去掉底部全零行后，若一列仍有多个值、首列不是 0 或相邻上跳超过 1，返回 `bms/out-of-domain`。语法符合要求但不属于规范原始序列的输入也会被拒绝，并在消息中指出规范形式。Lean 对更高矩阵的结论见[固定行数的 BM4](lean/bms.md)。

<a id="bms-version-2-bm4-multi-row-standard-forms"></a>

### `bms` 第 2 版：BM4 多行标准形

**适用域。** 首列全零、第 0 行相邻上跳至多一、每列较高行条目不超过正上方条目、行数至多 16 的矩形矩阵。高度规范化到一行时仍走第 1 版路径（含规范原始序列过滤）。非标准矩阵返回 `bms/out-of-domain`，不自动改写。

**展开。** 官方 BM4 方程（Koteitan 形式，与 Fish 的 Bashicu matrix calculator 行为一致）：活动行 `t` 是末列最低的非零行；第 0 行父列是左侧最近的（最右的）严格更小值，更高行只在上一行祖先链中取最右的严格更小值；块根 `r` 是活动行父列；升迁偏移 `Δ_y = S_{n,y} − S_{r,y}`（`y < t`，否则 0）；升迁矩阵 `A_{x,y} = 1` 当且仅当 `r` 是坏部第 `x` 列第 `y` 行的祖先（含自身）；第 `a` 份副本每个条目加 `a·Δ_y·A_{x,y}`。保留好部，接上 `index + 1` 份变换后的坏部，删除末列。末列全零或活动行无父列时只删除末列。

**边界。** 多行比较按字典序报告 `notation-order`，显式请求 `ordinal-order` 返回 `compare/kind-not-supported`；多行排名未定，所有桥接返回 `bridge/out-of-domain`；深渊图（abyss）覆盖至多 16 行的多行矩阵，保留每列各行的数值并按深度行画出活动行与各行的父地址。良序、序数解释与增长强度不由本版本声明。

官方父列口径：论文 arXiv:2307.04606v2 Definition 1.1 的父列取末列之前最近的严格更小列。对照例 `(0,0)(1,1)(2,2)(1,1)(2,2)` 末列第 0 行左侧有两个严格更小候选（列 3 的值 1 与列 0 的值 0）；取最近的列 3 时活动行父链为末列 → 列 3 → 列 1，取最远会落到列 0，展开结果不同。执行、记录与深渊图共用同一个父址。

规则：`bms/syntax@2`、`bms/order@2`、`bms/fundamental-sequence@2`、`bms/normalize@2`。

共享语料见 [fixtures/bms.json](fixtures/bms.json)。三行算例 `(0,0,0)(1,1,1)(2,2,2)(3,3,3)(4,2,0)` 的五副本结果与公开 calculator 一致（独立 oracle）；两行算例与 pair sequence 的已知展开一致。Rust、Node addon、WASM、SDK 与 CLI 逐项对拍结果、切分记录与错误码。

### `pss` 第 1 版：约化二行二元序列

**适用域。** 输入是由自然数列 `(a,b)` 构成的非空列表，限约化片段 `RTPS`。条件 A 要求有行父列时相应分量等于父列分量加一；条件 B 要求没有第 0 行父列时两分量相等。超出 `RTPS` 时返回 `pss/out-of-domain`，不自动改写。

**比较。** 原生比较为 `notation-order`，先逐列按字典序比较，再比较长度。该片段未注册序数次序和序数值。`rank` 报告 `rule/unavailable`，跨体系比较无法判定。

**基本列。** 递归规则如下：

1. 单列项没有真基本列。末列为 `(0,0)` 时删除末列得到前驱。
2. 否则令 `i1` 为末列中分量为正的最高行。第 0 行父列是左侧第 0 行分量严格更小的最右一列。第 1 行父列要满足第 1 行分量更小，且在第 0 行与末列满足 `≤_M` 关系，同样取最右一列。
3. 没有父列时删除末列。若父列为 `j0`，则此前的列构成好部，从 `j0` 到倒数第二列构成坏部。
4. 当 `i < i1` 时，`δ_i` 为末列与父列对应分量的差，其他行取零。接上 `index + 1` 份坏部，第 `k` 份按 `k·δ` 平移。

规则：`pss/syntax@1`、`pss/order@1`、`pss/fundamental-sequence@1` 和 `pss/normalize@1`。

**结构映射。** 重写 crate 中的 `pss_structure` 实现 `Pred`、`Derp`、`IncrFirst`、`P`、`IdxSum`、`TrMax`、`Br`、`FirstNodes`、`Joints` 以及可容许性映射。这些映射不赋予序数值。小规模穷举测试覆盖分解、主干和分支不变量。

**约化。** `pss_reduce` 实现 `Red`。该映射在非空二元序列上全定义，保持长度和零性，与 `Pred` 可交换，对 `IncrFirst` 不变，不动点恰为约化项。

`Red` 对退化的非标准项不一定幂等。例如：`Red((0,0)(0,2))` 得到非约化的 `(0,0)(2,2)`，再次应用得到 `(0,0)(1,1)`。

**转换。** `Trans` 和 `Mark` 把二元序列映射为 Buchholz 项。处理非约化项的第 5 条反复应用 `Red` 直到进入约化域。若遇到非约化不动点或触发迭代保护，返回 `bridge/out-of-domain`。仅接受符合 Buchholz 标准形条件的像。注册桥 `pss-to-bocf@1` 要求递归 `P` 分量已经约化，分量不满足要求或像不标准时同样拒绝。

例如 `(0,0)(1,0)` 映到 `ψ_0(1)`（ω），`(0,0)(1,0)(1,0)` 映到 `ψ_0(2)`（ω²），`(0,0)(1,1)` 映到 `ψ_0(ψ_1(0))`（ε₀）。当前没有证明像上的次序能反映更广约化片段上的原生字典序。因此该桥仅用于 `conv`，不用于 `compare`、`rank` 或推导层。小规模穷举还验证了每个受支持的基本列步骤都映到严格更小的 Buchholz 项，像不标准的子项仍明确报告超出适用域。

合法示例：`(0,0)`（零项）、`(0,0)(1,1)`、`(0,0)(1,0)(2,0)`。`(0,0)(2,0)` 和 `(0,0)(0,1)` 违反约化条件。

### `prss` 第 1 版：Primitive Sequence System

**适用域。** 输入是以逗号或空白分隔的正整数词，首项为 1，相邻项至多比前一项大 1；单独的 `0` 是空词。首位不是 1、任意项为零、相邻上跳超过 1 或非数字分别返回 `prss/out-of-domain`、`prss/invalid-term` 等稳定错误码。词长上限 4096。PrSS 与一行 BM4 在偏移一的共同域上逐步一致，但 `prss` 保留自己的规则编号、记录与作者面，不复用 `bms` 的对外身份。

**比较。** 原生比较为 `notation-order`，先逐项比较，再比较长度。把非空词的每项减一得到一行矩阵，若该矩阵已是 BM4 规范形（`standardize` 不改变其值，即项偏移一后恰好是 Fish 分析器的规范原始序列），则该规范片段经 `prss-to-cnf` 映到 ε₀ 以下序数：`rank` 返回精确值与 `prss/ordinal-value@1`，跨体系比较与增长求值也走该桥。`1,2,3` 的值为 `ω^ω`，`1,2,3,1` 为 `ω^ω + 1`，`1,2,2` 为 `ω^2`。非规范词（如 `1,1,2`）不获得序数值，`rank` 保持 `undecided` 和 `rule/unavailable`，跨体系比较返回 `bridge/out-of-domain` 并给出规范词。规范片段上的原生比较仍报告 `notation-order`，只有经桥转换到其他体系时才按目标体系决定次序；无桥可用时报告 `bridge/unregistered`。

**基本列。** 末项没有严格更小的左邻时删除末项。否则取最近的（最右的）严格更小项作为父项 `r`，父项及其之前为好部，从父项起（含）到末项为坏部，坏部宽度可以大于一；保留好部并接上坏部原样复制的 `index + 1` 份（原块一份加额外 `index` 份），再删除末项。例如 `1,2,3,3` 指标 1 取 `good=[1]`、`bad=[2,3]`，输出 `1,2,3,2,3`。空词返回 `rule/not-applicable`。

**推导记录与图示。** 展开发出带 `root`、`active_row`、`width`、`good`、`bad`、`copies`、`removed`、`added` 与 `result` 的块记录；深渊图按原始列位以数字为节点画出每项与父腿，不压缩缺失位置。块展开图把输入、副本和输出三行对齐，输入行区分好/坏/删除列，仅在被提升的副本格旁标出非零 Δ，只消费执行记录，不重新展开。Δ 缺失时不声称副本原样。PSS 的到 Buchholz 转换像仅属于 `pss`；`prss` 的 CNF 桥只覆盖上述规范片段，非规范词不获得序数排名、跨体系决定或增长求值。

规则：`prss/syntax@1`、`prss/order@1`、`prss/fundamental-sequence@1`、`prss/ordinal-value@1`、`prss/normalize@1`。

示例：`1,2,3`（指标 0 得 `1,2`、指标 1 得 `1,2,2`、指标 2 得 `1,2,2,2`；规范片段值为 `ω^ω`）、`1,2,3,3`（指标 0 得 `1,2,3`、指标 1 得 `1,2,3,2,3`）、`1,2,1,2`（指标 0 得 `1,2,1`、指标 1 得 `1,2,1,1`）；`1,1,2` 非规范，转换与跨体系比较返回 `bridge/out-of-domain`，规范词为 `1,2`。共享语料见 [fixtures/prss.json](fixtures/prss.json)。

### `0-y` 第 1 版：0-Y 数值词

**适用域。** 输入是以逗号或空白分隔的正整数词，首项必须为 1；单独的 `0` 是空词。零项和首位不是 1 报告 `0-y/out-of-domain`，非数字字符报告 `0-y/invalid-term`，超出 `u64` 的项报告 `0-y/value-out-of-range`。词长上限 4096。形式化中的标准生成域由种子 `[1,h+1]` 和下述指令归纳生成，本构建接受所有首项为 1 的正整数词，不判定生成域成员，也不在域外声称终止。

**比较。** 原生比较为 `notation-order`，按书写词的字典序，再按长度。未注册序数值，`rank` 报告 `rule/unavailable`，跨体系比较报告 `bridge/unregistered`。

**基本列。** 从词重建按列记录父地址的 BM4 矩阵带。第 0 行直接取词，候选指针指向左邻；以后每行沿上一行的前驱链寻找第一个严格更小的值，命中时下一行取该差，无父列时取 1，指向自身表示链结束。末列高度为 `k+1` 时，取第 `k` 行父列 `j`，保留 `[0, n)`，接上一个由根与末列拼成的新块头，再接上平移后的 `(j, n]`，重复 `index` 次，最后删去末列并读回数值。`index` 即复制数，空词返回 `rule/not-applicable`。预算按重建行数和新增列数计费；超过 100000 行或 100000 列返回 `0-y/too-large`。

**推导记录。** 展开按真实执行顺序发出 `reconstruct`（词、每行父地址与列高）、`expand`（每次复制的块根、活动行、块宽与块头父地址）与最终读回（各列数字与词）步骤，并附带结构化切分 `y`：`root`、`active_row`、`width`、`good`（保留列，含块根）、`bad`（被复制且仍保留的列）、`copies`、`head`、`added` 与 `result`；候选列列表 `candidates` 逐项标记 `accepted`，等值候选被拒绝且不画成最终父边。纸带切分描述最后一轮：`good` 可包含之前生成的列，`added` 只含最后一个 `head` 之后的列，`removed` 是最后一次生成后的待定尾。块图首行从原词读取，在保留前缀之后依次对齐各轮新头及其余新增项，只在生成行划去待定尾。指标 0 或后继直接删尾时只有输入和输出，不构造候选链。共享语料见 [fixtures/0y.json](fixtures/0y.json)，Rust、Node addon、WASM、SDK 与 CLI 对同一组用例的结果、记录和错误码由测试逐项对拍。

**可执行词与生成域。** 本构建接受所有首项为 1 的正整数词并执行上述重建与展开，这是“可执行数值词”；画出的山脉图或块展开图只表示执行记录，不推定输入已确认属于标准生成域，也不据此开放 rank、桥接或总体良基性。图形在标题与摘要中明确标注该区别。

规则：`0-y/syntax@1`、`0-y/order@1`、`0-y/fundamental-sequence@1`、`0-y/normalize@1`。

**与 Lean 的关系。** 矩阵重建、块复制和读数对应 [Googology/Y/Zero.lean](../projects/googology.lean/Googology/Y/Zero.lean) 的 `mountain`、`grow` 和 `word`。小规模穷举验证声明域上的每一步按字典序严格下降；生成域内的序型结论不由产品运行时声明。

示例：`1,3`（种子；指标 2 得 `1,2,3`）、`1,2,3`（指标 1 得 `1,2,2`）、`1,3,5`（指标 2 得 `1,3,4,6,7,9`）。

### `1-y` 第 1 版：1-Y 数值词

**适用域。** 输入与 0-Y 相同：以逗号或空白分隔的正整数词，首项必须为 1，单独的 `0` 是空词，词长上限 4096。零项和首位不是 1 报告 `1-y/out-of-domain`，非数字字符报告 `1-y/invalid-term`，超出 `u64` 的项报告 `1-y/value-out-of-range`。比较是书写词的字典序记法次序，不声明序数解释、标准生成域成员性或全域终止。

**基本列。** 按官方参考程序 `naruyoko/whYmountain`（与 `koteitan/googology-lean` 的 1-Y 数值展开一致的有限数值部分）实现：每项解析为山脉单元，按官方 `calcMountain` / `calcDiagonal` / `getBadRoot` / `expand` 建立多层山脉、查找差分行坏根并执行 Mt.Fuji 逐次复制。末项为 1 时直接删除末项（后继）；空词返回 `rule/not-applicable`。`index` 超过 100000 返回 `1-y/too-large`；展开结果超过 100000 项或整数溢出报告 `1-y/too-large` / `1-y/expansion-failed`。不声称 `legBasedAscension`、序数排名、跨体系桥或终止性。

**推导记录与图示。** 展开推理记录保留根、后继标记与每步输入输出。深渊图把官方山脉构造的每一层画成一条深度行，保留原列位（缺位不压缩），差值在被减数左一列，两腿分别通向上一层的被减数和减数；图中只留数字和父腿，仅是可执行数值展开的只读视图。每次展开同时记录结构化块：根或后继标记、作用行、坏区宽、保留前缀、坏区、副本数、删除末项、新增项与结果串；块记录图将新增列对齐到保留前缀（含坏部）之后，直接删尾时省略空副本行，只消费记录，不重新展开。`block` 对 `1-y` 可用，规则身份为 `1-y/fundamental-sequence@1`。

规则：`1-y/syntax@1`、`1-y/order@1`、`1-y/fundamental-sequence@1`、`1-y/normalize@1`。

示例：`1,3`（指标 2 得 `1,2,4`）、`1,3,5`（指标 2 得 `1,3,4,7,11,18`）、`1,4`（指标 2 得 `1,3,9`）、`1,4,16`（指标 1 得 `1,4,15`，指标 2 得 `1,4,15,54`）。共享语料见 [fixtures/1y.json](fixtures/1y.json)。

### `w-y` 第 1 版：ω-Y 数值词

**适用域。** 输入、规范化与稳定错误码同 1-Y，但规则身份独立：`w-y/out-of-domain`、`w-y/invalid-term`、`w-y/value-out-of-range`、`w-y/too-large`、`w-y/expansion-failed`。比较是书写词的字典序记法次序。实现官方参考程序 `naruyoko/StudyAndExpandSequence` 的两套设置：默认 `legBasedAscension=false`（`w-y/fundamental-sequence@1`）与显式选择 `legBasedAscension=true`（`w-y/fundamental-sequence@2`）。显式变体只对 `w-y` 有效，其他体系传入该选项返回参数/域错误。不声称序数解释、终止性或跨体系桥。

**基本列。** 按官方 `StudyAndExpandSequence` 移植嵌套山脉构造、差分行计算、坐标定位、坏根、 `findHighestWithPositionBelow` 与 Mt.Fuji 逐次复制；末项为 1 时直接删除末项，空词返回 `rule/not-applicable`。显式 `legBasedAscension=true` 变体按官方脚本的 `isAscending` 分支使用 `findHighestWithPosition`、`left_leg` 与 `sumCoord` 查找升支块的坏根，并与默认设置各自产生自己的记录规则版本；两套设置的结果分别按官方参考程序对拍，当前固定样例集合中两者输出相同，但分支判定与规则身份不同。`index` 超过 100000 返回 `w-y/too-large`；结果超过 100000 项或整数溢出报告 `w-y/too-large` / `w-y/expansion-failed`。1-Y 与 ω-Y 必须保持独立：`1,4` 指标 2 分别得 `1,3,9` 与 `1,3,10`，`1,4,16` 指标 1 分别得 `1,4,15` 与 `1,4,15,57`，指标 2 分别得 `1,4,15,54` 与 `1,4,15,57,230,1011`。

**推导记录与图示。** 深渊图按参考程序的 DFS 顺序把每个 `dim=1` 轮廓切片画成一条深度行，差值的两条实线按真实端点连接来源，跨片腿沿来源列下行、到结果上方才折向结果；同片父表保留在摘要，不叠画横括号。山脉视图构造上限 4096 个节点，超限在继续分配前返回 `w-y/too-large`（`1,4294967297` 即受此保护）。该图是官方嵌套山脉的只读切片视图，不声称是一维普通山脉。每次展开同时记录结构化块（作用行、根、坏区宽、保留前缀、坏区、副本数、删除末项、新增项与结果串），块记录图将新增列对齐到保留前缀（含坏部）之后，只消费记录并在摘要中保留实际规则版本；`block` 对 `w-y` 可用，默认与显式变体分别把规则写为 `w-y/fundamental-sequence@1` 和 `@2`。

规则：`w-y/syntax@1`、`w-y/order@1`、`w-y/fundamental-sequence@1`、`w-y/fundamental-sequence@2`、`w-y/normalize@1`。

示例：`1,3`（指标 2 得 `1,2,4`）、`1,3,5`（指标 2 得 `1,3,4,7,11,18`）、`1,4,16`（指标 1 得 `1,4,15,57`，指标 2 得 `1,4,15,57,230,1011`）。共享语料见 [fixtures/wy.json](fixtures/wy.json)。

## 推导层：快增长、Hardy 和慢增长层级

`fgh/definition@1`、`hardy/definition@1` 和 `sgh/definition@1` 使用 ε₀ 以下的标准 CNF 项、标准 Buchholz 项、标准 Madore ψ 项或二元 Veblen 项。它们是推导规则，共用极限处的递归形式：

| 层级 | 零 | 后继 | 极限 |
| --- | --- | --- | --- |
| 快增长 | `F_0(n) = n + 1` | `F_{α+1}(n) = F_α^{n+1}(n)` | `F_λ(n) = F_{λ[n]}(n)` |
| Hardy | `H_0(n) = n` | `H_{α+1}(n) = H_α(n + 1)` | `H_λ(n) = H_{λ[n]}(n)` |
| 慢增长 | `G_0(n) = 0` | `G_{α+1}(n) = G_α(n) + 1` | `G_λ(n) = G_{λ[n]}(n)` |

`λ[n]` 使用对应记号自身的展开约定。例如指标 0 时，CNF 的 `ω` 展开为 `1`，Buchholz 的 `ψ_0(1)` 展开为 `0`。引擎优先通过已注册的保序桥取得 CNF 表示，使 ε₀ 以下的已有值沿用 CNF 约定；然后依次尝试 Buchholz、Madore，最后直接用 Veblen 后端。`pss` 只有到 Buchholz 的翻译，不保证保序，推导返回 `bridge/out-of-domain`。

结果类型为 `u64`。值溢出、递归过深、缺少基本列分别报告 `growth/value-overflow`、`growth/too-deep`、`growth/no-fundamental-sequence`；工作预算耗尽返回 `budget-exhausted`。Buchholz 的 `ψ_1(0)` 和 Madore 的 `Ω` 等不可数极限没有可数基本列。有限指标上的求值不能判定 `growth-strength`。

<a id="bridges"></a>

## 跨体系桥接

| 桥接规则 | 适用域 | 保持的性质 |
| --- | --- | --- |
| `bridge/nat-to-cnf@1` | 能用 Cantor 系数表示的非负有限整数 | 有限序数值和次序 |
| `bridge/cnf-to-nat@1` | 不含正指数 ω 幂的 CNF 项 | 有限序数值和次序 |
| `bridge/cnf-to-veblen@1` | ε₀ 以下 CNF 项 | 序数值和次序 |
| `bridge/veblen-to-cnf@1` | 所有主项下标均为零的 Veblen 项 | 序数值和次序 |
| `bridge/cnf-to-bocf@1` | ε₀ 以下，将 `ω^α` 转为 `ψ_0(α)` | 序数值和次序 |
| `bridge/bocf-to-cnf@1` | 仅使用 `ψ_0` 的 Buchholz 项 | 序数值和次序 |
| `bridge/cnf-to-mocf@1` | ε₀ 以下 CNF 项，`ω^α` 本身就是 Madore 主项 | 序数值和次序 |
| `bridge/mocf-to-cnf@1` | 只有 `ω^β` 主项，任何层级都不含 `Ω`、`Ω^n` 或 `ψ` | 序数值和次序 |
| `bridge/hydra-to-cnf@1` | ε₀ 以下的 Kirby–Paris Hydra | 序数值和次序 |
| `bridge/cnf-to-hydra@1` | ε₀ 以下 CNF 项，将 `ω^β·c` 转为 `c` 棵序数为 `β` 的子树 | 序数值和次序 |
| `bridge/goodstein-to-cnf@1` | ε₀ 以下的遗传进位表示 | 序数排名和次序 |
| `bridge/cnf-to-goodstein@1` | 最大系数符合底数上限的 CNF 项，取最小合法底数 | 序数值和次序 |
| `bridge/veblen-to-mocf@1` | 有限下标；0 和 1 接受 ε₀ 以下仅含 `φ_0` 的参数，`k ≥ 2` 接受有限参数 | 子域内的序数值和次序 |
| `bridge/mocf-to-veblen@1` | `β,γ < ε₀` 的 `ψ(β)` 和 `ω^γ` 之和；`ψ` 还接受同次有限 Ω 幂之和，不含裸 `Ω`、`Ω^n` 或混合参数 | 子域内的序数值和次序 |
| `bridge/veblen-to-bocf@1` | 有限下标；0 和 1 接受仅含 `φ_0` 的第二参数，更高下标接受有限参数 | 子域内的序数值和次序 |
| `bridge/bocf-to-veblen@1` | `ψ_0` 主项，参数是初等项、参数均为初等项的纯 `ψ_1` 之和或同次有限 Ω 幂之和 | 子域内的序数值和次序 |
| `bridge/nat-to-bms@1` | 不超过 100000 的非负有限整数，用空列表示 | 有限序数值和次序 |
| `bridge/bms-to-nat@1` | 各列均为空的零行矩阵 | 有限序数值和次序 |
| `bridge/bms-to-cnf@1` | 规范的一行原始序列 | ε₀ 以下的序数值和次序 |
| `bridge/cnf-to-bms@1` | 把 CNF 指数序列逐层提升，构造规范原始序列 | ε₀ 以下的序数值和次序 |
| `bridge/prss-to-cnf@1` | 非空项偏移一后恰好是规范原始序列的 PrSS 词；空词映到 0 | ε₀ 以下的序数值和次序 |
| `bridge/cnf-to-prss@1` | ε₀ 以下 CNF 项，逐层提升构造规范原始序列后逐项加一；列数上限 100000 | ε₀ 以下的序数值和次序 |
| `bridge/pss-to-bocf@1` | 递归 `P` 分量均已约化且 Buchholz 像标准的约化二元序列 | 只给出第 7.3 节定义的像，不声明保序 |

跨体系比较只用已注册的保序桥。引擎优先尝试最短简单路径，例如 `nat -> cnf -> bocf`。单边路径保留 `bridge`，`bridges` 列出整条链。每条边都必须接受传入值。有路径却无适用转换时返回 `undecided` 和 `bridge/out-of-domain`；无路径时返回 `undecided` 和 `bridge/unregistered`。超出适用域的输入不做强制转换。

<a id="comparison-kinds"></a>

## 比较种类

| 种类 | 含义 | 适用体系 |
| --- | --- | --- |
| `finite-size` | 有限整数大小 | 仅 `nat` |
| `ordinal-order` | 序数项次序 | `cnf`、`bms`、`veblen`、`bocf`、`mocf`、`hydra`、`goodstein` 及适用的桥接对 |
| `notation-order` | 不依赖序数解释的记号次序 | `pss`、`prss`、`0-y`、`1-y`、`w-y` |
| `growth-strength` | 函数增长强度 | 当前版本没有判定规则 |

请求体系不支持的比较种类会产生 `compare/kind-not-supported` 错误。增长强度请求单独返回 `undecided`，不推测上下界。

<a id="sampling-indices"></a>

## 采样指标

基本列指标是从 0 开始的非负 `bigint` 值（上限 `u64`）。指标 `0` 对应首个样本。若表格仅把同一规则从 1 开始编号，变化的是展示起点，不是另一套规则。`sample()` 保留实际指标，也可用 `sample({ indices: [2n, 7n] })` 直接指定非连续指标；CLI 对应 `gog draw --indices 2,7 --kind expansion`，连续展开的 `--index` 与图摘要中的指标均保持精确 `u64`，不经过 JS `number` 舍入。

## TeX 与采样记录

`toTex()` 按同一体系的规则渲染已解析结构。片段不含 `$...$` 或 `\[...\]`，宿主可选 KaTeX 或 MathJax。CNF 幂、BMS 矩阵和有限整数各有一个渲染器。

`sample({ take })` 记录原始项、锁定的 `ruleset`、每个样本的实际 `bigint` 指标及生成它的规则 ID。若规则、预算、资源上限或取消导致停止，记录 `stop` 原因码和消息；`truncated` 只在请求超出绘图上限、实际裁剪了输入时为真，不把计算停止混作截断。`bms` 还要保存父列、好部、坏部、复制次数和新增列。`take(n)` 是普通数组接口，遇到停止条件会抛出异常。绘图可以使用任一形式，不重新展开。`ExpansionTrace` 的 TeX 输出对 `not-applicable`、`budget-exhausted`、`cancelled` 和 `resource-limit` 使用不同文字。

连续展开可保存为带 `schema: 1` 的 `ExpansionTraceRecord`（`toExpansionTraceRecord` / `parseExpansionTraceRecord`）。观察下标以规范十进制 `u64` 字符串保存，所有步骤必须使用同一个下标；首步前项等于 `source`，相邻步骤的 `from`/`result` 必须衔接；`expanded` 步必须给出非空结果和该体系已注册的 `*/fundamental-sequence@*` 规则；停止状态只允许出现在末步且不能携带结果或规则。Rust 展示层对连续链做同样的硬校验。校验只检查结构与身份，不解析项、不重跑基本列，也不把预算耗尽、取消或资源上限当成数学停机。记录驱动的 `gog draw --trace` 与 `diagram.reduction` 只消费通过校验的记录，不从起点重新计算下一步。

基本列取样可保存为带 `schema: 1` 的 `SamplingRecord`（`toSamplingRecord` / `parseSamplingRecord`）。记录锁定已安装的取样体系与 `system@version` 规则集（拒绝无基本列的 `nat`/`goodstein`）、非空源项、布尔 `truncated`、按原顺序保存的条目与可选停止原因；条目 `index` 以规范十进制 `u64` 字符串保存（保留重复与非连续指标，不转成 `number`），`term` 与 `rule` 非空且规则必须是该体系已注册的 `*/fundamental-sequence@*` 身份。`bms`、`y`、`block` 结构快照按公开形状逐字段校验并以字符串保存 `copies` 等大整数；停止码只允许 `budget/exhausted`、`rule/not-applicable`、`operation/aborted`、`resource/output-limit`，`atIndex` 若存在同样保持精确 `u64` 字符串。`diagram.expansion(record)`、Rust 展示层与 `gog draw --sampling` 只消费校验后的记录，不重新调用 `sample()` 或基本列规则；`gog draw --mode fundamental-sequence --sampling-out` 保存格式化记录，记录写入失败或绘图失败时不留下残缺文件。校验只检查结构、指标、规则身份与快照形状，不解析项也不证明数学推导正确。

社区样例在 `projects/googology.ts/packages/googology/examples/` 下保存独立脚本和预期 JSON。`gog example <id> --out <dir>` 写出与官网展示一致的 `result.json`、`formula.tex` 和 SVG。

## 图形

图形展示引擎已经判定的事实，不引入额外的数学规则。

- 图种按体系明确登记：深渊图（`abyss`）覆盖 `bms`、`pss`、`prss`、`0-y`、`1-y` 与 `w-y`；展开图覆盖所有具有基本列的体系（`bocf`/`mocf` 仅共尾 ω 部分）；记录驱动的块展开图覆盖 `bms`、`pss`、`prss`、`0-y`、`1-y` 与 `w-y`。`hydra` 的规则斩首和 `goodstein` 的规则步进按记录绘制步进链（`mode=steps`、边标签 `#n`、规则只取实际步骤记录），不会生成基本列指标或猜测形状；`goodstein` 没有基本列展开图，其他不支持的组合在 API 与 CLI 返回 `diagram/unsupported`。能力账本 `features.json`、`gog support` 与官网支持页列出同一份可用性。
- 推导记录以 `schema: 1` 保存（`DerivationTraceRecord`）；轨迹本身由 `hydra.battle` / `goodstein.sequence` 产生，`gog trace --out <path>` 写出格式化 JSON。记录只接受 `goodstein`/`hydra`、匹配已安装版本的 `ruleset`、非空步骤、从 1 连续递增的步号、首步前项等于起点且相邻步前后项衔接、`text === result`、`status === expanded` 以及对应的 `*/step@1` 规则身份，`finished` 必须与 `reason` 一致；不插入伪造停止步。`diagram.reduction`、Rust 展示层与 `gog draw --trace` 先做同一套结构/链式校验再仅消费记录绘图，不重新推导；缺字段、断链、跳号、混规则、非展开状态或篡改字段均返回 `diagram/invalid-option`。
- 连续展开记录以 `schema: 1` 保存（`ExpansionTraceRecord`），`gog draw --kind expansion --mode continuous --trace-out <path>` 写出格式化 JSON。记录锁定已安装体系与 `ruleset`（拒绝无基本列的 `nat`/`goodstein`）、非空源项、非空步骤、全链一致的规范十进制 `u64` 观察下标，以及首步等于源项、后续首尾衔接的链式关系；`expanded` 步必须带非空结果和已注册的该体系基本列规则，停止状态只能位于末步且不得携带结果或规则。`diagram.reduction`、Rust 展示层与 `gog draw --trace` 先做结构、链式与规则身份校验，再仅消费记录绘图，不重算下一步；不得把记录中的观察下标化为 `number`，也不把预算耗尽、取消或资源上限解释为数学停机。
- 基本列取样记录以 `schema: 1` 保存（`SamplingRecord`），`gog draw --kind expansion --mode fundamental-sequence --sampling-out <path>` 写出格式化 JSON。`gog draw --sampling` 与 `diagram.expansion(record)` 先校验结构与规则身份，再仅消费记录绘制取样图，不调用 `sample()` 或基本列重算；记录保留非连续/重复/大整数指标、各条规则 ID、`bms`/`y`/`block` 快照、停止状态与 `truncated` 标记。缺字段、错误体系或规则、非法下标/停止码与篡改快照返回 `diagram/invalid-option`。
- `bms` 深渊图覆盖一行与多行矩阵，按原位数字与深度行呈现，标出活动行，支持 `numbers`/`matrix` 读法与追踪列；行标是深度或行列位置，不代表序数排名或增长强度。
- `0-y` 深渊图首行保留原词，向下画出逐层阶差直到整行全为 1 的辅助行，不把辅助行读入 BMS。`pss`、`prss`、`1-y`、`w-y` 深渊图以数字本身作节点，保留原始列位和深度层次，各自画出自己的父关系；`1-y` 按官方山脉构造分层，`w-y` 按官方嵌套山脉的 `dim=1` 轮廓切片分深度行。两者只呈现数值展开构造，不声明标准域或序数解释。
- 绘图窗口限 32 列与 24 个切片；超过时报告真实总数并置 `truncated=true`，图上把可见部分标为显示窗口并注明剩余裁剪数量，不把可见末列当成真实末列。计算停止与显示裁剪同时发生时保留计算 stop 的 code 与消息，并追加裁剪说明；停止节点使用短标记，不堆叠长图例。
- 展开图消费已记录的取样或连续展开步，不重新执行规则。同一输入的多份取样在每条边上标出各自原始指标（包括非连续与大整数），标签按可用宽度自适应并径向或上下错开；连续展开记录每步输入输出与规则 ID。规则不适用、预算耗尽、取消（`operation/aborted`）与资源上限使用不同停止节点，停止之后不得出现虚构后继边；计算停止不等同于 `truncated`，只有超过绘图上限被裁剪时才置 `truncated=true` 并标出裁剪范围。
- 比较图和排名图依赖 `cmp` 与 `rank` 能力。只展示实际可用的规则和界，不能把偏序画成全序。

Rust 核心提供层级、父引用、展开记录、规则及来源引用。项目内适配器将其映射成稳定的节点、边、标签和高亮 ID。Boost Plotter 提供图元和 SVG 输出，不解释记号。首批图形不含动画。

## 外部研究主张

- 运行时只实现指定的 BM4 一行语法、次序和展开，不把良序证明引入产品构建或发布。
- 矩阵系统与强算术理论或类型系统的对应需要独立验证，不能作为 `cmp`、`rank` 或 `fs` 的默认前提或产品发布标准。
- 撤回实现、页面警告或复现受阻都不直接构成数学反例，详见[研究记录](research.md)。
- [Lean 开发与终止性证明](lean/README.md)独立于产品构建、运行和发布。
