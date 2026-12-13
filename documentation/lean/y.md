# Y 数列的生成域与极限

在证明包中导入 `GoogologyProofs.Y.One.EpsilonIndex`，下列名称相对于 `Googology.Y`。从 [GoogologyVM](../../projects/googology.lean/Googology/VM.lean) 的角度，先规定允许的种子和指令，再问可达数列的字典序型。若只要求首项为 1、各项为正，则有无限下降链 `[1,2] > [1,1,2] > …`，见 [Sequence.lean](../../projects/googology.lean/Googology/Ordinal/Sequence.lean)。

## 数列指令与精确序型

[Flat.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Flat.lean) 的状态是自然数列表。入口 `stair n` 是从 1 到 n+1 的连续整数。对非空列表 w 和任意自然数 m，执行 m 轮复制，最后删去末项：

1. 设末项为 z。在它左侧找最右的严格小于 z 的位置 j。不存在时本轮保持原列表。
2. 在末项前插入从 j 开始、到 z 之前结束的整个后缀。末项留给下一轮。
3. 例如 `[1,2,3,2]` 的末项为 2，根为首项。指标 1 得到 `[1,2,3,1,2,3]`；指标 0 得到 `[1,2,3]`。

`root_unique` 证明 j 唯一。指令用存在性选择定义；这是数学语义，不能用作可执行求值器。`Standard` 由入口和上述指令归纳生成。

`commute` 从[一行森林](../../projects/googology.lean/proofs/GoogologyProofs/BM4/OneRow.lean)提取末项与父列之间的区间：其中每个节点的父列都不早于块头。因此块头确为数列中的最右较小项。复制后，内部父地址和子地址同时平移，读数相同，区间性质在下一轮继续成立。对 m 归纳就得到整条指令的交换等式。

`stair_word` 识别阶梯种子。`generated_iff` 在两个方向上沿实际指令归纳，证明标准数列恰好是一行生成域的读数。`sound` 与 `terminates` 保证每步严格下降、任意选指标都终止。`limit` 计算出这个生成域的字典序型为 ε₀。

## 多行父链接的读数

[Sum.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Sum.lean) 从[矩阵 VM](bms.md) 的生成状态读取数列。对列 i、行 r，记列高为 h，直接父列为 p。有效链接满足 p < i，求和规则为：

```text
R(i,r) = 1                         当 r ≥ h
R(i,r) = R(i,r+1) + R(p,r)        当 r < h
word   = [R(0,0), …, R(n,0)]
```

递归按列号、剩余行数的字典序下降。`seed_word` 将高度 h 的种子读成 `[1,h+1]`。一次实际展开要么删尾，要么第一次变化发生在旧末列。新块头在活动行的读数比旧末列少 1，更低的行逐层加回同一父列读数，所以首个变化的数恰好减 1。后续复制保留此前缀。

`step_lt` 证明单步下降。`word_order` 利用生成域的可比性证明字典序比较与非空 VM 路径等价，`faithful` 排除两个不同生成状态有相同读数的情形。记 β(h) 为至多 h 行的矩阵序型。在读数像 `Zero.Words` 上：

| 声明 | 结论 |
| --- | --- |
| `Zero.boundary_rank` | `[1,h+2]` 的排名是 β(h) |
| `Zero.epsilon_cut` | `[1,3]` 的排名是 ε₀ |
| `Zero.diagonal_limit` | 上述边界的各指标对角读数的排名上确界是 β(h) |
| `Zero.limit`、`Zero.isLimit` | 读数像的序型是所有 β(h) 的上确界，且为非零极限序数 |

## 0-Y 的数列生成域

[Native.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Native.lean) 的入口是所有 `[1,h+1]`。状态只存自然数列表。每次执行 `Zero.instruction w d` 都从 w 重算父链接，调用本地的块复制指令 d 次，删除待处理的末列，最后求和得到下一条数列。空列没有出边。

1. [Search.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Search.lean) 的第零行直接取原数列，候选指针指向左邻。以后每行沿上一行的父链寻找第一个严格较小值；命中时下一行取差，没有父列时取 1，指向自身表示链结束。搜索按列号严格下降。
2. [Stack.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Stack.lean) 中，`Above` 证明可以跳过某个候选：沿同一行回溯到同父节点后，只需比较上一层差分。每个有效链接的第一候选要么就是父列，要么满足该跳过条件。这里仅比较祖先链上的候选。
3. [Splice.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Splice.lean) 中，`stacked` 证明种子与任意有限展开都满足这个条件。复制后旧根和新块头各有一个地址。低行经过新块头时，可以沿父链回到旧根；活动行及以上的父地址与旧根一致。`recover_parent` 由此逐行证明搜索恰好恢复原图的有效链接。
4. [Mountain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Mountain.lean) 的 `height_lt` 给出每列所需差分次数的上界。`reconstruct` 证明列数、列高及有效地址一致；`Same.expand` 证明复制不会使用无效地址，`commute` 得到任意指标的输出相等。

`Native.generated_iff` 证明数列的生成域恰好等于读数像。`Native.exec_iff` 对同一个指标双向对应每条指令。`Native.progress` 和 `Native.reaches_empty` 保证每个非空标准词在任意指标下有严格后继，任意调度最终到空列。`Native.paths` 把非空路径与字典序对齐，`Native.exact_rank` 给出最小排名。由此得到：

```text
[1,3][n] = [1,2,…,n+1]                 Native.stair_expansion
ρ([1,h+2]) = β(h)                      Native.seed_rank
ρ([1,3]) = ε₀                          Native.epsilon
|0-Y| = sup_h β(h) = type(BM4.vm.Steps) Native.orderType、BM4.full_eq_sup
```

[NativeExact.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/NativeExact.lean) 的 `Native.zero_eq_bm4` 直接给出 `type Earlier = type BM4.vm.Steps`。`dynamicsIso` 把生成域两侧的非空路径对应起来。`schedule_iff` 进一步固定起点、终点和完整的有限指标列表：在 BM4 中依次执行这些指标到达给定终点，当且仅当在 0-Y 中使用相同指标到达对应的数列。空列表要求两端相同；若提前到达空词，剩余的非空指标列表不能执行。`seed_schedule` 将起点取为任意高度的种子。这些结论使用各自的生成域，不涵盖任意列表或任意矩阵。

`Native.isLimit` 证明这个上确界是非零极限序数。这里的 β(h) 是 [BM4 有限行生成域](bms.md) 的序型。[二阶算术](z2.md)已经给出独立的有限推导关系和零行实例。将整个上确界标定为其证明论序数仍需完成两个方向的嵌入。

## 0-Y 的有限端点

[Endpoint.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Endpoint.lean) 的下标从 0 开始。令 E(d) 为完整复制 d 次的输出。有限端点 F(d) 取 E(d+1) 的前 |E(d)|+1 项，若不足则取全部。末项为 1 时两者均删尾。对末列号 n、坏根列号 j < n 的活动词，`lengths` 给出：

```text
|E(d)|   = n + d·(n−j)
|F(d)|   = n + d·(n−j) + 1
|E(d+1)| = n + d·(n−j) + (n−j)
```

例如 `distinct` 证明输入 [1,2,2] 时，后两个长度分别为 2d+3、2d+4。不能把完整复制的同指标路径定理直接移到有限端点。

`Between` 允许在每个非空标准词上独立选取 E(d) 与 E(d+1) 之间的任意前缀。上侧包含关系使所得词仍在生成域中，且严格下降；下侧包含关系保证它覆盖完整指令能覆盖的每个更小目标。用 VM 的 `covers_iff_paths` 可得相同的非空路径关系。这一步只使用标准域内的前缀封闭与良基性。

有限端点的种子从 [1,2] 开始，另一个种子 [1,1] 通过严格路径获得。`same_domain` 证明标准词集合相同，`same_paths`、`rank` 和 `eq_bm4` 分别给出严格路径、逐词最小排名和总序型的结论。适用域是标准词；未把结论推广到任意合法起点。

## 0-Y 与 1-Y 的调用差别

**0-Y 会继承列高上界。** 若官方 0-Y 的生成词 x 重建出的列图每列高度都不超过 h，从 x 出发的任意非空路径也满足同一上界。[GrowthView.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/GrowthView.lean) 的 `zero_bound` 用实际生成域的双向保序对应和列图恢复证明这一点。这里的高度是差分列的自然数高度，不是 VM 的序数排名。

**1-Y 只保留强制增长的调用仍有原来的强度。** 固定任意 k ≥ 0 和任意函数 B，将当前标准词 u 映到一个自然数。记 T 为三角编码。定义一轮为：

1. 取当前栈的一个前缀 T^(k+1)(a)。这只需要有限次指标 0 的删尾。
2. 从此前缀执行一次官方指令，完整输出 v 必须形如 T^(k+1)(b)，并有一列高于 B(u)。下一轮从整个 v 开始。

a、b 都是 1-Y 标准词。[GrowthVM.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/GrowthVM.lean) 的 `shape` 和 `output` 证明，选中的前缀和交出的结果在前 k+1 层都满足：第 i 列高 i，所有有效父地址均为 i−1（从 0 计列）。提取 k+1 次后恢复内部程序的列和顶值。若 B(u) 取当前栈长，下一轮的栈长严格增加。B 也可以取当前最大列高或任意更大的有限数。

**双向模拟。** 记 C(x) = T^(k+1)(T(x))，用 C(x) 是 u 的前缀来表示 u 正在实现 x。每个当前实现都能执行下列模拟：

```text
x ──官方一步──▶ y 非空
u = C(x) ++ 尾段  ──返回到 C(x)，再展开一次──▶ v = C(y) ++ 新尾段
```

T(x) 执行某个指标 d 得到 T(y)。当 y 非空，x 至少有两项，T(x) 末项大于 1，故可把 d 提高到 d+B(u)+2。分支按前缀嵌套，所以更长的结果仍以 T(y) 开头。外面的 k+1 次编码与这次指令逐层交换，保证新栈既含有 C(y) 又越过门槛。反过来，每轮都是一段非空的原机路径。

`terminates` 无条件给出两台 VM 全域终止的等价性。若原机终止，记 ρ、g 分别为原机和上述机器的最小排名，sₙ = [1,n+2]。最后一次到空词的弹栈不需要模拟，所以界中有左加的 1：

```text
g(x) ≤ ρ(x)                 ρ(sₙ) ≤ 1 + g(sₙ₊ₖ₊₂)
supₙ g(sₙ) = |1-Y|          （Growth.limit）
```

**证书必须分辨什么。** 取 G(n,d) = [1,n+2,…,(n+2)^d]。删到前两项再展开可使 G(n+1,d) 变成 G(n,r)，其中 d ≥ 1、n ≥ k+1，r 可以任意超过依栈长指定的门槛。底数下降，而可见列图仍然是三角形。对任意深度函数 D(栈长)，只要底数够大，同长度词的前 D 层列图完全相同。再加任意有限标签，每个长度上仍有一类容纳无界的底数。

`no_graph_descent` 和 `native_obstruction` 证明：若同长度、同标签且这些层全为三角图的词总允许相同的见证集合，就不能给所有种子提供可及的下降见证。否则每次下降后，都可用同一见证换成任意大底数的同类词，迫使见证无限下降。替换不是真实指令，因此这是对证书的反证。允许从数值读取无界信息或依数值选择提取深度的方案不受此限制。全域终止和独立序数标定仍需证明。

## 1-Y 的稀疏差分与提升

[One/Native.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Native.lean) 定义从 `[1,n+2]` 出发的生成域。指令只接收数列和自然数指标。成功返回 `some v`，空列为 `some []` 中的值；无法找到展开根时的 `none` 不构成 VM 指令。

[稀疏行](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Sparse.lean)以 0 表示缺位，沿继承的父链查找严格正且更小的数。缺父列时本列停在当前值。各列顶值组成新的对角线；其候选指针来自顶端下方一行的父链根。若末列顶值大于 1，继续在这个新输入上确定复制根。每次递归的末值严格减小，见 `Layer.extract_lt`。

[展开指令](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Expand.lean)在末列顶值等于 1 时用本地矩阵指令复制链接，同时周期复制顶值。返回下层时，以根高为参考行，沿该行可回到根的列才提升。提升留下的行重复引用参考行的父列。每个新块首列延续前一个块末端的链接。最后用上层返回的数作为各列顶值求和还原。

| 声明 | 结论 |
| --- | --- |
| [`One.progress`](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Progress.lean) | 对首项为 1 的非空正整数词，每个自然数指标都能产生结果。 |
| [`One.correct`](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Correct.lean) | 复制根严格在末列左侧。旧末列前的数保持不变，若有副本则新块首项恰好减一。 |
| `One.preserves`、`One.step_lt`、`One.total` | 结果仍合法，字典序严格下降，生成域内任意非空状态都可以继续执行。 |
| [`One.flat_instruction`](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Flat.lean) | 平坦标准词上，所有指标的结果与平坦 VM 一致。 |
| [`One.routes`、`One.segment`](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Routes.lean) | 两个入口的展开公式对所有指标成立。从 `[1,3]` 实际生成的词中有一个序型恰为 ε₀ + ω 的子序。 |

### 对角线的两种查找

[Diagonal.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Diagonal.lean) 在同一份列图上直接走稀疏行。处于高度 r+1 时，先取第 r 行的父列 p。若 p 在 r+1 行缺位，落到第 r 行停止；若 p 恰在 r+1 行封顶，也停止；只有 p 继续向上延伸时才向左追踪。零高列的查找在本列结束。

`walk_spec` 区分两种停点。落到缺位下方时，地址就是压缩查找的终点；同高封顶时，停点的顶值不小于原列顶值，且继续沿第 r 行追踪会得到同一终点。因此虽然候选指针可能不同，`seek` 对所有不超过原列顶值的阈值返回同一结果。`parent`、`next`、`diagram` 依次得到实际父列、下一差分行和各列图相等。

[RootSearch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RootSearch.lean) 的 `search` 只接收层和末列号，不接收复制次数。它保存终止层和等待回填的层。对每个 d，`run` 证明复用原回填操作执行这份记录与 `resolve` 的结果相同，包括失败分支。`active` 证明合法词末值 z > 1 时一定能找到根 j < n，继续提取的次数至多 z−2，输出长度为 n+d·(n−j)。这是一次指令内部的界，不能用它推出连续执行任意多条指令的良基性。

### 从稀疏行重建坏根

[RowScan.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RowScan.lean) 的 `First` 是建行所需的不变量：若 i 的父列为 p，那么 p+1 的父列也是 p，且 p+1 的读数不小于 i 的读数。它在初始行成立。差分时两边减去同一个父值；提取时用 `boundary` 证明，父链尽头的右邻恰好在上一行封顶。由此可在任意次差分与提取后继续使用该不变量。

[RowProbe.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RowProbe.lean) 的 `probe` 沿下方父链移动，读取上方不小于目标地址的首个非空格，再检查它与下一格是否连续。若目标 p 在上方有值，则 p+1 也有值，连续性检查通过。若目标为空，首个非空格是 p+1，其值不小于阈值，且下方父链在 p 终止。两种情况都不会误选父列。`probe_eq` 的前提是查询阈值不高于当前差分值。

[RowBuild.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RowBuild.lean) 从首行逆向查找开始逐行作差。每列用底值加一作为读取预算，耗尽返回 `none`。[RowTransfer.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RowTransfer.lean) 区分省略父地址和显式指定无父地址。`all_columns` 对合法词、任意次提取、任意行和列证明：整行读数与父地址等于层模型的结果，读列总是成功且给出同一列图和顶值。

[RowRoot.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RowRoot.lean) 的 `root_eq` 将稀疏建行器找出的根与每个复制次数下的 `resolve` 对齐。对非空合法词，`no_root` 说明无根当且仅当末项为 1；空词读取末项的默认值也是 1，但空词没有 VM 出边。

## 1-Y 的路径序与初始段

[Prefix.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Prefix.lean) 证明同一个词的展开随指标按前缀递增。直接复制时，后续复制保留旧块；递归提升时，复制根与指标无关，较短输出范围内的顶值和父列都一致。回填只读取本列和更早的列，所以结果也一致。取指标 0 恰好删掉末项。

[Order.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Order.lean) 的 `barrier` 证明：若 a 是 b 的前缀，从 b 出发的路径终点要么仍以 a 为前缀，要么从 a 可达。因为每步都保留末项之前的内容，路径不能跳过 a。结合各分支的前缀关系，可对有限路径归纳得到 `compare_from`。所有种子可以从更高的共同种子到达，所以 `comparable` 覆盖整个标准生成域。

对标准词 x、y，`paths` 证明 x 的字典序严格小于 y 当且仅当从 y 可以经非空路径到达 x。`below_iff` 的非严格比较允许零步。`covers` 给出一步覆盖。这三条结论都不要求先证明全域终止。

[Threshold.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Threshold.lean) 的 `flat_iff` 证明严格小于 `[1,2,4]` 的标准词恰好是平坦标准词：由路径等价，必须先从这个入口展开到某个阶梯词，此后所有指令都留在平坦域。反过来，每个平坦词都已在入口之前。`threshold_type` 因而将整个严格前段标定为 ε₀。`below_terminates` 还覆盖入口本身。

## 1-Y 中序型恰为 |0-Y| 的初始段

[First.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/First.lean) 的 `First.initial_type` 给出不依赖全域终止的等式：

```text
type { w : 1-Y 标准词 | w < [1,3] } = type Zero.Native.Earlier = sup_h β(h)
```

这里取严格前段。入口本身也终止，但不计入左侧序型。相同的词在两种 VM 中可以有不同排名，例如 0-Y 的 `[1,3]` 只有 ε₀。

1. [Taper.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Taper.lean) 构造列带 T(n)：第 i 列高 i，所有有效链接都指向前一列。读数为 P(n) = `[1,2,4,…,2ⁿ]`，恰好是 `[1,3]` 取指标 n 的结果。列带带有下降标记，满足逐行回溯条件，且所有被引用的行在父列中都有读数。这三个条件合称 `Chart`，在展开后保持。
2. [Mask.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Mask.lean) 证明遮去稀疏行的缺位后仍能找到原父列，进而恢复列高和顶值。[Three.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Three.lean) 的 `Chart.instruction_eq` 把每个指标的展开与矩阵指令对齐。`through_three` 证明所有不大于 `[1,3]` 的标准词都可及。
3. 在从 `[1,3]` 出发的 VM 上记最小排名为 H。`First.full_domain` 用路径比较证明这个生成域恰好覆盖直到入口的所有标准词。`First.chart_height` 双向模拟每条指令，将 H(P(n)) 化为 T(n) 在所有带标记列带上的排名。
4. [Padding.lean](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Padding.lean) 允许添加前缀和额外高行，要求旧链接的地址随前缀平移。先展开并截取前缀，消去末列多出的行，再同步复制，就能把源指令模拟为目标的非空路径。[PaddedRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/BM4/PaddedRank.lean) 的 `MarkedDomain.padded` 由此证明补行不会降低排名。

T(h+1) 的末两列覆盖高度 h+1 的矩阵种子，固定 n 行的对角阵又覆盖 T(n)。因此 `First.lower` 与 `First.upper` 分别给出

```text
β(h) ≤ H(P(h+1))       H(P(n)) < β(n)
```

所有 P(n) 都是入口的直接后继，且穷尽所有直接后继。对两侧取上确界，得到 `First.limit`。再由排名等于严格前段序型，得到 `First.initial_type`。这里用到的是两族排名互相逼近，无须把两种 VM 的词逐个等同。

## 越过 [1,3] 后的第一个极限

[Successor.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Successor.lean) 证明每个标准词 w 都可以追加 1。先找一个以 w 为真前缀的标准词：如果 w 来自复制，把复制次数加一；如果来自删尾，直接取它的来源。截取多一项的前缀，再通过展开和截取把末项逐次减到 1。由 `successor_step`，新词的唯一直接后继是 w；结合路径比较，这说明 w 与追加 1 的词之间没有其他标准词。

[Unit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Unit.lean) 的 `unit_branch` 证明，对任意使输入合法的前缀 w，`w ++ [1,2]` 取指标 d 恰好得到 w 后接 d+1 个 1。末项的父列就在左邻，复制宽度为 1，所有副本的列高都为零。

`Beyond.start` 从 `[1,4]` 展开到 `[1,3,9]`，逐次降低末项得到 `[1,3,2]`，取指标 1 得到 `[1,3,1,3]`，再降低末项得到 `[1,3,1,2]`。`Beyond.classify` 证明严格低于这个入口的标准词恰分成两段：严格低于 `[1,3]` 的标准词，以及 `[1,3]` 后接 n 个 1 的词（n 从 0 开始）。因此

```text
type { w : 1-Y 标准词 | w < [1,3,1,2] } = |0-Y| + ω     Beyond.initial_type
```

`Beyond.through` 证明所有不大于这个入口的标准词都可及。这两个结论都不要求全域终止。

## 从相邻种子到全域终止

[Seeds.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Seeds.lean) 的 `seed_instruction` 对任意自然数 k、d 证明：

```text
[1,k+2][d] = [1,k+1,(k+1)²,…,(k+1)ᵈ]
```

右侧按指数 0 到 d 取值，共 d+1 项。两列输入的递归每深入一层，末值减一，根仍为 0。每次回填，若顶值为 bⁱ，第 i 列第 r 行就读出 bʳ·(b+1)ⁱ⁻ʳ。因此底行的幂底数增加一。例如 `[1,4][3] = [1,3,9,27]`。

[Triangle.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Triangle.lean) 把这个计算推广到任意合法词 w。记 T(w) 为 `Triangle.encode w`。把 w 的第 i 项放在坐标 (i,i)，再依下式算到底行：

```text
A(i,i) = w[i]
A(i,r) = A(i,r+1) + A(i-1,r)    (r < i)
T(w)[i] = A(i,0)
```

每行在有效范围内严格递增，因此差分搜索首先命中左邻。第 i 列恰有 i 条链接；顶行的左邻缺位，所以搜索停止。提取出的值、有效范围内的候选指针与原词一致；`recover_resolve` 证明从提取层递归求得的结果也相同。

[Synchronize.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Synchronize.lean) 分两种情况：

- 末项大于 1：复制时，块首与块内各列都保持列高等于列号、父链接指向左邻。`commute` 给出每个指标 d 的等式 T(w)[d] = T(w[d])。
- 末项等于 1：原指令直接删尾。由 `drop`，提升后取指标 0 可得到同一结果的编码。正指标可能给出额外后继，不能由上述等式处理。

[Extra.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Extra.lean) 的 `embedding` 将 T 限制到标准词，保持并反映字典序。`raise_seed` 证明 T 把每个种子送到下一个种子，`cofinal` 证明像在整个生成域中共终。这些结论只使用有限路径。

定义 `Extra z` 为 T(z) 的每一个正指标后继都可及。若种子 `[1,k+2]` 已可及，`next_seed` 证明下一种子可及当且仅当所有不大于该种子的末项为 1 的标准词 z 都满足 `Extra z`，这里的上界是**提升前**的 `[1,k+2]`。`four` 代入已证的 `three_accessible`，将 `[1,4]` 的问题限制在序型已经标定的前段内。`criterion` 给出全域版本。它们尚未证明所有这些正指标后继可及。

## 三角形提升的区间分解

以下名称相对于 `One.Triangle`。记 S(w) 为 w 末尾追加 1，T 为三角形编码。对每个标准词 w，定义半开区间

```text
B(w) = { x : 1-Y 标准词 | T(w) ≤ x < T(S(w)) }
```

[Block.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Block.lean) 和 [Partition.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Partition.lean) 的 `partition` 证明每个标准词恰好属于一个区间。记区间索引为 π(x)。`project_lt` 给出 π(x) < w 当且仅当 x < T(w)。这些结论成立于整个生成域，未使用全域良基性。

投影的关键是 `projection`。从 x 执行一步得到 y 时：

- 若 x 大于区间最小点，T(π(x)) 是 x 的真前缀，删尾前缀仍覆盖它，故 π(y) = π(x)。
- 若 x 等于区间最小点，则从 π(x) 到 π(y) 恰为一条源指令。末项大于 1 时用 `commute`，末项等于 1 时使用原词的删尾指令。

[Local.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Local.lean) 的 `localVM w` 只保留两端都在 B(w) 内的原指令。由区间凸性，`local_paths` 将其非空路径与区间内的字典序对齐。给定 w 可及，`next_iff` 证明 T(w) 可及等价于所有 z < w 的局部 VM 都终止：先按源指令归纳处理区间之间的变化，再按局部可及性归纳处理区间内部的变化。

```text
[1,4] 可及  ↔  对每个 z < [1,3]，localVM z 终止      four_iff
1-Y 全域终止 ↔  对每个标准词 z，localVM z 终止          global_iff
```

这里的局部 VM 到达下端点就停止，无需证明离开区间之后的任何状态可及。右侧的一般情形仍待证明。

### 区间内的共终序列

取非空 w，末列编号为 j。由 [Plateau.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Plateau.lean) 的 `unit_instruction`，T(S(w)) 取指标 d 得到 `plateau w d`。前 j+1 列就是 T(w)，随后追加 d 列。第 i 列高 min(i,j)，顶值为 w[min(i,j)]，每条有效链接指向左邻。按列从顶向下回填即得输出。d = 0 时得到区间最小点。

[Shelf.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Shelf.lean) 证明从输出重新搜索时，列高、地址与顶值可以恢复。j > 0 时，提取层第 i 列的候选指针是 min(i,j)−1。所有副本都回到 j−1，不能直接拿重复后的顶值列表重新初始化指针。

`point_lt`、`block_cofinal` 证明这些展开在 B(w) 中严格递增且共终。`local_cut` 因而把局部终止性归约为这些展开在局部 VM 上的可及性。[Width.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Width.lean) 的 `width_eq`、`width_limit` 证明，若局部 VM 终止且 w 非空，则区间序型为各展开局部排名的上确界，是至少为 ω 的极限序数。若 T(S(w)) 可及，`successor_width` 给出

```text
严格前段序型(T(S(w))) = 严格前段序型(T(w)) + 序型(B(w))
```

### 二次幂边界与全 1 索引

令 P(n) = [1,2,4,…,2ⁿ]，U(n) 为 n+1 个 1。T(U(n)) = P(n)。[Powers.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Powers.lean) 把前面的排名上下界收紧为逐层等式。P(h+1) 对应的列带展开 d 次后仅需 h 行，由 D(h,h+d) 补行覆盖。每个直接展开的排名因而严格小于 β(h)，结合 `First.lower` 得

```text
1-Y 中 P(h+1) 的排名 = 0-Y 中 [1,h+2] 的排名 = β(h)    First.power_seed
```

[Units.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Units.lean) 的 `units_terminate` 给出每个全 1 索引的局部终止性。由区间加法和[矩阵排名吸收律](bms.md)，消去等式两侧相同的左加数 β(h)，得到

```text
序型(B(U(h+1))) = β(h+1)                    units_width
sup_h 序型(B(U(h+1))) = |0-Y|               units_limit
```

例如 U(2) = [1,1,1]，对应区间是从 [1,2,4] 到 [1,2,4,8]，含左端点、不含右端点，序型恰为 β(2)。这里取上确界的索引只包含全 1 词，尚未覆盖 `four_iff` 要求的所有索引。

## 拼接与二列重复块

记 ρ(w) 为可及标准词 w 的严格前段序型，即 `Triangle.before`。这里不要求 1-Y 全域终止。

[Offset.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Offset.lean) 从原指令的搜索规则证明：把非空合法后缀 w 放到长度为 k 的前缀 u 后，w 中每个有效父地址平移 k，差分、列高、顶值不变。首项 1 不可能找到更小的正数，所以搜索不会越过后缀的左边界。每次提取都保持这一性质。

[CopyOffset.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CopyOffset.lean) 将地址平移传过末列复制和逐行回填。[LiftOffset.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/LiftOffset.lean) 的 `Offset.append_exec` 处理递归提升：若 w 和 u ++ w 合法，w 以指标 d 执行到 v，则 u ++ w 以同一指标执行到 u ++ v。后缀清空后才轮到前缀。

[Addition.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Addition.lean) 的 `Offset.append_acc` 和 `Offset.append_rank` 由此得到：**若 u、w 是可及标准词，且 u ++ w 也是标准词**，则拼接结果可及，且

```text
ρ(u ++ w) = ρ(u) + ρ(w)
```

不能从两段各自可生成直接推出拼接结果也可生成。证明中，`Offset.rank_le` 先把 ρ(x) ≤ α 化为每个直接展开的排名都小于 α，再用同一指标的双向对应分别证明加法的上界和下界。

取 p ≥ 2。[Repeat.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Repeat.lean) 的 `Repeat.instruction_eq` 证明 [1,p,2] 取指标 d 恰好得到 d+1 份 [1,p]。例如，指标 2 把 [1,3,2] 展开为 [1,3,1,3,1,3]。每个新块的首列为 1，次列顶值 p−1，回填后恢复为 p。

[Multiples.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Multiples.lean) 的 `Repeat.standard` 从 [1,p+1] 展开到 [1,p,p²]，再降低末项到 2，给出所需的生成证明。`Repeat.accessible_iff` 证明 [1,p,2] 可及当且仅当 [1,p] 可及。设 α = ρ([1,p])，则

```text
ρ(d+1 份 [1,p]) = α · (d+1)              Repeat.finite_rank
ρ([1,p,2]) = α · ω                       Repeat.exact_rank
ρ([1,3,2]) = |0-Y| · ω                   Repeat.three
```

最后一式使用已证的 [1,3] 可及性。`Repeat.through` 覆盖所有不超过 [1,3,2] 的标准词；它没有覆盖 [1,4] 之前的全部标准词。

## 单块机器与指数排名

称非空标准词中只有首项为 1 的词为单块词。例如 [1]、[1,3,2] 是单块词，[1,3,1,3] 不是。[Prime.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Prime.lean) 的 `Prime.machine` 只保留原机器中起点与终点均为单块词的指令，没有增添边。`Prime.acc_iff` 证明对每个单块词，两台机器的可及性等价；`Prime.terminates_iff` 将等价推广到全域，因为所有种子都是单块词。

证明按单块词的末项分情况：

1. [1] 的原指令到达空词，单块机器中没有后继。
2. 末项为 2 时，左侧唯一更小的正数是首项 1。设去尾的词为 u。[Single.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Single.lean) 的 `Prime.two` 证明指标 d 给出 d+1 份 u。单块机器保留指标 0 的去尾步骤。其他结果由 u 的可及性和拼接加法处理。
3. 末项大于 2 时，[Linked.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Linked.lean) 的 `Prime.large` 证明每个直接展开都是单块词。复制和递归提升都保留首列之外各列的底行父链接，回填的两个正数之和至少为 2。

[Index.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Index.lean) 用单块词中严格排在 x 之前的词定义序型 π(x)。若 x 在原机器中可及，`Prime.path_iff` 证明通往较小单块词的非空路径与字典序等价。原指令进入重复块时，任何不超过该重复块的单块词都不超过第一份 u，因而指标 0 足以覆盖这些词。

[BasePower.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BasePower.lean) 和 [PrimePower.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PrimePower.lean) 的 `Prime.power` 得到精确换算：

```text
ρ(x) = ω ^ π(x)                  x 为可及单块词
π([1]) = 0                       ρ([1]) = 1
π(u ++ [2]) = π(u) + 1           ρ(u ++ [2]) = ρ(u) · ω
```

第三行要求 u ++ [2] 为可及单块词。末项大于 2 时，分支随指标严格递增，π(x) 是这些分支单块排名的上确界，指数函数在此上确界处连续。代入 [1,3] 得 `Prime.three`：|0-Y| = ω ^ π([1,3])。下面通过矩阵模拟确定等式中的指数。

[PrimeLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PrimeLimit.lean) 的 `Prime.localMachine w` 把单块机器限制到 B(w)。三角形编码 T 把非空词变为单块词。结合区间投影，得到：

```text
1-Y 全域终止 ↔ 对每个标准词 w，Prime.localMachine w 终止                 Prime.all
[1,4] 可及 ↔ 对每个 [1,2] ≤ w < [1,3] 的标准词，Prime.localMachine w 终止   Prime.mixed
```

后一条用 [1,3] 的可及性消去了所有 w < [1,2] 的情形。区间索引 w 本身仍遍历指定范围内的全部标准词；单块限制只施加于区间内的机器状态。

## 正行数的指数固定点

[Solid.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Solid.lean) 中，`Prime.Solid` 要求除首列外每列都有底行链接。非空且满足该条件的带标记矩阵读出单块词。在列偏移 o > 0 的补行模拟中，`Prime.simulate` 保证每次模拟的终点仍满足这个条件：

- 源矩阵的末列高度为零时，直接去掉目标末列，避免展开目标多出来的行。
- 末列高度为正时，先把目标末列降到相同高度，再同步复制。复制根的地址至少是 o，所以不会复制首列的 1。中间状态只须满足矩阵路径条件。

[RowFixed.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RowFixed.lean) 的 `Prime.follow` 把这些非空矩阵路径读成严格下降的标准词。`Prime.lower_index` 对源 VM 归纳，比较源排名与目标单块排名。取 h > 0，把高度 h+1 的矩阵种子放在 P(h+1) 的最后两列，偏移恰好为 h，由此得到

```text
β(h) ≤ π(P(h+1)) ≤ ω ^ π(P(h+1)) = ρ(P(h+1)) = β(h)
```

因此 π(P(h+1)) = β(h)，且 ω ^ β(h) = β(h)。零行 β(0) = ω 不满足这个等式。令 H = |0-Y|，对正行数取上确界，再用指数函数的连续性和严格单调性得到：

```text
ω ^ H = H                  Prime.zero_fixed
π([1,3]) = H               Prime.three_index
π([1,3,2]) = H + 1         Prime.three_two_index
```

[EpsilonIndex.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/EpsilonIndex.lean) 用 ε 函数给正行数的固定点编号。令 ξ(h) 为满足 ε_{ξ(h)} = β(h+1) 的唯一序数，ξ = sup_h ξ(h)。因 β(1) = ε₀ 且各行序型严格递增，ξ(0) = 0，ξ(h) ≥ h，ξ 是非零极限序数。因此 ε_ω ≤ H = ε_ξ。编号由已证明的固定点反求，尚未独立计算 ξ。上述结果均不需要 1-Y 全域终止。

## 混合区间内的一行矩阵

以下短名相对于 `One.Period`。设 p 是可及单块词，要求 z = p ++ [2,4] 本身也在生成域中。对一行矩阵 x，记 v 为其 0-Y 读数，定义

```text
push(p,v) = p ++ v.map (· + 1)
```

[Period.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Period.lean) 的 `Cycle` 跟踪第 0 行上的复制。设待展开列号为 n，唯一父链接指向 j。复制后，原块内的地址按宽度 n−j 周期重复；指向 j 之前的链接仍用原地址。`read` 证明投回原列后，逐行回填所得的读数不变。

[ShiftFlat.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ShiftFlat.lean) 和 [FlatBlock.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FlatBlock.lean) 处理平坦后缀的两种末项：

- 末项大于 1：每个数字加 1 不改变后缀内部向左寻找较小正数的结果。末列仍只有一条链接，顶值仍为 1。由周期读数公式，所有指标下的展开与先执行平坦指令、再做 push 一致。
- 末项为 1：平坦指令去尾。加 1 后末项为 2，原机器会生成整块重复。单块机器只保留去尾的结果，指标 0 正好给出这个结果。此时对应的是步骤关系，不能要求每个指标都留在单块域内。

[FlatRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FlatRank.lean) 的 `transport`、`recover` 在后缀非空时给出两个方向的步骤对应。记 π 为单块排名，ρ 为原机器排名，r(x) 为矩阵排名。沿矩阵 VM 归纳得到

```text
π(push(p,v)) = π(p) + r(x)             rank
ρ(push(p,v)) = ρ(p) · ω ^ r(x)         full_rank
```

[StairCopy.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/StairCopy.lean) 证明 z 取指标 d 恰好得到 p ++ [2,3,…,d+2]。这些后缀来自一行对角阵，排名共终于 ε₀。[StairLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/StairLimit.lean) 因而证明 z 可及，π(z) = π(p) + ε₀，ρ(z) = ρ(p) · ε₀。[FlatStrip.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FlatStrip.lean) 的 `iso` 进一步给出一行矩阵与半开区间 [p,z) 中**全部单块词**的序同构。满射性使用单块排名之差恢复矩阵排名；空矩阵对应 p。

具体地，从 [1,4] 展开并降低末项得到 [1,3,3]。其指标 1 的展开是 [1,3,2,5]，再降低末项得到 [1,3,2,4]。令 H = |0-Y|，则无需全域终止就有

```text
π([1,3,2,4]) = H + ε₀                 top_index
ρ([1,3,2,4]) = H · ε₀                 top_rank
x ≤ [1,3,2,4]  ⇒  x 可及              through
```

这里的半开单块区间只覆盖 B([1,2]) 的一部分。该混合区间的上端点是 T([1,2,1]) = [1,3,6]，上述定理尚未覆盖整个区间。

## 后缀加一的适用域

设 p 是可及的标准单块词，矩阵 s 满足 `Chart`，即有标记、父链接堆叠且引用行有支撑。令 v 为 s 的底行读数，z = p ++ v.map Nat.succ。**还需独立证明 z 是标准词。** 在这个前提下，[ShiftRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ShiftRank.lean) 给出 z 的可及性和两个精确等式，其中 μ 是带标记矩阵 VM 的排名：

```text
π(z) = π(p) + μ(s)
ρ(z) = ρ(p) · ω ^ μ(s)
```

1. [ShiftRows.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ShiftRows.lean) 与 [ShiftColumns.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ShiftColumns.lean) 证明正高度列的父地址整体平移 p 的长度。原零高度列变为高度 1，新增的底行链接指向整词的第 0 列。第二次差分后，后缀与源矩阵的稀疏读数和搜索路径对齐。
2. [ShiftCopy.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ShiftCopy.lean) 证明复制时新增链接仍指向第 0 列。[ShiftRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ShiftRead.lean) 的 `fill` 对列号和剩余行数递归，得到正行读数不变，底行恰好加一。末列有正高度时，两个 VM 逐指标给出对应的后继。
3. 原末列高度为零时，z 的末项为 2。完整 VM 可能复制去尾后的整词，多份复制会出现第二个 1。[ShiftBlock.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ShiftBlock.lean) 的 `transport` 与 `recover` 在单块域内证明两个方向的模拟，此时只保留去尾。对矩阵 VM 的后继归纳得到 π 的加法公式，再用 `Prime.power` 得到 ρ。

若 p ++ [2,4] 也是标准单块词，[ShiftBound.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ShiftBound.lean) 的 `bound` 证明落入该端点以下的标准拼接必须满足 μ(s) < ε₀。取前三个二次幂 [1,2,4] 的矩阵，μ(s) = ε₀，加一得到的 [2,3,5] 却小于 [2,4]。因此 `excluded` 排除了 p ++ [2,3,5] 以及它的所有延长。具体地，**[1,3,2,3,5] 不在生成域中**。对更长的二次幂序列，`no_taper` 由前缀封闭性得到同一结论。

## 端点 [1,3,2,5] 的实际分支

[Return.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Return.lean) 的 `instruction_eq` 直接计算原生指令。末列有两条指向列 2 的链接，顶值为 2，因此还要提取一次。上层在列 2 处复制常数 1，返回时各列的高度依次为 1、2、3、……。按行回填后得到：

```text
u = [1,3,2,5]
u[d] = [1,3] ++ [2,4,8,…,2^(d+1)]          d ≥ 0
u[0] = [1,3,2]                             ρ = H · ω
u[1] = [1,3,2,4]                           ρ = H · ε₀
```

[ReturnLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnLimit.lean) 证明这些分支严格递增，且对 u 以下的每个标准词 x，都有某个 d 使 x < u[d]。由前两个分支的可及性，`criterion` 将 u 可及等价地化为对每个自然数 d 证明 u[d+2] 可及。给定 u 可及，`limit` 得到 ρ(u) = sup_d ρ(u[d+2])。下面构造这一可及性证明，并计算上确界。

## 共享首项的拼接与区间序型

设 p、x 是标准单块词，p 可及且 x < [1,3]。把 x 的首项 1 换成 p，记作 G(p,x) = p ++ x.tail。例如 G([1,3], [1,2,4,8]) = [1,3,2,4,8]。对属于标准单块域的 y = G(p,x)，[GraftRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/GraftRank.lean) 证明 y 可及，并给出

```text
π(y) = π(p) + π(x)
ρ(y) = ρ(p) · ρ(x)
```

右乘顺序来自 ω^(π(p)+π(x))。与读数加一不同，G 保留 x 的每个正位置上的数值。

1. [Graft.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Graft.lean) 保持地址 0，把正地址 i 送到 i + p.length − 1。若 x 不止一项，它的第二项必为 2。底行搜索 2 时只能命中整词开头的 1；搜索更大的值时至迟在这个 2 处停止。因此插入的部分不会截获搜索。对每次差分归纳，得到各列的高度、顶值和父地址对应。
2. [GraftLast.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/GraftLast.lean) 的 `unit_roof` 沿生成路径证明 [1,3] 以下的标准词都有满足 `Chart` 的源矩阵。因此末列顶值为 1。若末项大于 2，复制根不可能是第 0 列：否则由父列高度约束，末列只有一条链接，末项只能是 1 + 1。复制根与末列都平移，块宽不变。[GraftCopy.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/GraftCopy.lean) 将地址对应传过任意次数的复制和逐行回填。
3. [GraftStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/GraftStep.lean) 的 `commute` 对末项大于 2 的词逐指标证明完整指令交换。若末项为 2，单块后继只能是去尾。[GraftBlock.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/GraftBlock.lean) 在这两种情形下都给出双向模拟。到 x = [1] 时，目标恰好回到 p。

取 p = [1,3]，x = [1,2,4,…,2^(d+1)]。拼接结果就是 u[d]，由实际指令保证标准性。[ReturnRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnRank.lean) 结合 `First.power_type` 得到

```text
ρ(u[d]) = H · β(d)                     child_rank
ρ(u)    = sup_d (H · β(d)) = H · H    exact_rank
π(u)    = H + H                       exact_index
```

这里 H = |0-Y| = sup_d β(d)，最后一步使用 ω^H = H 和 ω 指数的严格单调性。`through` 覆盖所有不大于 u 的标准词，不要求 1-Y 全域终止。

[ReturnMap.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnMap.lean) 的 `generated` 证明每个小于 [1,3] 的标准单块词 x 都能这样拼接：先在某个二次幂分支下找到 x，再沿单块路径逐步搬运。[ReturnStrip.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnStrip.lean) 用 π(y) − H 恢复原像的排名，得到序同构 `iso`。因此 **[1,3] 至 [1,3,2,5] 的左闭右开单块区间序型恰为 H**。该区间未到达 B([1,2]) 的上端点 [1,3,6]。

## 重复双列与有限幂的极限

记 D = [2,5]，Dⁿ 表示顺序拼接 n 个 D。设 p 是可及的标准单块词。以下排名公式均要求所得整词属于标准单块域，幂和乘法使用序数运算。

[DoubleShape.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/DoubleShape.lean) 和 [Double.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Double.lean) 把基本列计算推广到任意合法的 p ++ D。末尾 2 的父列读数为 1；5 在底行和第一差分行都指向这个 2。提取后以 2 所在的列为根，回填依次产生 2、4、8、……。[DoubleRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/DoubleRank.lean) 结合共享首项的拼接定理，给出 ρ(p ++ D) = ρ(p) · H。

在 p ++ [2,5,3] 中，末尾 3 跳过 5，指向 2。差分值为 1，复制块恰为 D。[DoubleCopies.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/DoubleCopies.lean) 的 `repeat_eq` 与 [DoubleLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/DoubleLimit.lean) 的 `finite_rank`、`limit_rank` 证明：

```text
(p ++ [2,5,3])[d] = p ++ D^(d+1)
ρ(p ++ D^(d+1))   = ρ(p) · H^(d+1)
ρ(p ++ [2,5,3])   = ρ(p) · H^ω
```

每个中间前缀的标准性由整词的标准性推出。指标 0 保留一个 D；分支严格递增，所以取排名上确界时可以省去后继运算。

### 从 [1,3,3] 生成端点

[Cross.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Cross.lean) 与 [CrossRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CrossRead.lean) 直接计算 [1,3,3] 的跨块提升。指标 d 给出 d+1 对数，按 i = 0,…,d 排列，第 i 对是 (2^i, 2^(i+1)+1)。偶列高度为 i，指向前一偶列；奇列高度为 i+1，指向同对偶列。两类列的顶值分别为 1 和 2。

指标 2 给出 [1,3,2,5,4,9]。取前缀 [1,3,2,5,4] 后降低末项，就得到标准词 z = [1,3,2,5,3]。令 p = [1,3]，利用 H · H^ω = H^(1+ω) = H^ω，[CrossRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CrossRank.lean) 无条件证明：

```text
ρ(z) = H^ω              Cross.exact_rank
π(z) = H · ω            Cross.exact_index
```

`Cross.through` 覆盖所有不大于 z 的标准词。对更大的 [1,3,3]，`Cross.criterion` 只需再证明每个指标 d ≥ 2 的分支可及。上述生成证明只用了一条有限路径，不能推出这些分支可及。

## 双列之后的一行矩阵

[BatchRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BatchRank.lean) 用 `Factor v α` 表示：对每个可及的标准单块前缀 p，若 p ++ v 也是标准单块词，则它可及，且 ρ(p ++ v) = ρ(p) · α。这个命题要求调用方给出拼接后的标准性证明。

[Batch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Batch.lean) 的 `Rooted v k` 要求首项 k 为正且严格小于其余各项。于是末尾追加 k+1 时，搜索会跳过所有其他项，回到 v 的首列。第 d 个分支由 p 后接 d+1 份 v 构成。若 k > 1、α > 0，并且 v 的因子为 α，则 `Factor.iterate` 给出 v ++ [k+1] 的因子 α^ω。

设 s 是一行生成矩阵，v 是其底行读数，α 是 s 的矩阵排名。记 tile(v) = [2,5] ++ v.map (· + 2)。[BatchAction.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BatchAction.lean) 的 `flat` 证明：

```text
ρ(p ++ tile(v)) = ρ(p) · H^(ω^α)
```

对矩阵 VM 归纳时有三种情况：

1. 空矩阵的排名为 0，tile 只留下 [2,5]，因子为 H。
2. 末列高度为 0，底行末项为 1，平移后得到 3。去尾后的块以 2 为严格最小项，整块重复使原因子取 ω 次幂，对应矩阵排名取后继。
3. 末列高度为 1，[BatchFlat.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BatchFlat.lean) 的 `twice` 证明加二后的指令与一行展开逐指标对应。[BatchWeight.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BatchWeight.lean) 的 `child_sup` 用复制长度严格增加和前缀路径证明各分支排名严格递增，`sup_weight` 将上确界传过两次序数指数。

[BatchStair.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BatchStair.lean) 证明 p ++ [2,5,3,5] 的第 d 个分支为 p ++ [2,5,3,4,…,d+3]，后半段即一行对角阵读数加二。对角阵排名共终于 ε₀，且 ω^ε₀ = ε₀，故该端点的因子为 H^ε₀。

[BatchBoundary.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BatchBoundary.lean) 从 [1,3,2,5,4,9] 截取前缀 [1,3,2,5,4]，以指标 1 展开得到 [1,3,2,5,3,6]，再将末项降低到 5。取 p = [1,3]，由 1 + ε₀ = ε₀ 得到：

```text
ρ([1,3,2,5,3,5]) = H^ε₀      Batch.exact_rank
π([1,3,2,5,3,5]) = H · ε₀    Batch.exact_index
```

`Batch.through` 证明不大于这一端点的所有标准词可及。

## 1-Y 的任意有限行与 H^H

取严格小于 [1,3] 的标准单块词 x。保留前缀 p，将 x 的首项 1 替换为 [2,5]，其余各项加一：

```text
pack(x) = [2,5] ++ map (· + 1) x.tail
ρ(p ++ pack(x)) = ρ(p) · H^ρ(x)
```

[PanelRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PanelRank.lean) 的 `full` 要求 p 可及，p 和拼接结果都是标准单块词。x 的可及性由 [1,3] 的可及性给出。这里的指数是完整排名 ρ(x)，而非单块排名 π(x)。

[Panel.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Panel.lean) 把源地址 0 送到 p 的长度，正地址 i 送到 p 的长度加 1 + i。多出的一列 5 不参与源词的父链：寻找 3 的父列时跳过它，寻找更大项的父列时先遇到 3。[PanelRows.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PanelRows.lean) 证明取差后对应位置的数值相等。[PanelTerminal.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PanelTerminal.lean) 用列复制和回填保持这个对应，只有底行的读数多 1。

对单块前驱作良基归纳。x = [1] 时直接使用 [2,5] 的因子 H。末项为 2 时，删除末项使 π 减少一个后继；目标末项 3 触发整块重复，因子由 α 变成 α^ω。末项大于 2 时，[PanelStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PanelStep.lean) 的 `commute` 逐指标交换展开与拼接，再由严格递增的分支取上确界。

[PanelBoundary.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PanelBoundary.lean) 的 `instruction_eq` 证明 p ++ [2,5,3,6] 的第 d 个分支为 p ++ [2,5] 后接 2^(i+1) + 1（0 ≤ i ≤ d）。这正是对 [1,2,4,…,2^(d+1)] 使用 pack。源词排名为 β(d)，因此分支因子为 H^β(d)。由 H = sup_d β(d) 和序数指数对指数变量的连续性，端点因子为 H^H。取 p = [1,3]，由 1 + H = H 得：

```text
ρ([1,3,2,5,3,6]) = H^H      Panel.exact_rank
π([1,3,2,5,3,6]) = H · H    Panel.exact_index
```

`Panel.through` 证明不大于该端点的所有标准词可及，不需要全域终止假设。

## 1-Y 的成对阶梯

令 u = [1,3,2,5,4]。[Ladder.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Ladder.lean) 的 `pairs` 证明复制区内每一对的第一列高 1，指向上一对的第一列；第二列高 2，两条边都指向本对第一列。两列的顶值分别为 1 和 2。[LadderRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/LadderRead.lean) 据此从左向右回填，得到完整基本列：

```text
u[d] = [1,3] ++ [2,5, 3,6, …, d+2,d+5]     d ≥ 0
```

[LadderLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/LadderLimit.lean) 的 `criterion` 去掉前两个已知可及的分支：u 可及等价于对所有 d，u[d+2] 可及。归约后的首个分支是 [1,3,2,5,3,6,4,7]。给定 u 可及，`limit` 表明 ρ(u) 是全部分支排名的上确界，`lower_bound` 给出 ρ(u) > H^H。这里每对的两项都增加 1，与 [1,3,3] 展开时按二次幂增长的数对不同。

## 1-Y 的分层作用与下一个 ε 数

[Tower.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Tower.lean) 的 `Acts k v α` 把块 v 对排名的作用按层数 k 递归定义。第 0 层是 `Batch.Factor`，把完整排名右乘 α。第 k+1 层要求：对任意在第 k 层具有因子 β > 1、首项 k+2 且其余各项更大的块 w，拼接 w ++ v 后，第 k 层因子为 β^α。因子是序数，层数是有限自然数。这里的层数描述 1-Y 内部的嵌套深度。

`Acts.finite` 由序数乘法和指数的结合公式处理重复块。`Acts.limit` 将高层的上确界逐层下传，到第 0 层才用实际 VM 分支计算排名。每次传递都保留前缀的最小项条件，确保下一次查找能够回到正确的根列。

[TowerRoot.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TowerRoot.lean) 与 [TowerFrame.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TowerFrame.lean) 允许根块 v 长度任意。把 x 的首项替换成 v，其余各项加 k+1。源地址 0 对应 v 的首列，正地址接在整个 v 后面。[TowerStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TowerStep.lean) 的 `commute` 验证末项大于 2 时这个替换与指令交换。末项为 2 时使用 `Acts.iterate`。因此对任意在 [1,3] 以下的标准单块词 x，[TowerRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TowerRank.lean) 的 `full` 把第 k 层的因子 β 变成 β^ρ(x)。取所有有限行的上确界，`pair` 得到：

```text
Acts k [k+2,k+5] H     对所有自然数 k
```

现在从最右边的数对开始，逐层合并 u[d] 的后缀。[TowerLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TowerLimit.lean) 的 `action` 和 `rank` 给出：

```text
T(0) = H                       T(d+1) = H^T(d)
ρ(u[d]) = H · T(d)             L = sup_d T(d)
H^L = L                        H · L = L
ρ(u) = π(u) = L = ε_(ξ+1)      其中 H = ε_ξ
```

`accessible` 由所有分支的可及性消去 `Ladder.limit` 的前提。`epsilon_eq` 用两侧界标定 L：由 H < L 和 ω^L = L 得 ε_(ξ+1) ≤ L；由 ε_(ξ+1) 对界下序数乘方封闭，逐项归纳得 T(d) < ε_(ξ+1)，故 L ≤ ε_(ξ+1)。

`calibrated` 与 `through` 均无全域终止前提。由此覆盖不大于 [1,3,2,5,4] 的所有标准词。更大的 [1,3,2,5,4,9] 是 [1,3,3] 的第 2 个分支，尚不在此范围内。

## 交错分支的第二次展开

令 C(k) 为 [1,3,3] 的第 k 个分支，P(k) 为 C(k) 去掉最后一对后的前缀。[Ray.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Ray.lean) 的 `spine` 与 `tip` 证明最后一对的列高为 k、k+1，顶值分别为 1、2。最后一列的所有父指针都指向同一对的第一列。上层展开只复制一列；[RayFill.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RayFill.lean) 的 `values` 证明回填时每新增一列，其底行读数就翻倍。

[RayStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RayStep.lean) 给出的等式对所有自然数 k、d 成立：

```text
C(k)[d] = P(k) ++ [2^k, 2^(k+1), …, 2^(k+d)]
C(2)[0] = [1,3,2,5,4]
C(2)[1] = [1,3,2,5,4,8]
```

[RayLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RayLimit.lean) 的 `first_iff` 用已经证明的 C(2)[0] 可及性，将 C(2) 可及归约为所有 C(2)[d+1] 可及。每个后继分支比前一项多一个末项，因而排名严格递增。`limit` 在 C(k) 可及的前提下给出其排名等于全部分支排名的上确界。

## 任意多个 4 与 ε 下标的极限

记 B(k,n) 为 [k+2,k+5] 后接 n 个 k+4。它在第 k 层的作用因子为 ε_(ξ+n)，其中 H = ε_ξ。对 n 归纳时，必须同时处理所有 k，因为复制时每一块都要升高一层。

[BandShape.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BandShape.lean) 证明：在满足第 k 层前缀条件的合法输入中，B(k,n+1) 的首列高 1，其余各列高 2，且两条边都指向首列。第二列的顶值是 2，其他列的顶值都是 1。[Band.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Band.lean) 证明复制后每块的首列指向上一块首列。[BandRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BandRead.lean) 逐列回填，[BandStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BandStep.lean) 得到完整指令等式：

```text
(p ++ B(k,n+1))[d] = p ++ B(k,n) ++ B(k+1,n) ++ … ++ B(k+d,n)
```

[BandRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BandRank.lean) 的 `epsilon_eq` 证明，从任意 ε_α 开始迭代 x ↦ (ε_α)^x，有限次迭代的上确界是 ε_(α+1)。将这一结论用于上式的 d+1 个块，`factor` 就从第 n 次重复得到第 n+1 次重复的作用因子。

[BandLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/BandLimit.lean) 的 `repeat_step` 证明 [1,3,2,5,4,5] 的第 d 个分支为 [1,3] ++ B(0,d+1)。对 n ≥ 1，H 严格小于 ε_(ξ+n)，左侧的 H 被右侧的 ε 数吸收。n = 0 时两者相等，必须保留乘积。

```text
ρ([1,3,2,5])                     = H · H
ρ([1,3,2,5] ++ n 个 4)           = ε_(ξ+n)       n ≥ 1
ρ([1,3,2,5,4,5]) = π([1,3,2,5,4,5]) = ε_(ξ+ω)
```

`Band.through` 无条件覆盖该端点及以下的全部标准词。它尚未覆盖以 [4,8] 结尾的 C(2)[1]。

## 二次幂后缀的逐行求和与共终性

记 R(k,n) = C(k)[n]。在 R(k,n+1) 中，最后两列的高度是 h = k+n 和 h+1，顶值均为 1。末列的每条父指针都指向它的左邻列。[CascadeShape.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CascadeShape.lean) 的 `profile` 和 `shape` 从输入词推导这些条件。[Cascade.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Cascade.lean) 的 `columns` 证明复制后的每个新列都高 h，各行都指向上一列。

用 E(h,i) 表示从顶端向下 h 行、第 i 次复制后的值，i = 0 为原列。[CascadeRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CascadeRead.lean) 验证下列递推与 VM 回填相同，[CascadeStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CascadeStep.lean) 给出完整指令：

```text
E(0,i) = 1
E(h,0) = 2^h
E(h+1,i+1) = E(h,i+1) + E(h+1,i)
R(k,n+1)[d] = R(k,n) ++ [E(k+n,1), …, E(k+n,d)]
```

当 k = 2、n = 0 时，E(2,i) = (i+2)(i+3)/2 + 1。因此 [1,3,2,5,4,8] 取指标 0 时得到 [1,3,2,5,4]，其余指标分别追加 7、11、16、22、… 的相应长度前缀。这个等式计算所有分支，尚未证明它们全部可及。

[CascadeLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CascadeLimit.lean) 的 `first_iff` 证明 C(2) 可及当且仅当对所有 n、d，R(2,n+1)[d+1] 可及。对于整个 [1,3,3]，`cofinal` 允许任取函数 f : ℕ → ℕ，每个深度只保留一个分支：

```text
C(k) < R(k+1,0) ≤ R(k+1,f(k)) < C(k+1)
Acc([1,3,3]) ↔ ∀ k, Acc(R(k+1,f(k)))
```

第一个严格不等式来自真前缀关系：R(k+1,0) 恰好是 C(k) 后接 2^(k+1)。因此取 f 恒为 0 也可覆盖每个直接前驱。在 [1,3,3] 可及的前提下，`envelope` 给出所选各项的排名上确界恰为该端点排名。

## 一行生成域与 ε 下标

令 v 是任意一行矩阵的读数词，α 为该矩阵的排名。在第 k 层构造块：

```text
B(k,v) = [k+2,k+5] ++ map (· + (k+3)) v
Acts k B(k,v) ε_(ξ+α)
```

[RibbonRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonRank.lean) 的 `factor` 同时量化全部一行矩阵和自然数 k。空词给出因子 H。若 v 的末项大于 1，[RibbonFlat.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonFlat.lean) 的 `commute` 证明平移后各分支仍然与一行展开对应，因子由 ε 函数的连续性确定。

若 v = u ++ [1]，目标块的末项为 k+4。它跳过块内不小于 k+4 的项，回到首列 k+2。[Ribbon.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Ribbon.lean) 与 [RibbonRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonRead.lean) 证明跨越任意内部父链的复制规律：落在块内的父地址随块平移，落在块前的地址保持不变。第 b 个副本的底行读数增加 b，正行不变。[RibbonStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonStep.lean) 将逐列等式合成为：

```text
(p ++ B(k,u) ++ [k+4])[d] = p ++ B(k,u) ++ B(k+1,u) ++ … ++ B(k+d,u)
```

上式要求合法输入、相应层数的前缀条件和 u 的各项为正。对 d 取上确界，幂塔的极限将 ε 数的下标增加 1。这里得到的是块的作用因子；在第 0 层使用它时仍要验证拼接结果属于标准单块词。

[RibbonStair.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonStair.lean) 从 [1,3,2,5,4,6] 的指标 1 分支截出以 [4,5,8] 结尾的前缀，再降低末项得到 z = [1,3,2,5,4,5,7]。其第 d 个分支是 [1,3] ++ B(0,[1,2,…,d+2])。一行对角阵去掉首项后仍共终于 ε₀；各分支的因子严格大于 H，吸收了前缀排名 H。因此 [RibbonLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonLimit.lean) 给出：

```text
ρ(z) = π(z) = ε_(ξ+ε₀)
```

`Ribbon.through` 无条件证明所有不大于 z 的标准词可及。[1,3,2,5,4,6] 自身更大，生成路径只用于验证 z 的标准性。

## 用整个 0-Y 初段推进 ε 下标

设 H = |0-Y| = ε_ξ。[RibbonAdd.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonAdd.lean) 中，`Carries v α` 要求 v 各项为正，且对每一层 k，B(k,v) 的作用因子都是 ε_(ξ+α)。`Adds w β` 要求对任意满足该条件的前缀 v，都有：

```text
Carries v α  →  Carries (v ++ w) (α + β)
```

[该加法律](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonWord.lean) 的输入 x 是严格小于 [1,3] 的标准单块词。此时 `add_word` 取 w = x、β = ρ(x)。证明按单块 VM 的可及性归纳：

- x = [1] 时，用 `Ribbon.successor` 将下标增加 1。
- x 以 2 结尾时，去末项得 u。平移后的末项让 VM 重复整个平移块，第 d 个分支将下标增加 ρ(u) · (d+1)。对 d 取上确界得到 ρ(u) · ω。
- 末项大于 2 时，`transport` 逐指标交换平移与展开。由 [Tower.protected_expand](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TowerRows.lean)，正行的有效父指针在复制后仍不会指向第 0 列。因此替换根列只需匹配底行读数，无须限制新根列的高度。最后使用 ε 函数和右侧序数加法的连续性。

[Span.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Span.lean) 的 `lift_peak` 另行处理 w = [1,2,5]。平移后的指令把 w 替换为 P(d+1)，其排名为 β(d)。这里对所有有限行取上确界，故 `add_height` 给出 `Adds [1,2,5] H`。再用 `repeat_index` 得 `Adds [1,2,5,2] (H · ω)`。这两个下标增量都从指令推出，不要求把 w 当作源初段的标准词。

| 已验证的标准词 | 完整排名 ρ 与单块排名 π | 可及性范围 |
|---|---|---|
| [1,3,2,5,4,5,8] | ε_(ξ+H) | `Span.through` 覆盖该词及以下的所有标准词 |
| [1,3,2,5,4,5,8,5] | ε_(ξ+H·ω) | `Stride.through` 覆盖该词及以下的所有标准词 |
| [1,3,2,5,4,5,8,6] | ε_(ξ+H^ω) | `StridePower.through` 覆盖该词及以下的所有标准词 |

第三行用到 `Ribbon.mult_word`。若 `Adds w β` 成立，且每一层平移后的 w 都以 k+4 为唯一最小首项，那么把 x 的首项 1 换成 w，得到 `Adds (w ++ x.tail) (β · ρ(x))`。要求 x 是严格小于 [1,3] 的标准单块。取 w = [1]、β = 1 即得前面的 `add_word`。

[RibbonMultiply.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/RibbonMultiply.lean) 的 `mult_height` 对 x = P(d+1) 取上确界：追加 [2,5] 后，增量由 β 变为 β · H。以 [1] 起步，追加 d+1 对 [2,5] 得 H^(d+1)。在 B(k,[1,2,5,3]) 中，末项 k+6 只重复 [k+5,k+8]，保留前面的 k+4。对 d 取上确界得到 H^ω。[StridePower.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/StridePower.lean) 用这一作用计算第三行的排名。

## [1,3,2,5,4,6] 的全部分支

[Stride.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Stride.lean) 的 `instruction_eq` 对任意自然数 d 证明，第 d 个分支从 [1,3] 开始，按 b = 0,…,d 的顺序追加 [2+3b,5+3b,4+3b]。末列的上行指向地址 2，底行指向地址 4。`Ribbon.copied_offset` 分开跟踪这两个地址。新副本的首项是上一副本第三项加 1，后两项相对首项的差依次为 3、2。

指标 0 给出 [1,3,2,5,4]，已可及。指标 1 给出 [1,3,2,5,4,5,8,7]；降低末项一次得到上表第三个标准词，再降低一次得到第二个标准词。可及性只能从较大的词传到较小的词，不能反推这个指标 1 分支可及。

[StrideLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/StrideLimit.lean) 的 `limit` 在起点可及的前提下计算其排名为全部分支排名的上确界。`Stride.criterion` 将起点可及性等价归约为所有正指标分支可及。该条件由下面的嵌套归纳满足。

## 三列分支与 ε 函数的不动点

记 F(α) = ε_(ξ+α)。设 v(0) = [1]，v(d+1) = [1] ++ B(0,v(d))。每次 B 把内部读数加 3，因此 [NestBranch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/NestBranch.lean) 的 `branch` 给出逐项相等的分支表示。设 a(0) = 1，a(d+1) = F(a(d))，则：

```text
Stride.branch d = [1,3] ++ B(0,v(d))
ρ(Stride.child d) = a(d+1)
```

例如 d = 1 时，v(1) = [1,2,5,4]，分支是 [1,3,2,5,4,5,8,7]，排名为 ε_(ξ+ε_(ξ+1))。这里的 d 可以任意大，不能只为每个已知的 d 分别计算一个常数。

[Nest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Nest.lean) 的 `Base` 记录一种块作用和三项性质：在带前缀的平移下逐指标交换展开后可取上确界，有限重复对应有限幂，[2,5] 的作用为 H。`native` 从原生 VM 的 `Factor` 构造第一层。[NestTower.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/NestTower.lean) 在任意这样的基础上证明根块替换和倍增对的幂层公式。

[NestIndex.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/NestIndex.lean) 令 `Holds B v α` 表示每个幂层 k 的 B(k,v) 都作用为 F(α)。`Add` 量化所有前缀并把下标右加一个增量，`Times` 则把已有增量右乘一个因子。[NestDerive.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/NestDerive.lean) 的 `derived` 将这一乘法作用用作下一层的基础。`times_pair` 对全部有限行 β(h) 取上确界，重新证明 [2,5] 的因子为 H。

`realize` 归纳时保留任意基础 B。后继步把归纳假设用在 `derived B`，得到内层块的乘法作用；再让它作用于 [1] 的单位增量，就得到 v(d+1) 在 B 上的下标。最后取 `native`，由 `ranks` 同时得到每个分支的可及性和精确排名，消去 `Stride.limit` 的可及性前提。

[NestLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/NestLimit.lean) 令 C = sup_d a(d+1)。连续性给出 F(C) = C。由 ξ ≤ H < C 和 ω^C = C 可知 ξ + C = C，故 ε_C = C。反过来，对任意满足 H < D 且 ε_D = D 的 D，同样有 F(D) = D，归纳得每一项 a(d) ≤ D。因此：

```text
ρ([1,3,2,5,4,6]) = π([1,3,2,5,4,6]) = C
C = min { D | H < D 且 ε_D = D } = nfp epsilon (H+1)
```

`Nest.through` 无条件覆盖以上端点及以下的全部标准词。这里是 ε 函数本身的不动点，条件强于 ω^C = C。

## 偶数尾词的两次展开

[Even.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Even.lean) 的 `instruction_eq` 证明 [1,3,2,5,4,7] 的第 d 个分支为 [1,3] ++ U(d)，其中 U(d) = [2,5,4,6,…,4+2d]。末列的两个父指针都指向地址 4。复制后的列在底行指向前一列，在高行仍指向地址 2，所以读数每次增加 2。d = 0 和 d = 1 已由前面的可及性定理覆盖。

再对 [1,3] ++ U(n+1) 执行指标 d，得到 [1,3] 后接 d+1 个 U(n) 副本。第 b 个副本的每一项增加 b·(3+2n)，从 b = 0 开始。例如 n = 1、d = 1 时，结果为 [1,3,2,5,4,6,7,10,9,11]。复制宽度是 n+3，读数步长是 3+2n。

[Pitch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Pitch.lean) 与 [PitchStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/PitchStep.lean) 分开处理这两个参数。高行父指针决定复制区间，底行父指针决定下一副本的首项。若底行父地址是根地址加 q，则读数增量等于该位置与根位置的原读数之差再加 1。[EvenShape.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/EvenShape.lean) 对任意 n 验证 q = n+2；[EvenStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/EvenStep.lean) 的 `expanded` 也允许平移及满足根条件的前缀。

对任意函数 f : ℕ → ℕ，`Even.cofinal` 把 [1,3,2,5,4,7] 的可及性等价归约为所有 `piece (n+1) (f n)` 可及。每个选出的词介于相邻的两个直接分支之间。[EvenLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/EvenLimit.lean) 的 `envelope` 在起点可及时计算这些词的排名上确界；下文的 `Scope.accessible` 已消去这一前提。

## 重复 [4,6] 与连续的 ε 函数不动点

`Even.uniform` 先在任意作用基础、任意幂层重建 [2,5,4,6] 平移后的作用 C。设正词 v 在每个作用基础上都满足 `Holds B v α`。[ZetaFrame.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ZetaFrame.lean) 和 [ZetaStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ZetaStep.lean) 证明，追加 [1,3] 后，实际块 B(k,v) 的末尾多出 [k+4,k+6]。其第 d 个分支的作用为 F(t(d))，其中：

```text
t(0) = α + 1
t(d+1) = α + F(t(d))
F(t) = ε_(ξ+t)
```

[ZetaRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ZetaRank.lean) 的 `greater`、`above`、`fixed` 和 `least` 共同证明：这些分支作用的上确界是严格大于 H 和 α 的最小 ε 函数不动点。对 α ≥ H，`calibration` 将它写为 nfp epsilon (α+1)。

[ZetaLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ZetaLimit.lean) 的起点为 [1,3,2,5,4,6,5]。末项 5 使 VM 将 [4,6] 重复 d+1 次。记 C₀ = C，Cₙ₊₁ = min { D | Cₙ < D 且 ε_D = D }，Dω = supₙ Cₙ。由逐次追加的下标公式和 ε 的连续性得到：

```text
ρ([1,3,2,5] ++ (d+1) 份 [4,6]) = C_d
ρ([1,3,2,5,4,6,5]) = π([1,3,2,5,4,6,5]) = Dω
ε_(Dω) = Dω
```

`Zeta.through` 的结论是上面这个端点及以下的所有标准词无条件可及。仅用这一条定理不能覆盖 [1,3,2,5,4,6,8]，需要下面对任意尾长的归纳。

## 任意偶数尾长的统一归纳

[Scope.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Scope.lean) 的 `Ranked v` 表示存在同一个序数 α，使得每个作用基础 B 都满足 `Holds B v α`。这个量词顺序使后面的归纳既能在辅助基础上验证拼接，又能在原生基础上提取排名。

定义 bind(w) = [1] ++ up(2,w)，其中 up(s,w) 将每个读数加 s。深度 0 的 `Valid` 就是 `Ranked`。深度 n+1 要求 w 各项为正，并且对任意深度 n 的合法前缀 p，p ++ bind(w) 在深度 n 仍然合法。这里的合法性只指 `Valid`，词在 VM 生成域中的标准性另行证明。`Stable n w` 要求在深度 n 的任意合法前缀后追加 w 都保留该性质。

[ScopeBase.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ScopeBase.lean) 构造作用基础 `test n`，检验拼接是否保留 `Stable`。该基础的作用只检查性质，不解释数值；数值排名来自 `native`。证明 `test n` 满足基础接口时，仍需证明有限复制、极限展开和 [2,5] 的作用。后者用低于 [1,3] 的单块词做可及性归纳。

[ScopeSpine.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ScopeSpine.lean) 的 `locate` 证明，在 n 次嵌套形成的词里，越过平移后的填充段，底行搜索能找到读数 k+2+2n 的列；上行仍回到根。[ScopeFrame.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ScopeFrame.lean) 将这一结论用于末项 k+4+2n，得到增量 2n+1 的复制公式。[ScopeLevel.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ScopeLevel.lean) 的 `all_parts` 按副本数归纳，再由 `ranked_limit` 对全部分支取上确界，证明任意深度都可以追加 [1]。

令 V(d) = [1,3,…,2d+1]。由 V(d+1) = bind(V(d))，`valid_odds` 对每个深度和 d 都成立。直接分支中的 U(d) 恰为 B(0,V(d))。记 α(d) 为 `row_ranked` 给出的共同下标，F(α) = ε_(ξ+α)。[ScopeLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ScopeLimit.lean) 将见证实例化到原生 VM，先得到每个分支的可及性和原始排名 H · F(α(d))，再由分支严格递增推出下标严格递增。d ≥ 1 时 α(d) > 0，因子吸收 H。以下等式和可及性结论均不要求 1-Y 全域终止：

```text
K = sup_d F(α(d+2))
ρ([1,3,2,5,4,7]) = π([1,3,2,5,4,7]) = K
Dω < K，ε_K = K
```

[ScopeBetween.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ScopeBetween.lean) 从第 d+2 个分支降低末项到 5，再复制并截取前缀，生成第 d+1 个分支后接 [4,6] 的标准词。其排名是严格大于 H 和 α(d+1) 的最小 ε 函数不动点，位于相邻分支的排名之间。因此这些不动点共终于 K，[ScopeFixed.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ScopeFixed.lean) 用连续性得到 ε_K = K。该性质不能唯一确定 K，当前的精确表示仍使用分支下标的上确界。

`Scope.through` 已覆盖 [1,3,2,5,4,7] 及以下全部标准词。更大的 [1,3,2,5,4,8] 的二次增长分支尚未由该归纳覆盖。

## 差值增加一与重复的 7

[Pitch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Pitch.lean) 允许根列 j 为任意正高度。拼接只替换底行父地址，根列在正行保留原来的父地址。这些地址都小于 j，所以重新积分时正行仍读到原值。若末列的底行父地址为 j+q、高行父地址为 j，则相邻副本底行的增量为

```text
δ = m.value(j+q) + m.next.value(j) − m.value(j)。
```

[Slope.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Slope.lean) 的 `step` 取 z ≥ 2、a > 0 和正词 w。记 U = [z] ++ up(z+a,w)。若 p ++ U ++ [z+a+1] 合法，且 z 所在列的第一阶差为 a，则末列的底行搜索会越过全部填充项回到 z。末列第一阶差为 a+1，高行也直接回到 z。因此 q = 0，δ = a，第 d 个展开为 p 后接 U 的 d+1 份副本，第 i 份从 0 起平移 i·a。

[SlopeStable.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SlopeStable.lean) 定义 P(w) = [1] ++ up(3,w)。`Ready w` 要求 w 各项为正，且任意深度的合法前缀都可以追加 P(w)。在深度 n 的实际输入中，分隔列读数为 k+4+2n，由 `Scope.locate` 得到其第一阶差为 2。于是 P(w ++ [1]) 的各分支对应 P(w) 以 2 为步长的复制。由 P(w) = bind(up(1,w))，去掉第一份副本后可以把剩余副本放进更深一层的前缀。`all_copies` 对副本数归纳，同时保留任意深度，`extend` 因此可以反复追加 [1]。

[SlopeLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SlopeLimit.lean) 证明 [1,3,2,5,4,7,8] 的第 d 个分支为 [1,3,2,5,4] 后接 d+1 个 7。令 γ(d) 为 P(含 d+1 个 1 的词) 的共同下标。原生分支排名为 H · F(γ(d))；d ≥ 1 时可消去左因子 H。[SlopeFixed.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SlopeFixed.lean) 在该分支后追加 [4,6]，证明所得标准词的排名为严格大于 H 和 γ(d) 的最小 ε 函数不动点，且小于下一分支的排名。取上确界得到：

```text
J = sup_d F(γ(d+1))
ρ([1,3,2,5,4,7,8]) = π([1,3,2,5,4,7,8]) = J
K < J，ε_J = J
```

`Slope.through` 无条件覆盖该端点及以下的所有标准词。上确界给出了 J 的精确表示；不动点等式本身不唯一确定 J。

## 二次尾词的再展开

[SlopeQuadratic.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SlopeQuadratic.lean) 记 Q(d) 为 [1,3,2,5,4,8] 的第 d 个分支，u(d) 为 Q(d) 的末项。由逐次求和的递推式，u(0) = 4，u(d+1) = u(d)+d+3。应用上面的差值定理得到：

```text
Q(d+2)[r] = Q(d) ++ [u(d+1) + i·(d+3) | 0 ≤ i ≤ r]
Q(2)[3]   = [1,3,2,5,4,7,10,13,16]
```

右侧以 Q(d+1) 为前缀，又是 Q(d+2) 的直接展开。因此对任意函数 f : ℕ → ℕ，`cofinal_lines` 证明 [1,3,2,5,4,8] 可及当且仅当全部 Q(d+2)[f(d)] 可及。`envelope` 在此前提下给出相应的排名上确界。下面的混合差值归纳消去这一前提。

## 混合差值与全部二次尾词

[Track.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Track.lean) 将根列读数 z、从根到下一分隔列的累计增量 r、最后一步的差值 b 分开记录。设根列第一阶差为 t−1，t ≥ 2。每段内的填充项都至少等于下一分隔列，分隔列之间的差值都至少为 t。底行搜索会越过填充项，命中读数 z+r−b 的前一分隔列。若 b = t，第二行搜索会跳过第一阶差不小于 t 的所有中间列，回到根列。代入复制公式得到

```text
δ = (z+r−t) + (t−1) − z = r−1。
```

[TrackContext.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackContext.lean) 令 W(t,w) = [1] ++ up(t,w)。从恒等函数开始，允许将 f 换成 w ↦ f(p ++ W(c,w))，其中 p 是任意正词，c ≥ t。`Ctx t r b f` 记录所有 c 的和 r 与最后一个 c 的值 b，空上下文约定 b = t。在这样的 f 中追加后缀，该后缀会被平移 r。放入以 z 开头的外层块时，还要加上外层的首步 t，故实际路径的累计增量是 t+r。

[TrackTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackTest.lean) 使用下面三种谓词。它们只检查拼接与排名，标准词的生成另由 VM 检查。

- `Stable P v` 表示任意满足 P 的前缀都可以追加 v。`lift t P w` 表示 w 为正词且 W(t,w) 满足这一保持律。
- `Tests t R P last` 要求 P 的词为正，并允许用满足 last 的所有上下文检查 P：若正词 w 通过每个把 P 送入 R 的上下文测试，即可推出 P(w)。`Model i` 使用 t = i+2，不限制最后一步；`Good i` 要求最后一步为 t，且允许追加 [1]。
- `Core 0` 是 `Scope.Ranked`。`Core (i+1) w` 要求 w 为正，且对每个满足 `Good i` 的谓词 P，都有 `Stable P (W(i+3,w))`。层数递归只引用前一层。`lower` 和 `flatten` 将测试还原到原生排名，保留对最后一步的限制。

[TrackLocal.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackLocal.lean) 用最后一步的差值确定局部展开的入口条件。[TrackGround.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackGround.lean) 处理步长 2，整块复制后用 `Scope.generalTest` 证明剩余副本仍能拼接。[TrackLevel.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackLevel.lean) 对层数和副本数归纳。关键等式是 W(t+1,w) = W(t,up(1,w))：去掉第一份副本后，可以将剩余副本放到步长少一的测试中。`all_steps` 证明任意 i 和任意满足 `Model i` 的 P 都可以在 `lift (i+2) P` 中追加 [1]。

[TrackRow.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackRow.lean) 定义 R(i,0) = [1]，R(i,d+1) = W(i+3,R(i+1,d))。`rows` 证明全部 R(i,d) 都满足对应的 `Core i`。由于 Q(d) = [1,3] ++ B(0,R(0,d))，每个二次尾词现在都有统一的排名见证。记下标为 μ(d)。[TrackLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackLimit.lean) 将其代入原生 VM，得到以下无条件结论：

```text
M = sup_d F(μ(d+1))
ρ([1,3,2,5,4,8]) = π([1,3,2,5,4,8]) = M
M = sup_d ρ(Q(d+2)[f(d)])                    对任意 f : ℕ → ℕ
```

`Track.through` 覆盖该端点及以下全部标准词。`Track.lines` 覆盖所有 d、r 对应的 Q(d+2)[r]。[TrackFixed.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TrackFixed.lean) 在 Q(d+1) 后追加 [4,6]，构造与分支排名共终的 ε 函数不动点，证明 **J < M，ε_M = M**。当前 M 由分支上确界确定，不动点等式未给出独立的唯一刻画。`Track.remaining` 将 C(2) 的可及性归约到所有 `Ray.node 2 (d+2)`，其中第一个是 [1,3,2,5,4,8,16]。

## 逐行累加与重复的 8

[Fan.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Fan.lean) 处理根列 j 之后有 n+1 个等值列的情况。令拼接高度为 h，根列高至少为 h，后续各列高为 h+1，顶值为 1，所有有效父地址均为 j。每份副本由一个根和 n 个内部列组成。新根在低于 h 的行指向上一根，行号不小于 h 的父地址保持不变；内部列在每一行都指回本份的根。

[FanRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanRead.lean) 从拼接点向下编号。把初始根列在第 h−k 行的读数记为 v(k)，第 b 份的对应读数记为 A(k,b)。`upper` 证明拼接点的读数不随副本改变，`read` 和 `filled` 给出

```text
A(0,b)     = v(0)
A(k+1,0)   = v(k+1)
A(k+1,b+1) = A(k,b+1) + A(k+1,b)
第 b 份    = [A(h,b)] ++ 重复 n 次的 A(h,b+1)+1
```

[FanStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanStep.lean) 的 `instruction_eq` 证明指标 d 恰好输出原前缀及第 0 到第 d 份。即使根列高于 h，递推也从 v(0) 开始，不强制把它当作 1。

[FanEntry.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanEntry.lean) 的 `limit` 把 `Good i` 对局部展开的入口条件加强为列高 2、顶值 1、第一阶差 i+2。[FanShape.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanShape.lean) 证明在读数 z 的入口后连续追加 n+1 个 z+i+4 时，三行父地址都指回入口。此时 h = 2，v(0) = 1、v(1) = i+2、v(2) = z。第一份保留 z 和 n 个 z+i+4；下一份的根变为 z+i+3，第一阶差增加 1。例如：

```text
[1,3,2,5,4,8,8][2] = [1,3,2,5,4,8,7,12,11,17]
```

[FanBand.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanBand.lean) 的 `flat` 对等值列数和副本数归纳。去掉第一份以后，较短的输出可在第 i+1 层追加；用 W(i+3,w) 把它带回第 i 层。这给出任意 n、i 下由 n 个 2 组成的词满足 `Core (i+1)`。

[FanLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanLimit.lean) 的端点是 [1,3,2,5,4,8,9]。第 d 个分支为 [1,3,2,5,4] 后接 d+1 个 8。记 ν(d) 为 [1] 后接 d+1 个 5 的共同下标。[FanFixed.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanFixed.lean) 在相邻分支之间插入以 [4,6] 结尾的标准词，证明以下等式，无需全域终止：

```text
N = sup_d F(ν(d+1))
ρ([1,3,2,5,4,8,9]) = π([1,3,2,5,4,8,9]) = N
M < N，ε_N = N
```

## 任意正高度的再展开

[FanClimb.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanClimb.lean) 的 `prefix_row` 证明追加后缀不影响旧列在任何一行的读数。`climb` 证明逐次求和尾词中相邻列的每个有效父地址都指向前一列。

记 h = k+n > 0、Q(d) = R(k,n+1)[d]，以 E(h,d) 表示 `Cascade.entry h d`。[FanCascade.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanCascade.lean) 的 `expand` 把 Q(d+2) 的再展开化为拼接高度 h−1、内部列数为零的逐行累加。此时取 v(j) = E(j+1,d+1)，沿用上面的 A：

```text
Q(d+2)[r] = Q(d) ++ [A(h−1,b) | 0 ≤ b ≤ r]
```

例如 k = 2、n = 1 时，起点为 [1,3,2,5,4,8,16]。Q(2) 的尾部为 [8,15,26]，Q(2)[3] 的尾部为 [8,15,25,38,54]。二阶差是 3，不能用步长 1 的情形代替。

[FanReduction.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FanReduction.lean) 利用 Q(d+1) 是 Q(d+2)[r] 的前缀，证明每个 d 任选一个 r 即可：`sampled` 给出可及性等价式，`envelope` 在起点可及的前提下给出排名上确界。`remaining` 把这个归约用于 C(2) 的全部剩余高度。归约尚未给出所有这些起点的可及性。

## 从栈指令看 1-Y

[Stack.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Stack.lean) 把一个标准词看成栈。执行时弹出末项，保留旧前缀 p，再压入有限串。末项为 1 时只弹栈。每个新单元连同它左边的全部历史构成一个子调用。例如：

```text
[1,4][3] = [1,3,9,27]
旧前缀       [1]
新单元的调用 [1,3]    [1,3,9]    [1,3,9,27]
```

调用 VM 只选新单元的位置。任意足够长的展开在该位置之前完全一致。选到 9 之后，反复取首个新单元就能走到 8、7 等较小值，无需额外猜一个末值。每个调用都能由原生展开和有限次删尾实现。反过来，只要旧前缀终止且每个新调用都能返回，就能依次证明压入任意有限项后的栈终止（`split`）。因此 `four` 把 [1,4] 的终止性精确归约为所有 [1,3,…,3ʲ]（j ≥ 1）的调用可及性。

对已知终止的 w，记 ρ(w) 为原生严格前段序型，h(w) 为调用树的最小序数排名。由 `height_le`、`native_le` 得

```text
h(w) ≤ ρ(w) ≤ ρ(p) + ω^h(w)。
```

右界来自有限次压栈：子调用的高度 β 严格小于 h(w)，故有限个 ω^β 按原顺序相加仍小于 ω^h(w)。若 ρ(w) = ω^α 且 w 非空，则 α ≤ h(w)。

对单块词 w（只有开头一项为 1），还能反向证明 h(w) ≤ π(w)。`read_append` 证明左侧等待返回的完整块不改变当前块的读数。`current` 把每个调用投影到最后一个单块：若末项大于 2，新读出的前缀仍为单块；若末项等于 2，调用落在某个副本里，取该副本截至所选位置的非空前缀即可。两者都严格小于原块。结合 ρ(w) = ω^π(w)，`single_height` 给出精确公式：

```text
h(w) = π(w)，    ρ(w) = ω^h(w)。
```

因此 h([1,3]) = H = |0-Y|。末项从 2 变成 3 时，指令发生变化：[1,3,2] 只重复 [1,3]，而 [1,3,3] 的第 2 个展开是 [1,3,2,5,4,9]。令 N = ρ([1,3,2,5,4,8,9])，此前已证 H < N 和 ω^N = N。`jump` 证明 h([1,3,2]) = H+1，而对任意标准的 [1,3,k]（k ≥ 3），若其调用可及，则 h([1,3,k]) > N。理由是上述单块端点严格小于 [1,3,k]，且它的单块指数恰为 N。`nine_certificate` 因而要求 [1,4] 的第二个子调用 [1,3,9] 的每份可及见证都有高度 > N，即使 `VM.Descent` 允许多种表示。

若全域终止，记 L = |1-Y|。种子共终和单块公式给出 L = supₙ ω^h([1,n+2])。由 ω^L = L 和指数函数的连续性、严格单调性，`Stack.limit` 得到 **L = supₙ h([1,n+2])**。此式没有预先给出下降见证或独立的序数标定。

### 一轮只选一次指标

[Countdown.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Countdown.lean) 使用同一批标准单块词。记 E(w,d) 为官方展开。栈顶 a ≥ 3 时转到 E(w,d) ++ [a−1]；栈顶 2 时删去它并结束本轮；[1] 停机。新压入的 a−1 合法，因为官方展开再多写一格时，该格至少为 a−1（`Node.digit_floor`）。例如：

```text
[1,4]  →  [1,3,3]  →  [1,3,2,5,4,9,2]  →  [1,3,2,5,4,9]
       1            2                    返回
```

从栈顶 a ≥ 2 出发，任意 a−2 个指标后再返回，恰走 a−1 步（`run`、`Round.length`）。第一步选 d 后，后面全选 0 就回到 E(w,d)。任意其他选法的返回词 v 都满足 E(w,d) 是 v 的前缀，且 v < E(w,d+1)（`between`，a ≥ 3）。因此在每个状态只要保留首指标无上界的一批完整轮次，并保留 2 的返回，就能用某个保留的返回词覆盖每个较小目标。由双向 VM 下降模拟，终止性和可及时的整轮排名都保持（`Policy.exact`、`Policy.rank`）。

特别地，`uniform` 每轮任选一个正整数，直到返回前始终用它，下一轮重新选。整轮排名等于单块指数 π；上例展示的是允许中途换指标的机器。返回后可露出任意大的栈顶，所以固定轮长不能推出轮与轮之间良基。

### 从 [1,4] 返回的矩形

[Grid.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Grid.lean) 证明，若首项为 1、末项为 3、中间各项都大于 2，则官方展开的每一份副本都能从上一份算出。首列依次为 1、2、4、8、……。其余每格等于上一份的同列值，加上本份在**原底行父列**的值。原因是提取层周期复制顶值，回填到新增行的上边界时恢复原值，每多一行就多一次沿底行父链接的求和。

从 [1,4] 依次选择 k、d 后返回，首行 G(k) = [1,3,…,3^k] 严格递增，故父列就是左邻。[GridReturn.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/GridReturn.lean) 的 `route` 给出精确的返回栈：把下表的第 0 至 d 行、第 0 至 k 列逐行拼接。

```text
1    3    9    27
2    5   14    41
4    9   23    64
8   17   40   104
```

`square_iff` 证明每轮复用同一个正指标时，全部返回恰好是边长至少为 2 的正方形。任意矩形 R(k,d) 都以 G(k) 开头并严格小于 G(k+1)。因此每个 k ≥ 1 任选一种高度便足以判定 [1,4] 的可及性，若可及则这些返回栈的原生排名上确界恰好等于 [1,4] 的排名（`criterion`、`envelope`）。

### 最后一个 2 之后的独立调用

[Suffix.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Suffix.lean) 的输入是 s，其中每项大于 2。空串停机；末项为 3 时删去它；末项大于 3 时对 [1,2] ++ s 运行官方指令，去掉输出开头的 [1,2]。辅助输入只需合法。对于标准单块 p 和同样为标准单块的 z = p ++ [2] ++ s，`split`、`factor` 和 `index` 证明：

```text
z 可及  ↔  p 可及且后缀 VM 从 s 可及
ρ(z) = ρ(p) · ω^(ω^h(s))       π(z) = π(p) + ω^h(s)
```

这里 h 是后缀 VM 的最小调用高度，等式只在可及时使用。末项 3 在原机中重复从最后一个 2 开始的整块，任意有限次重复给出因子取 ω 次幂，恰好对应 h 加一。末项更高时，所有分支都保留边界，严格递增的分支排名允许取上确界。

[GridSuffix.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/GridSuffix.lean) 把矩形在第二行开头的 2 处拆开。对 [1,3,3]，前缀恒为已知可及的 [1,3]，剩余任务恰为后缀 [5]、[5,4,9]、[5,4,9,8,17]、…… 全部可及。`five_height` 给出 h([5]) = |0-Y|。`marker_height` 给出 h([5,4,8,9,7]) = ρ([1,3,2,5,4,8,9,7])，且 `second_bound` 证明 [5,4,9] 若可及则高度严格更大。这里尚未证明 [5,4,9] 可及。

### 用单格入口度量整个 1-Y

记 A(n) = [1,n+2]，C(n) = [n+5]，n 从 0 起。ρ 是官方 VM 的高度，h 是后缀 VM 的高度。[SumRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SumRank.lean) 的 `iff_seed` 和 `exact_rank` 把相邻种子的夹逼加强为逐层等式：

```text
C(n) 可及  ↔  A(n+1) 可及
可及时：h(C(n)) = ρ(A(n+1)) = π(A(n+1)) = ω^ρ(A(n+1))
1-Y 全域终止  ↔  所有 C(n) 可及
全域终止时：|1-Y| = sup_n h(C(n))
```

**正向模拟。** 去掉原词的首个 1，从 2 开始逐项累加。例如 [1,4] 对应 [6]；选择指标 3 后，[1,3,9,27] 对应 [5,14,41]。补回隐含的 [1,2] 后，差分第一行正是原词。原末项大于 1 时，[SumStep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SumStep.lean) 的 `Tracks.active` 证明任意指标下输出仍满足同一累加关系。原末项为 1 时改用指标 0 弹栈。最后一步 [1] 到空词消失，故先得到 ρ ≤ 1 + h；种子高度至少为 ω，吸收左加的 1。

这条模拟覆盖任意合法原词。[SumCopy.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SumCopy.lean) 证明复制时新增底行总指向左邻，旧行上移一行、父地址右移一列。[SumLayer.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SumLayer.lean) 证明顶值和有效搜索地址对齐，顶值为 1 的列不再寻父。[SumResolve.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SumResolve.lean) 同步递归提取与回填。两个编码共用 [Cell.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Cell.lean) 的 `simulated`，只要求目标非空时原机的每一步有后缀机的一步与之对应。

**反向界。** C(n) 选 d 输出 B = [b₁,…,b_d]，其中 b₀ = 2，bⱼ = bⱼ₋₁ + (n+2)^j。令 G(d) = [1,n+2,…,(n+2)^d]。当 n ≥ 1 时，[CellRow.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CellRow.lean) 的 `rectangle` 证明 G(d) ++ [3] 选 1 得 G(d) ++ [2] ++ B。这个标准单块严格低于 G(d+1)。由最后一个 2 的分解，只要 G(d+1) 可及，就有

```text
ρ(G(d)) ≤ 1 + h(B)，    ω^h(B) < π(G(d+1))。
```

因此所有分支都在同一种子的单块排名之下，得到 h(C(n)) ≤ π(A(n+1)) ≤ ρ(A(n+1))。与正向界合并即得等式和指数不动点。n = 0 使用已证的 h([5]) = ρ([1,3])。以上等式只要求对应种子可及；没有据此推断 [1,4] 可及。

### 哪条指令还需要证明

[CellReturn.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/CellReturn.lean) 的 `Returns w` 表示：若 T(w) 可及，则 T(w ++ [1]) 也可及，T 是三角编码。`lift` 用源词的可及性归纳：T(x) 的每个后继落入某个 B(z)，其中 z 是 x 的实际一步后继。归纳给出 T(z) 可及；只需在这个已可及的起点上应用返回性质，就能控制整个 B(z)。

`global` 证明全域终止等价于所有标准词满足返回性质。`four` 把 [1,4] 限定到 w < [1,3]。若 [1,4] 不可及，恰有一个这样的 w 违反返回性质：两个不同区间不可能同时跨过可及初段的终点。对该 w，存在正整数 k，使 T(w ++ [1]) 在指标 d 下的后继可及当且仅当 d < k（`first_failure`、`cutoff`）。这个条件尚未被排除。

首步的累加公式不能直接当作所有步骤的同指标模拟。把 [1,3,1] 去首项后从 2 开始累加得 [5,6]。原词总是弹出末尾 1，后缀机却产生 d+1 个 5（`copy`）。这也解释了为什么只检验指标 0 无法证明返回。

### 同一个父列上的返回

[SumCode.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SumCode.lean) 把上面的差别定位到一条指令。设 Σ 为累加编码。原词末项大于 1 时，Σ(x) 可及当且仅当原机每个直接后继的编码都可及。若 Σ(x) = p ++ [a]，则 Σ(x ++ [1]) = p ++ [a,a+1]；这时后缀机选 d 得 p 后接 d+1 个 a（`active_iff`、`unit_copies`）。空编码由 `unit_empty` 处理。

以 Σ([1,3,1]) = [5,6] 为例。记 U(m) 为 1 后接 m 个 3，V(m) 为 m 个 5。原机 [1,3,4] 和后缀机 [5,6] 选 d 分别得到 U(d+1) 和 V(d+1)。对 m ≥ 1，同一行有 m 列，行号 i 从 0 开始：

```text
第 i 行 = [2^i] ++ (m−1 个 2^(i+1)+1)
原机 U(m) 选 d+1：依次输出第 0 至 d+1 行
后缀 V(m) 选 d：依次输出第 1 至 d+1 行，去掉开头的 2
```

例如 V(2) 选 1 得 [5,4,9]，V(3) 选 1 得 [5,5,4,9,9]。[SharedRoot.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SharedRoot.lean) 与 [SharedRows.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SharedRows.lean) 从父地址证明这个公式：寻父要求严格更小，因而相等的列会越过彼此；复制后每行首列引用上一行首列，其余列都引用本行首列。

第 0 行正是 U(m−1)。对正指标按最后一个 2 分解，原机只多出这个等待返回的前缀。原机选 0 则直接返回 U(m−1)，后缀机从 V(m) 选 0 也能返回 V(m−1)。因此可按 m 归纳。[SharedReturn.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SharedReturn.lean) 与 [SharedRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SharedRank.lean) 给出：

```text
U(m) 可及 ↔ V(m) 可及                  ρ(U(m)) = W(h(V(m)))   (m ≥ 1)
[1,3,4] 可及 ↔ [5,6] 可及              ρ([1,3,4]) = W(h([5,6]))
W(α) = ω^(ω^α)
```

高度等式以相应状态可及为前提。先对全部正指标取上确界，得到 ρ(U(m−1)) · W(h(V(m)))。由于删尾是严格一步，前一个后缀高度更小，故 W(α) · W(β) = W(β)（α < β）消去旧因子。

**不能把两个 5 计为两次独立调用。** V(2) 的指标 1 已经到达 [5,4,9]。`certificate` 证明任何覆盖 V(2) 的 VM 下降证书，其起始高度都大于 H · n（每个有限 n），这里 H = h([5]) = |0-Y|。这是对证书的必要条件；V(2) 与 [1,3,3] 的可及性仍是同一个未决问题。

### 末项 3 的通用返回规则

一个栈以 1 开头，后面每项都大于 2。去掉待处理的末项 3，余下的栈记为 P。令第 0 列的编码值为 2；其余每列的编码值为原值加父列的编码值，父列取左侧最近的严格更小项。去掉开头的 2，记结果为 B(P)。例如：

```text
P = [1,3,9]        B(P) = [5,14]
P = [1,4,3,8,4]    B(P) = [6,5,13,9]
```

[TreeSum.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreeSum.lean) 证明，重新寻父时，原先跳过的列仍然不小于当前列，所以父地址只随开头补入的 1 右移一列。第一行差分还原原词。[TreeLayer.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreeLayer.lean) 再证明上方各行的父地址与顶值对应。

原机在 P ++ [3] 选择 0 返回 P。对任意 d ≥ 0，[TreeRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreeRead.lean) 和 [TreeReturn.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreeReturn.lean) 给出同一条返回栈 t：

```text
原机      P ++ [3]     选 d+1  →  P ++ [2] ++ t
后缀机    B(P) ++ [5]  选 d    →  t
```

例如 P = [1,3,9] 时，d = 1 得 t = [5,14,4,9,23]。对标准的 P ++ [3]，可及性等价于 P 和 B(P) ++ [5] 都可及；可及时，ρ(P ++ [3]) = ρ(P) · W(h(B(P) ++ [5]))。证明对任意内部父树成立，不要求 P 严格递增。

**所有种子共用的返回栈。** 取 b ≥ 3，G(k) = [1,b,…,b^k]，S(k) = B(G(k)) ++ [5]。此时 B 是从 2 开始对 b,…,b^k 累加。后缀机选 0 能从 S(k) 返回 B(G(k))，由累加模拟恢复 G(k) 的可及性。[TreeSeed.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreeSeed.lean) 和 [TreeHeight.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreeHeight.lean) 证明：

```text
[1,b+1] 可及  ↔  每个 S(k) 都可及
G(k) ++ [3] 可及  ↔  S(k) 可及
ρ(G(k) ++ [3]) = W(h(S(k)))
W(h(S(k))) < h(S(k+1))
ρ([1,b+1]) = sup_k h(S(k))
```

高度公式只要求涉及的较大状态可及。首个比较允许 G(0) ++ [3] = G(1)，严格性来自后缀机删尾。若全域终止，|1-Y| 就是这些高度对 b、k 的上确界。b = 3 时得到 [5]、[5,5]、[5,14,5]、[5,14,41,5]、……。第一项高度已知为 |0-Y|，第二项的可及性仍未证明。

**逐步模拟的限制。** [TreeGap.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreeGap.lean) 比较同一正指标下“先编码再展开”和“先展开再编码”的首个新值。这里编码指补回 [1,2] 的完整词。对以 1 开头、其余项大于 1、末值 x > 2 的词，设末列父值为 a。当 x > a+1 时两个首值相等；当 x = a+1 时，新值降为 a，重新寻父就跳过旧父列，前者比后者恰好多 a。例如 [1,3,9,4] 在每个正指标下分别写 8 和 5。首值相同也不保证余下各列相同。

### 同一组参数能返回多少次

对后缀 s 补回 [1,2]，每列用自身的值减去最近严格更小的父值，去掉首列，所得参数表记作 D(s)。例如 D([5,4,5]) 和 D([5,4,3]) 都是 [1,3,2,1]，但最后的 1 分别来自 5−4 和 3−2。两者出现在同一条后缀 VM 路径上：

```text
[5,5] → [5,4,9] →* [5,4,5] → [5,4,4] → [5,4,3,6,5] → [5,4,3,6] → [5,4,3]
```

[ReturnAddress.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnAddress.lean) 的 `decrement` 说明中间怎样降到 5：选 1 把原末位减一，再选若干次 0 弹掉多写的列。把第一步的指标换成 d，输出末值为 2^(d+2)+1。去掉该末值得 P，补上隐含的 [1,2] 后，P 中依次出现父值 2、4、8、……、2^(d+1)。把末值依次降到这些父值加一（从大到小），就得到 d+1 个严格有先后次序的状态，参数表全是 D(P) ++ [1]。

[ReturnTags.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnTags.lean) 的 `collision` 因此排除了只用参数表和固定有限个标签决定严格排名的方案。即使允许多份见证，[ReturnView.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnView.lean) 的 `distinguish` 也证明：任何覆盖 [5,5] 的下降证书都必须区分某对参数和标签相同的状态，否则可以反复沿同一路径降低见证。

**固定参数表的回访次数有界。** 给出每列的父地址后，从左向右执行“参数加父值”就能唯一还原原栈（`reconstruct`）。长度 m 的参数表至多有 (m+1)^m 种地址表，实际路径严格按字典序下降，故不可能重复同一张表。[ReturnVisits.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/ReturnVisits.lean) 的 `visits` 允许两次回访之间有任意非空路径。这个上界随 m 增长，尚不能排除不断出现新参数表。

**什么时候只用参数就够。** [TreePitch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreePitch.lean) 和 [TreeDecode.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreeDecode.lean) 证明，两行平移返回时，整块各列按实际父地址做差就还原出相同的参数，块首允许引用上一块内部。若块首参数严格小于块内其余参数，读回后恰好执行同指标的普通复制。[TreeUnit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreeUnit.lean) 证明原末值比父值大一时，树编码自动满足条件。例如 [1,3,9,4] 编码后选 2，得到 [1,2,5,14,8,17,11,20]。三个块分别读回 [3,9]，其中 8−5 = 11−8 = 3。

[TreeVM.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/TreeVM.lean) 对弹栈和上述可见平移返回的任意交替给出统一下降证书。初始时固定参数上界，每次复制都严格降低参数表的分块排名。这个子机不含 [5,5] 的全部分支，不能据此推出 [5,5] 可及。

### 1-Y 的分层调用与返回

看上面的同一条后缀路径。记 H = |0-Y| = ε_ξ，A = ε_(ξ+1)，B = ε_(ξ+ω)。[FrameExample.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameExample.lean) 无条件算出：

| 状态 | 后缀 VM 的高度 | 余下工作 |
|---|---|---|
| [5,4,5] | B | 可以要求任意正数份 4 |
| [5,4,3,6,5] | A + A | 在 [5,4] 上等待高一层的 [6,5] 返回 |
| [5,4,3] | A + 1 | 弹掉 3 就回到 [5,4] |
| [5,4] | A | 等待中的调用 |

前后两个末项差分为 1 的状态，参数表都是 [1,3,2,1]。返回到 4 和返回到 2 有不同的开销。这里的序数是各状态在全部分支下的最小排名，不是这条有限路径的长度。

**一层调用。** 记 Mₙ 为 [FrameCall.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameCall.lean) 中的 `vm (n+1)`，Hₙ 为其可及时的高度。隐含前缀是 [1,2,…,n+2]，显式栈的每一项都大于 n+2。M₀ 就是后缀 VM。末项为 n+3 时弹栈；更大时补回隐含前缀执行官方指令，再去掉该前缀。设 P 为本层的栈，S 的各项都大于 n+3。用最后一个 n+3 分开两者：

```text
Mₙ(P ++ [n+3] ++ S) 可及  ↔  Mₙ(P) 和 Mₙ₊₁(S) 都可及
Hₙ(P ++ [n+3] ++ S) = Hₙ(P) + ω ^ Hₙ₊₁(S)
```

[FrameSplit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameSplit.lean) 的反向模拟允许子调用在等待中的 P 上运行。子调用弹栈时外层取指标 0。正向计算必须覆盖所有指标：外层可把前一块重复任意正数次。因此空子调用增加 1，重复返回对有限份数取上确界使增量右乘 ω，其他指令对各分支取上确界，得到 [FrameCost.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameCost.lean) 的幂公式。

**消去末项 n+4。** 若 S 每项都大于 n+3，记 S+i 为各项加 i。对 S ++ [n+4] 选 d，实际输出是 S，随后依次拼接 [n+2+i] ++ (S+i)，i 从 1 到 d。每一份开头恰好是下一层的分隔值。[FrameTower.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameTower.lean) 因而给出：

```text
Mₙ(S ++ [n+4]) 可及  ↔  对每个 i ≥ 0，Mₙ₊ᵢ(S+i) 可及
Hₙ₊ᵢ(S+i) < Hₙ(S ++ [n+4])
```

**层号可以消去。** 固定一条合法后缀 S，把隐含前缀加长一位，同时把所有显式项加一。对每个指标 d，两个方向的输出逐项对应：

```text
Mₙ(S) ──d──▶ T    ↔    Mₙ₊₁(S+1) ──d──▶ T+1
Hₙ₊ᵢ(S+i) = Hₙ(S)    （S 可及时，i ≥ 0）
```

底层向左找较小数时，旧首列的父地址是唯一的例外。第二列的值为 2，与父列的差是 1。高行搜索遇到这个单位就会停下，因而看不到左边新插入的列。复制或递归返回后，回填底行只沿一条父链读到原点，高行不再读原点，故每项恰好多 1。对应证明见 [FrameRebase.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameRebase.lean)、[FrameRestore.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameRestore.lean) 和 [FrameNative.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameNative.lean)。[FrameBisim.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameBisim.lean) 单独处理弹栈，证明可及性双向传递与排名相等。于是上面看似无穷多个提层任务只剩一个，连末项一起平移的高度也从起点就相等。

**只用一台后缀机。** 省略下标 0。以下两条规则同时给出终止条件和原调用的高度；E(α) 是严格大于 α 的最小 ε 数。

| 栈 | 终止所需且充分的子调用 | 原高度 |
|---|---|---|
| P ++ [3] ++ (T+1)，按最后一个 3 拆开 | P 和 T | H(P) + ω ^ H(T) |
| S ++ [4]，其中 S 每项至少是 4 | S | E(H(S)) |

第二行的每条有限分支从 α = H(S) 开始迭代 x ↦ α + ω^x，取上确界得到 E(α)，见 [FrameEpsilon.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameEpsilon.lean)。例如 [5,4,3,6,5] 拆成两次 [5,4]，故高度为 A + ω^A = A + A。两份相同的调用可以共用终止证明，但计算高度要保留两份。

[FrameCore.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/FrameCore.lean) 的 `Core.machine` 递归应用这两条规则，选择一个还要执行原生指令的子栈，再以指标 d 执行一次。每次选择都缩短栈；只有各项至少为 4 且末项至少为 5 的子栈能执行指令。原机 [1,3,3] 可及等价于这台机器的 [5,5] 可及。取 d = 1 得 [5,4,9]，其中的 4 既不在末尾，也不是 3，故下一步仍需原生展开。这里没有得到所有原生跳转的统一下降量。

原机全域终止等价于每个 [k+5] 在这台机器上可及。成立时 |1-Y| = supₖ H([k+5])，其中 H 是恢复后的后缀机排名。简化机器的步数不保留这个排名。

### 两种平移和新的不动点下界

[StackFrame.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/StackFrame.lean) 直接计算两条指令。记 shift(v,t,d) 为依次拼接 v、v 各项加 t、……、v 各项加 d·t。

```text
T = [1,3,2,5,4,8,10]      T[d] = [1,3]     ++ shift([2,5,4,8],7,d)
S = [1,3,2,5,4,8,9,7]     S[d] = [1,3,2,5] ++ shift([4,8,9],2,d)
```

T[1] = [1,3,2,5,4,8,9,12,11,15]，截到 12 并逐次降到 7，得到 S。对 S 的每一个分支，`repeat_run` 先把末项为 9 的指令归回重复的 8，`frame_family` 再处理末项 7 引入的平移。由此 S 及其以下的所有标准词都可及。这里仅使用 T 的一次展开来证明 S 属于标准域。

设 M = ρ(S)，N = ρ([1,3,2,5,4,8,9])。相邻分支间有一个显式的标准单块词：

```text
S[d] < S[d] ++ [4,6] < S[d+1]。
```

将下一份副本的首项降到 5，复制从 4 开始的整段，截断后把新副本的 8 降到 6，即得中间词。由 `Zeta.advance`，每个中间词的排名都是 ε 函数的不动点。它们共终于 S，故由连续性得到 ε(M) = M，并且 h(S) = M > N。对每个标准的 [1,3,k]（k ≥ 3），`crossing_bound` 证明其任一可及的栈下降见证高度都严格大于 nfp epsilon (N+1)。这是下界，尚未证明 M 就是该最小不动点，也未证明 T 的所有分支可及。

## 1-Y 的逐位展开与序数增量

以下短名相对于 `One.Spine`。对标准单块词 w，要求末项至少为 3。令 R(w,n) 为原生指标 n 的展开结果截取前 |w|−1+n 项，D(w,n) 为 R(w,n+1) 的末项。[Spine.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Spine.lean) 证明截取长度足够，任何足够长的展开都给出同一个前缀，每个原生展开结果本身也是某个 R。[SpineDigit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDigit.lean) 的 `extension_iff` 给出精确边界：当 n > 0 时，R(w,n) 追加 b 是标准词，当且仅当 1 ≤ b ≤ D(w,n)。

[SpineMachine.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineMachine.lean) 的指令只读有限词和两个自然数：

```text
w → R(w,n) ++ [b]       n > 0，3 ≤ b ≤ D(w,n)
```

每一步词长严格增加，字典序严格下降。[SpineAccess.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineAccess.lean) 将追加 1 归入删尾，追加 2 归入重复整个单块。`divide` 证明 w 在原生 VM 上可及，当且仅当 R(w,1) 在原生 VM 上可及且 w 在逐位 VM 上可及。种子 [1,k+3] 的 R(w,1) 是 [1,k+2]，所以从 [1,2] 归纳可得 `global`：原生全域终止等价于逐位 VM 的所有种子 [1,k+3] 可及。

[SpineTrace.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTrace.lean) 的 `no_trace` 把后一条件改写为不存在从这些种子出发、每一步都符合上述数值指令的无限轨迹。删去每步的末项后，所得前缀逐步嵌套。种子的 R(w,n) 是 [1,k+2,…,(k+2)ⁿ]，D(w,n) = (k+2)^(n+1)。特别地，`four` 将 [1,4] 的原生可及性等价地归约到所有 n > 0、3 ≤ b ≤ 3^(n+1) 的 [1,3,…,3ⁿ,b] 在逐位 VM 上可及。长度增加本身不能排除无限轨迹。

[SpineCost.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCost.lean) 只对逐位 VM 可及的词递归定义 C(w)。在位置 n ≥ 1，先计入追加 2 的单位增量，随后按 b 从小到大做序数加法。再按位置递增累加，空和为零：

```text
S(w,n) = 1 + Σ_{b=3}^{D(w,n)} C(R(w,n) ++ [b])
T(w,h) = Σ_{n=1}^h S(w,n)
C(w)   = sup_h T(w,h)
```

[SpineRank.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRank.lean) 的 `partial_sum` 与 `cost_exact` 证明，若另有 R(w,1) 的原生单块指数 α，则 π(R(w,h+1)) = α + T(w,h)，π(w) = α + C(w)。这里的序数和不可交换。[SpineLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLimit.lean) 与 [SpineRows.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRows.lean) 无条件给出：

```text
C([1,3]) = H = |0-Y|                              cost_three
T([1,3],h) = S([1,3],h) = β(h)       h ≥ 1        three_total、three_column
C([1,2,4,…,2^(h+1)]) = β(h)          h ≥ 1        three_peak
```

最后一行是第 h 个位置取最大末项的单个子节点。它的指数为 β(h)，左端指数严格较小，被 β(h) 吸收。用序数加法的左消去律可知，该子节点的增量已等于整行。h = 1 时，得到 C([1,2,4]) = ε₀。这里没有把 β(0) = ω 当成 ε 数。

若有 `a : All`，令 A(0) = 1，A(k+1) = A(k) + C([1,k+3])。`seed_rank` 给出 ρ([1,k+2]) = ω^A(k)，`limit` 给出 |1-Y| = sup_k A(k)。这两个全域公式仍需排除上面的无限轨迹。

## 1-Y 的原样复制与跳转

设 w = p ++ [a] ++ t ++ [a+1]，其中 a > 0，t 的每一项都大于 a。[SpinePlain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpinePlain.lean) 把这一条件记作 `Plain`。最近的较小项恰为 a，首层差值为 1，`plain_output` 证明指标 d 的输出为 p 后接 d+1 份 [a] ++ t。例如 [1,2,4,3] 取指标 2 得到 [1,2,4,2,4,2,4]。

[SpineScore.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineScore.lean) 给出独立于原生可及性的序数排名。固定严格大于词中每个数的自然数 k。起始层为 0，按当前层的值 s 分块，保留空块，按原顺序求和。每块的贡献为 ω 的幂，指数由下一层对该块递归计算；到第 k 层时返回 0。若要复制的块以 a 开头，在第 a 层比较时，t 的权重严格小于 t ++ [a+1] 的权重。后一权重是 ω 的幂，任意有限个较小权重的和仍严格小于它。更低各层按指数的严格单调性传递这个不等式。

[SpineDescent.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDescent.lean) 的 `Plain.decreases` 证明原样复制后，逐位 VM 截短并降低末项仍保持同一个上界 k，且排名严格下降。因此任何无限轨迹都不能从某处起只经过原样复制节点。[SpineHard.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineHard.lean) 进一步排除末项 3 的干扰：若前缀含 2，取最后一个 2 即满足原样复制条件；否则下一步会留下一个永久保留在删尾前缀中的 2。

定义 `Hard w` 为 w 不满足 `Plain` 且末项至少为 4。`Trace.hard` 证明从种子出发的任何无限轨迹，越过任意给定步数后都还会遇到这种词。[SpineJump.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineJump.lean) 的 `Hop` 从当前词沿逐位 VM 走至少一步，恰在下一个满足 `Hard` 的词停下。中途不得跳过其他这样的词。

```text
[1,4] 在原生 VM 上可及  ↔  [1,4] 在跳转 VM 上可及            jump_four
1-Y 全域终止            ↔  每个 [1,n+4] 在跳转 VM 上可及     jump_global
```

正向用非空路径保持可及性，逆向用 `Trace.land` 从无限轨迹不断截出下一次跳转。`jump_limit` 在右侧条件成立时沿用上节累计指数的上确界。跳转只保留终止判据，公式中仍按原来的逐位 VM 计算增量。对所有这些跳转构造统一下降证明仍是待证问题。

## 排除只反复遇到末项 4 的轨迹

以下短名相对于 `One.Spine`。令 `Deep w` 表示 w 不满足原样复制条件，且末项至少为 5。[SpineVisit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineVisit.lean) 的 `Trace.deep` 证明：在任意从 [1,n+3] 出发的无限逐位轨迹中，越过任意给定步数后都还有满足 `Deep` 的节点。证明不对复制次数、词长或其他节点的末项给出统一上界。

证明分三步。先假定从某一步起再无这样的节点。由 `Trace.hard`，末项为 4 的非复制节点还会反复出现。它第一次在所选后缀中出现后，下一步会把 3 留在删尾前缀。若到第二次出现时仍无 2，则最后一个 3 就是复制根，与非复制条件矛盾。故某处起，删尾前缀里一直有 2。

此后每个非复制节点都只能写成 p ++ [2] ++ t ++ [4]，其中 t 的各项至少为 4。若最后一个 2 之后还有 3，仍会触发原样复制。[SpineFloor.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloor.lean) 的 `pair_four` 证明末列的两层父地址均指向这个 2，顶值为 1。`floor_grow` 在任意有限次复制下保持底行父地址不越过这个 2；由回填求和，右侧读数严格大于 2。因此 `four_suffix` 对每个逐位后继 v 都给出：

```text
v = p ++ [2] ++ t ++ [3] ++ u，且 u 的各项至少为 3。
```

最后只跟踪最后一个 2 之后、首个 3 之前的词；没有 3 时一直读到词尾。[SpineWindow.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWindow.lean) 的 `feed` 遇到 2 清空记录，遇到 3 停止追加，直到下一个 2 才重新开始。在首次固定一个 2 后，选取严格大于当时记录中每个数的自然数 k，用上节的 `score k 0` 度量记录。k 只约束记录，未约束整个词。

- [SpineBlock.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBlock.lean) 的 `Plain.pays` 证明原样复制保持记录的数值上界且不提高排名。复制根为 2 时，截断可落在任意副本中；复制根为 3 时，后续复制不会改变已停止追加的记录；更大的复制根可用分块排名直接比较。
- `four_decreases` 证明上述非复制步骤把记录从 t ++ [4] 变为 t，排名严格下降。[SpineDeep.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDeep.lean) 的 `below_deep` 将两种情况合并。于是排名不增且无穷多次严格下降，与序数良基性矛盾。

`visits` 从当前词沿逐位 VM 走任意非空有限路径，只要求终点满足 `Deep`。与 `Hop` 不同，途中允许经过其他满足条件的节点。`seed_visit` 证明两台机器在每个种子上的可及性等价。

```text
[1,4] 在原生 VM 上可及  ↔  [1,4] 在 visits 上可及            visit_four
1-Y 全域终止            ↔  每个 [1,n+4] 在 visits 上可及     visit_global
```

起点 [1,4] 本身不满足 `Deep`，但下一步就可能到达 [1,3,5]：取位置 1 时允许的最大末项是 9。故上述证明仍未排除从 [1,4] 出发的无限轨迹。`visit_limit` 以所有种子的访问可及性 `VisitAll` 为前提，极限公式中的增量仍由逐位 VM 计算。

## 任意深度的边界与回返

以下短名相对于 `One.Spine`。列号从 0 开始。把轨迹在时刻 m 的词记为 x(m)，其末列号为 N(m) = |x(m)|−1，末项为 b(m)。末列之前的部分称为已确定前缀。`Node.settle` 和 `Trace.fixed_tip` 证明：一步后，旧末列被写成 b(m)−1，此后这个位置的值不再改变。

[SpineBoundary.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBoundary.lean) 中，`Boundary w j` 要求 j 为有效列，其一阶差分为 1，而且右侧所有项都严格大于该列的值 a。若 j 在末列之前且末项大于 a+1，则原生指令取任何指标后，j 右侧的所有输出仍严格大于 a。逐位指令还可主动降低最后一项，`Boundary.step` 因此要求新的末项也大于 a。该结论不限制词长、列高或提取深度。

- [SpineGuard.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineGuard.lean) 的 `Guard` 允许值为 1 的列把候选指针指到 j 左侧，因为寻找更小正值的搜索不会越过它。提取时，首层只有一条链接的列可能沿底行越过边界；`Wall.unit` 证明这类列的顶值为 1，故仍满足条件。
- [SpineInterval.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineInterval.lean) 的 `Within` 要求底行父地址位于从 j 到当前列之前的区间。直接复制和上层回填均保持这个条件。沿父地址回溯时每次至少增加一个正值，故右侧读数严格大于边界值。[SpineWall.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWall.lean) 的 `Wall.output` 合并这两条路径。

[SpineStable.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineStable.lean) 和 [SpineCrossing.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCrossing.lean) 将单步引理用于从种子出发的逐位轨迹。设 m ≤ l，时刻 m 有边界 j < N(m)，边界值为 a。`Trace.crossing` 给出：

```text
存在 j < k < N(l)，使 x(l)[k] ≤ a
  ↔ 存在 m ≤ s < l，使 b(s) ≤ a+1。
```

左侧排除时刻 l 的末列，右侧排除时刻 l 的指令。反向取 k = N(s) 即可。正向若所有中间末项都大于 a+1，则逐步保留边界；最后一步只检查已确定前缀，无需假定 b(l) 的大小。

这给出两个可直接用于反例分析的判据：

- 若时刻 m 的已确定前缀已有 2，取其中最后一个 2 作为边界。`Trace.new_two` 证明区间 [N(m), N(l)) 中出现 2，当且仅当 [m,l) 有末项 3。`Trace.recurrent_two` 证明不断出现新的已确定的 2，等价于末项 3 反复出现；后一个等价式无需预设初始词中有 2。
- 若 m < l 且两端末项均为 a+2，时刻 l 不满足原样复制条件，则 `Trace.return_below` 证明严格中间某步的末项至多为 a+1。否则 m 留下的 a+1 和仍然有效的边界会迫使 l 原样复制。[SpineReturn.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReturn.lean) 的 `Trace.four_returns` 因而证明：若末项 4 的非复制节点反复出现，就一定反复出现末项 3 的原样复制节点。

这些约束允许中间经过任意高的列，尚未给出所有访问节点的统一下降量。

## 末项 3 的消去与前缀替换

以下短名相对于 `One.Spine`。设 p、q 是标准单块词，s 的所有项都严格大于 2，记 B(s) = [2] ++ s。要求 p ++ B(s)、q ++ B(s) 都是标准词。只要 s 非空，对每个指标 d 就有同一个后缀 v，使得：

```text
(p ++ B(s))[d] = p ++ B(v)
(q ++ B(s))[d] = q ++ B(v)
```

[SpinePair.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpinePair.lean) 的 `pair_extract` 用严格保序的地址映射同步祖先搜索。`pair_resolve` 还要验证根地址严格为正，才能把位移穿过伸长与回填。[SpineBase.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBase.lean) 在辅助数列 [1] ++ B(s) 上证明这一点。辅助数列只需合法，无须证明它是标准词。[SpineTransplant.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTransplant.lean) 的 `Tail.synchronize` 给出上面的两个等式；若末项大于 3，边界定理还保证 v 各项均大于 2。

[SpinePortable.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpinePortable.lean) 的 `portable_of_acc` 对原词的可及性归纳，并允许在每个副本处重新选择目标前缀。若 p ++ B(s) 可及，q 也可及，则 q ++ B(s) 可及。末项大于 3 时利用上面的同步展开；末项为 3 时，原生指令复制整个前一块。先用删尾指令取得较短词的归纳假设，再逐份把已经证明可及的副本作为下一份的前缀。空后缀由追加 2 的定理处理。

因此 [SpineUpper.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineUpper.lean) 的 `three_iff` 给出一个无须全域终止的等价式：若 w 是单块词，含有 2，且 w ++ [3] 标准，则 w ++ [3] 可及当且仅当 w 可及。

[SpineReduced.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReduced.lean) 的 `reduced` 保留逐位 VM 的所有末项大于 3 的选择。选择 3 时，只有新词的删尾前缀还没有 2 才保留该边。被略去的情况用 `ready_three` 恢复。第一次保留的 3 在下一次展开时必留下永久的 2，所以任意筛选后的轨迹至多选一次 3。由此得到：

```text
[1,4] 在原生 VM 上可及  ↔  [1,4] 在 reduced 上可及          reduced_four
1-Y 全域终止            ↔  所有种子在 reduced 上可及        reduced_global
1-Y 全域终止            ↔  不存在最终总选 b ≥ 4 的无限逐位轨迹  upper_trace_criterion
```

最后一行是反例的存在性归约。若全域终止失败，就能选出一条从种子出发、最终只用 b ≥ 4 的无限轨迹。它不要求原始机器的每条无限轨迹都具有这种形式。还需要排除这些最终只用较高末项的轨迹，才能在极限公式中消去终止前提。

## 1-Y 的连续父链与反例分类

在单块词 `p` 上，[SpineChain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineChain.lean) 的 `Chain p a` 表示能从前缀逐级支持追加值 `a`。每个单块词都支持 2。若 `p` 支持 `a` 且尾段 `s` 各项严格大于 `a`，则 `p ++ a :: s` 支持 `a+1`。所选的各级父列不必相邻，但中间的读数必须符合这个下界。例如扫描 `[1,2,5,3]` 得到上界 4；再读一个 2，上界变回 3，早先的 3 已不能用来支持追加 4。

**追加定理。** 若 `p ++ [a]` 标准且 `Chain p a`，则 `Ready (p ++ [a]) ↔ Ready p`（`Chain.iff_ready`）。证明分三步：

1. [SpineInsert.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineInsert.lean)、[SpineInsertLift.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineInsertLift.lean) 和 [SpineInsertBase.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineInsertBase.lean) 把长度为 k 的段插到第 c 列之前。地址 i 在 c 之前保持原值，否则移到 k+i。若在边界值 a 前插入的每个值都至少为 a，边界右侧各项都严格大于 a，则边界查找严格较小的父列会跳过插入段，右侧各列则至迟在边界命中。该对应保持每层的求根、复制与回填。
2. [SpineSynchronize.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSynchronize.lean) 的 `Insert.synchronize` 要求边界的一阶差分为 1，原词和插入后的词均标准，末项大于 a+1。对每个相同指标，两边得到同一新尾段，新尾段的每一项仍大于 a。末项恰为 a+1 时走 `plain_output`，复制整块。
3. [SpineCarries.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCarries.lean) 对源词的可及性归纳。空尾段必须使用低一层的 `Closes p a`，即对每个合法插入段都能恢复追加 a 的可及性。`Chain.closes` 从 2 起归纳给出这个条件。单列的一阶差分为 1 本身不能替代整条父链。

**逐位筛选。** [SpineFrontier.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFrontier.lean) 中的 `frontier p` 跳过首项，从 h = 2 起从左往右扫描。读到 x 时，若 x ≤ h 就令 h = x+1，否则 h 不变。对单块词，`chain_iff` 给出 `Chain p b ↔ 2 ≤ b ∧ b ≤ frontier p`。[SpineGaps.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineGaps.lean) 的 `gaps` 只保留新词 `v` 满足 `frontier v.dropLast < tip v` 的逐位边。对节点 w 有

```text
Ready w ↔ Ready (read w 1) ∧ Acc gaps.Step w       gaps_divide
原生 [1,4] 可及 ↔ Acc gaps.Step [1,4]              gaps_four
1-Y 全域终止 ↔ 所有 [1,n+3] 对 gaps.Step 可及      gaps_global
```

**反例分类。** 记第 k 步的已确定前缀为 Pₖ，扫描上界为 hₖ。[SpineProgress.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineProgress.lean) 证明，沿保留的轨迹 hₖ 单调不减；若当前末项等于 hₖ+1，则下一步严格增加。[SpineAlternatives.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineAlternatives.lean) 的 `split_criterion` 把全域终止等价地归约为同时排除以下两种从种子出发的无限逐位轨迹：

- **固定。** 存在 a ≥ 2，从某步起 hₖ = a，末项严格大于 a+1，且从 Pₖ 到 Pₖ₊₁ 新增的每一项都严格大于 a。`Missing` 约束整段新增读数，非仅约束选择的末项。
- **无界增长。** 对任意 a，从某步起所有 hₖ 都严格大于 a。

这里的分类针对反例的存在性：若原生终止失败，就能选出一条经过筛选的无限轨迹。任意未筛选的轨迹未必有单调上界。两类反例均仍需排除，以上结论没有给出全域良基性或精确序型。

## 临界轨迹与删段判据

对逐位节点 w，令 R(w,j) = `read w j`。[SpineCritical.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCritical.lean) 的 `Critical w` 表示 R(w,1) 可及而 w 不可及。例如 w = p ++ [b+1] 时，R(w,1) = p ++ [b]。这只是反证中使用的性质，执行指令不测试可及性。

若全域终止失败，取最小的不可及种子。对于每个临界 w，存在最小的 j 使 R(w,j+1) 不可及，否则全部原生输出都可及。此时 j > 0 且 R(w,j) 可及。取使 R(w,j) ++ [b] 不可及的最小正整数 b。追加 1 或 2 保持可及，所以 b ≥ 3。所得后继仍临界。[SpineCut.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCut.lean) 的 `Critical.unique` 和 `Cut.unique` 证明，两条从临界种子开始、每步都临界的轨迹，其种子、位置 j、数字 b 与每个状态都相同。任意无限轨迹不必唯一。

[SpineBracket.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBracket.lean) 的 `Cut.bracket` 给出边界两侧的精确判据。假定已给出临界轨迹 x，对于标准词 v 和满足 |v| ≤ |x(k)| 的 k，有：

```text
Ready v ↔ v < x(k) ↔ v ≤ R(x(k),1)
```

介于两个末项相邻的端点之间的词必须更长。由于轨迹长度严格增加，k = |v| 已足够。上下两列分别在不可及部分向下共初、在可及部分向上共终。这不提供计算临界轨迹的算法。

[SpineErase.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineErase.lean) 的 `Critical.no_erase` 排除如下一类临界词 w = p ++ u ++ [a] ++ s：

- 前缀 p 支持 a，即 `Chain p a`；插入段 u 各项 ≥ a，尾段 s 各项 > a。
- 删去 u 后得到的 v = p ++ [a] ++ s 是严格更小的标准词。

若 w 临界，则 v 更短且可及，p ++ u 也可及。沿 v 的可及性归纳，用父链给出的单位差与插入同步定理把 u 插回，即得 w 可及，矛盾。因此若 u 的首项大于 a，删段所得词必不标准。特别地，临界词 [1,b,…,2,4,8,d] 若 b > 2、中间各项 ≥ 2 且 d > 2，则必须 d > 16；否则删段后得到 [1,2,4,8,d]，它是 [1,3] 的二次幂分支允许的标准词。`Critical.delayed_two` 对任意这样的幂次前缀成立。

[SpinePrune.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpinePrune.lean) 的 `pruned` 在父链筛选后再去掉带删段证书的目标。证书只含有限词、比较、父链和标准生成证明。`strict_pruning` 验证旧机器允许 [1,4] → [1,3,3] → [1,3,2,4]，新机器排除第二步，因为 [1,2,4] 标准。若终止失败，唯一的临界轨迹必能通过所有筛选。由此得到：

```text
1-Y 全域终止 ↔ 对每个 n，Acc pruned.Step [1,n+4]      pruned_global
原生 [1,4] 可及 ↔ Acc pruned.Step [1,4]               pruned_four
```

这些等价式保留原生终止问题。固定缺值与上界无界增长两类轨迹仍需排除。

## 固定缺值与根列回返

设 x 是临界轨迹，从第 m 步起满足 `Missing x a m`。令 Pₖ = x(k).dropLast。每个新增的已确定读数至少是 a+1，待处理的末项至少是 a+2。若末项 a+2 无限次出现，[SpineRootTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRootTest.lean) 的 `Cut.backtrack` 证明：

1. Pₘ 可写成 p ++ [a−1] ++ s，s 中每一项都大于 a。列号从零开始，|p| 是最后一个 a−1 的位置。
2. 无限多次末项为 a+2 的步骤是原样复制。
3. 无限多次末项严格大于 a+2 的步骤不是原样复制，且其 `RowScan.root` 恰好等于 |p|。这两类步骤不要求相邻。

例如 a = 2 时，单块词只有首列为 1。若末项 4 无限次出现，必须有无限多次末项大于 4 的非复制步骤把根选回第 0 列。

**重放。** [SpineReplay.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReplay.lean) 与 [SpineEscape.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineEscape.lean) 比较 p ++ [b] ++ s 和 p ++ u ++ [b] ++ s。u 和 s 中的项均可等于 b，但不能更小。对应列的父地址、逐层提取和最终选根按插入长度平移，左侧的地址不变。若根不越过插入位置，两边在每个指标下读到相同的尾段。因此一条保持下界的无限续跑，若能从已可及的短词开始重放，最终必须选到插入点左边的根。

**定位。** [SpinePeriod.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpinePeriod.lean) 从原样复制的后继中找出最后一个副本。将已选列及其降低后的末项放回原块，得到不大于原块的标准词，由临界性知其可及。[SpineRootGap.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRootGap.lean) 证明即使压缩所得词仅合法，根也不可能落入被跳过的区段。[SpineRecurrence.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRecurrence.lean) 用两次最低末项和重放推出旧前缀中有一列无限次被选为根。[SpineAnchor.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineAnchor.lean) 用父链给出下界，用跳段给出上界，确定该列正是 |p|。原样复制的根值总比末项少 1，故回到 |p| 的步骤不能是原样复制。

`root_test` 将全域终止等价归约为排除以下三类通过父链和删段筛选的无限轨迹：扫描上界趋于无穷；固定缺值且末项最终始终大于 a+2；固定缺值且发生上述两类反复回返。判据只使用逐位指令、生成证明与原生选根，不测试可及性。尚未证明这三类轨迹不存在。

## 逐位轨迹的最低反复读数

设 Pₖ = x(k).dropLast，Uₖ 是从 Pₖ 到 Pₖ₊₁ 新增的整段。Uₖ 的首项是旧末项减一，其余位置也可能出现较小读数。`Settles x b k` 表示 b 在 Uₖ 中出现，不限于首项。`AboveFrom x b m` 表示从 m 起，每个 Uₖ 的所有项都至少为 b，待处理末项严格大于 b。

[SpineDriftTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDriftTest.lean) 给出两个等价判据：`drift_test` 针对全部种子，`drift_four` 单独针对 [1,4]。相应的终止性等价于不存在通过父链及删段筛选、并满足以下两类条件之一的无限逐位轨迹：

1. **读数趋于无穷（Drift）**。对每个给定的 b，都存在起始时刻 m，使得 `AboveFrom x b m`。扫描上界趋于无穷蕴含此条件；逆向没有使用。扫描上界固定也要检查这一类。
2. **存在最低反复读数（RecurrentFloor）**。扫描上界最终固定在 a，存在 b > a，使得从某一时刻 l 起满足 `AboveFrom x b l`，且无限多个 Uₖ 含有 b。至少一个固定根列反复出现，所有反复出现的根列都在同一有限前缀 Pₗ 中，读数严格小于 b。每个这样的根列都有无限多次由末项大于 b+1 的非原样复制步骤选中。对 a+2 的末项仍保留上一节的回返限制。

两类互斥。不能预设 b = a+1，也不能把反复选中的根列限制推广到只出现一次的根列。这里的分类不证明存在任一种无限轨迹；要得到全域良基性，仍须排除两类。

**局部下界。** [SpineLocalFloor.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLocalFloor.lean) 将底层父边与单位差条件分开。若标记值为 b，右侧各项严格大于 b，末项大于 b+1，且选根不在标记左侧，则新确定的整段严格高于 b。终层第零行恰选标记的例外会迫使末项等于 b+1；递归回填只需底层父边不越界和上层读数为正。

**为什么必须回返。** [SpineRenewal.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRenewal.lean) 对新增段中最后一次出现的 b 作标记。若高末项再次产生 b，局部下界迫使根越过标记，`root_gap` 进一步迫使根越过从 Pₗ 到标记之间的整个区段。若末项 b+1 无限次出现，则改用原样复制重放。两种情况都在 Pₗ 中得到反复出现的根列。

**为什么所有反复根都受限。** [SpineRootMinimum.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRootMinimum.lean) 证明根值严格小于它右边的每个值：否则取右侧最小值，`root_gap` 会跳过根列本身。对任意反复根，先在它右边等到一次 b，再等一次该根被选中，便得到根值小于 b。[SpineRootBand.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRootBand.lean) 由此限制全部反复根的位置。[SpineDrift.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDrift.lean) 证明若没有任何固定根反复出现，则可逐次抬高下界，得到 Drift。

## 新增区段的精确最小值和反复根间隔

仍记 Pₖ 为去掉末项的词，Pₖ₊₁ = Pₖ ++ Uₖ，记 dₖ 为第 k 步待处理的末项。对从种子出发的每条逐位轨迹，有

```text
Uₖ = [dₖ−1] ++ t，min Uₖ = dₖ−1
若该步不是原样复制，则 t 中每一项都 ≥ dₖ
AboveFrom x b m  ↔  对所有 k ≥ m，dₖ > b
若 dₖ > b，则 b ∈ Uₖ  ↔  dₖ = b+1
```

这里不要求临界性。[SpineHeadEdge.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineHeadEdge.lean) 和 [SpineHeadValue.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineHeadValue.lean) 从选根后的底层父边证明：高行拼接和递归回填时，新首列之后的每列都沿底层父边回到新首列，逐边累加正值。终层第零行拼接按原块周期读数，只有这种情形能重复最小值。[SpineHeadMinimum.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineHeadMinimum.lean) 将结论限制到实际读出的区段；[SpineTipFloor.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTipFloor.lean) 证明 Drift 等价于末项趋于无穷。若 b 是最低反复读数，末项 b+1 必然无限次出现，且充分晚的这些步骤都是原样复制。

**非原样复制的间隔。** 若选根为 j，根值为 v，则右侧每项至少是 v+2。否则取最后一个 v+1；其第一差分必为 1。若末项为 v+2，直接选父将命中这个 v+1 并触发原样复制。若末项更大，单位差边界禁止选根跨过该列。两者都与原假设冲突。见 [SpineRootSeparation.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRootSeparation.lean)。

对扫描上界最终固定为 a、最低反复读数为 b 的临界轨迹，[SpineReturnGap.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReturnGap.lean) 进一步得到：

- 每个反复根的值 v 都满足 a−1 ≤ v ≤ b−2。任意两个反复根按位置从左到右排列，值至少增加 2。
- 当 b = a+1 或 b = a+2 时，反复根恰有一个，位置是扫描上界稳定后前缀的最后一个 a−1。因为该列之后所有值都大于 a，而反复根的值至多为 a。例如 a = 2 时，b = 3 和 b = 4 都只可能反复选回第 0 列。单次选根仍可落在别处。

[SpinePinned.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpinePinned.lean) 的 `tip_test` 和 `tip_four` 分别给出全域和 [1,4] 的终止判据。两者都只检验逐位指令、父链、删段和上述轨迹条件；没有把全域良基性用作假设。仍需排除末项趋于无穷与最低值反复出现的两类轨迹。

## 反复选根的搜索深度和回返下降

[SpineDepthCost.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDepthCost.lean) 的 `Profile w j d r` 记录在 w 末列成功执行的原生寻根计划：根列 j，递归提取对角线 d 次，最后一层在第 r 行选父（从 0 计）。设 v 是根列读数。对**任意**右侧列 q 都有

```text
v + d + r + 1 ≤ w[q]                         Node.profile_bound
非原样复制时 0 < d + r                        Profile.positive
```

[SpineDepth.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDepth.lean) 先按每次提取和每条竖边消耗的读数证明相邻列上界。对任意 q，在根右侧取最小值 b；删去根与该最小值之间的区段，使它成为右邻。[SpineDepthMap.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDepthMap.lean) 证明这种删段保留计划的提取次数和终层行号，短词只需合法。故先得 v+d+r+1 ≤ b，再由 b ≤ w[q] 得到一般界。右侧列无须在寻根所经过的链上。

[SpineDepthSplit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDepthSplit.lean) 和 [SpineDepthTwo.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDepthTwo.lean) 处理非原样复制且有右侧读数 v+2 的情形。此时 d+r = 1。若根的第一差分为 1，必为 (d,r) = (0,1)；否则必为 (1,0)。判定只依赖根及其左侧的前缀。

[SpineDepthTrace.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDepthTrace.lean) 把这两个结论用于轨迹。若固定根 j 反复出现，等到 j+1 列也固定后，它就给所有后续回返同一有限上界。两次有限抽屉原理得到**同一对** (d,r) 反复出现，即使末项趋于无穷也成立，前提是确有反复根。若有最低反复读数 b，待 b 在所有反复根右侧固定后，每次回返都满足 1 ≤ d+r ≤ b−v−1。这里所有反复根共用同一开始时刻。

[SpineDepthAnchor.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDepthAnchor.lean) 的 `Cut.locked` 进一步处理扫描上界固定为 a 且 b = a+1 的临界轨迹。唯一反复根的值为 a−1。充分晚的每次选回该根都满足：

| 缺值 | 根列和第一差分 | (d,r) |
| --- | --- | --- |
| a = 2 | 第 0 列，第一差分 0 | (1,0) |
| a > 2 | 最后一个 a−1 所在列，第一差分 1 | (0,1) |

**回返之间的下降。** [SpineDepthDrop.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDepthDrop.lean) 的 `Trace.drop_after_two` 不要求临界性。若第 m 步末项为 t，底层父列 p 的值为 t−2，且第 l > m 步选根不超过 p，则存在 m < k ≤ l 使得第 k 步末项严格小于 t。否则，p 右侧旧列都大于 t−2，各步新增读数至少为 t−1，旧末项的位置恰好固定为 t−1。在第 l 步，p 是严格后缀最小值，末项至少为 t，`Node.suffix_separation` 却要求 p 右侧全部读数至少为 t，矛盾。

在上表 a > 2 一行，末项的第一差分必为 2，底层父列不在反复根左侧。[SpineDepthTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDepthTest.lean) 的 `Cut.return_dips` 因此把上述下降用于每次足够晚的回返；`depth_test` 和 `depth_four` 分别接入全域和 [1,4] 的判据。下降可以发生在两次回返之间，之后末项仍能回升；不能据此断言各次回返的末项严格递减。a = 2 的提取分支、其他读数间隔及末项趋于无穷的分支也仍需处理。

## 最低读数回返时的尾段下降

设 b 是最低反复读数。从某一步起，所有末项都大于 b，末项 b+1 反复出现且每次都原样复制。按先后顺序列出这些时刻 t₀、t₁、……，不跳过中间的访问。将当时的词唯一写成

```text
x(tₙ) = pₙ ++ [b] ++ sₙ ++ [b+1]，其中 sₙ 每一项都大于 b。
```

[SpineTailDrop.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTailDrop.lean) 的 `Trace.next_floor` 和 [SpineTailChain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTailChain.lean) 的 `Trace.tail_chain` 证明 **sₙ₊₁ < sₙ**（严格字典序）。原样复制后，选中的新副本中直到新末项的那段至多等于 sₙ；去掉后续访问时的末项得到严格不等式。两次访问之间末项都大于 b+1，所以中间固定的新列都大于 b，最后一个 b 不动。期间允许任意换根、提取和回填。

这个下降尚不足以证明终止。尾段脱离前缀后没有标准生成证明，任意有限词的字典序也不良基。为检验它们是否能接回同一位置，固定任一次旧访问 n，令 P = pₙ ++ [b]。P ++ sₙ 是可及的标准词。[SpineTailGap.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTailGap.lean) 和 [SpineTailCeiling.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTailCeiling.lean) 在它以下取最小标准上界，得到一份可及且可展开的词 w。对充分晚的所有 l 和任意 j 都有

```text
read w j ≤ P ++ sₗ < w。
```

所有标准词 y < w 也都满足 y ≤ P ++ sₗ。因此 P ++ sₗ 本身不再是标准词。[SpineTailStream.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTailStream.lean) 的 `Ceiling.prefix_iff` 给出逐前缀判准：P ++ sₗ 的前缀是标准词，当且仅当它是某个 read w j 的前缀。w 可以依赖旧访问 n，但不能随 l 改变。

[SpineTailBarrier.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTailBarrier.lean)、[SpineTailMaximum.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTailMaximum.lean) 和 [SpineTailCross.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTailCross.lean) 给出首次不合法位置的两种可能：

1. **固定超界。** 存在固定的 u 和 c，使所有充分晚的 sₗ 都以 u ++ [c] 开头。P ++ u 是标准词，但这个位置允许的所有数字都小于 c。
2. **位置右移。** 对每个长度界，充分晚的首次超界都在该界以外。P ++ sₗ 逐位趋向同一份 w 的原生读数流。在任一次充分晚的超界处，实际数字 c 严格大于此处最终稳定的数字 d，且 d 恰是 P ++ u 之后允许的最大数字。

[SpineTailDigit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTailDigit.lean) 将两种情形都落实到具体指令：存在 j > 0 满足 read w j = P ++ u，且 digit w j < c = digit x(tₗ) (length(u)+1)。右端是在本次最低末项的原样复制中读出的下一位。[SpineTailTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTailTest.lean) 的 `Cut.tail_law`、`tail_test` 和 `tail_four` 要求同一条尾段链对每个旧位置都满足这一限制。尚需排除上述两类超界；末项趋于无穷的分支没有反复最低读数，仍需单独处理。

## 删段重放的首次分歧

沿同一条临界轨迹，设从时刻 m 起所有末项都大于 b，且 b 反复写入固定前缀。在一次足够晚的最低末项访问 l，令 x(l) = p ++ (b :: s) ++ [b+1]，其中 s 的每一项都大于 b。下一步在若干完整的 (b :: s) 之后选中一列。[SpinePeriod.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpinePeriod.lean) 的 `Cut.copy_start` 证明，删去这批完整块得到的短词既标准又可及。

从 l+1 起在每个状态的同一地址删去相同的块，按原轨迹的指标与所选数字重放。若一直成功，短词也有无限执行，与可及性矛盾。[SpineMismatchTrace.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineMismatchTrace.lean) 的 `Trace.fault` 找到第一次失败 k。此时短词仍为可及的标准节点。两边搜索都选中同一个旧根 q，提取深度 d 和终层行号 r 也一致。首个读数分歧 j 若在所选位置 i(k) 之前，只知两值不同；若恰在 i(k)，则短词允许的最大数字严格小于实际选择。

记 c = p.length。根在删段左侧，即 q < c。在第一次复制中，前 c−q 列来自旧区间 [q,c)。两边的复制宽度相差删段长度。引用根左侧的父列时地址不变，引用副本内的父列时地址恰好平移。拼接头单独保留旧末列的引用。[SpineWindowLift.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWindowLift.lean) 的 `Insert.early_resolve` 还通过逐层提取和回填证明这段内的提升一致。用一次完整复制读取该前缀，[SpineWindowDigit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWindowDigit.lean) 的 `Fault.distance` 给出：

```text
c − q ≤ j ≤ i(k)
```

从 m 起新固定的列都至少为 b，但根值加 d+r+1 至多为 b，故 q 必在 x(m) 去末项后的有限前缀里。反复访问使 c 任意大。[SpineDistantFault.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDistantFault.lean) 的 `Cut.fixed_fault` 同时固定 q、d、r，仍能找到任意晚且首次分歧任意远的失败。[SpineWindowTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWindowTest.lean) 的 `Cut.long_returns` 证明这些参数满足同一个 `Budget`，并在末项大于 b+1 的非原样复制步骤上需要无界读取。

`Cut.plan_bounds_drift` 证明：如果每组固定的 (q,d,r) 在充分晚的非原样复制步上都有读取上界，末项就必须趋于无穷。上界和生效时刻均可随这组三元组改变。统一上界是其特例，见 `Cut.bounded_reads_drift`。原样复制步的长度无需受限。`window_test` 和 `window_four` 将这一必要条件连同尾段条件分别用于全域和 [1,4]。同一搜索参数的无界读取以及末项趋于无穷仍未排除。

## 连续最低访问的副本内位置

设 tₖ 为第 k 次最低末项 b+1 的访问时刻，sₖ 为最后一个已固定的 b 之后、末项之前的尾段。按时间顺序列出连续访问，不跳过中间的 b+1。记 i(t) 为该步读取长度，r(t) 为所选数字，L(t) 为状态词长。此时复制块是 b :: sₖ。以下位置从 1 开始计数，余数 0 指向块首的 b。

```text
Rₖ = i(tₖ) mod (length(sₖ)+1)
1 ≤ Rₖ ≤ length(sₖ)
length(sₖ₊₁) + 1 = Rₖ + L(tₖ₊₁) − L(tₖ+1)
```

[SpineFloorOffset.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloorOffset.lean) 的 `floor_offset` 从实际展开中分离完整副本。下一末项仍大于 b，故选择不能落在 b 上。[SpineFloorInterval.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloorInterval.lean) 的 `TailChain.pivot` 证明，前 Rₖ−1 项恰是相邻尾段的最长公共前缀。若立即回返，下一尾段到此前缀为止；否则第 Rₖ 项变为 r(tₖ)−1，严格小于旧值，其余新列均由两次访问之间的执行给出。长度公式里的 tₖ+1 是本次访问后的一个机器时刻，区别于下次访问 tₖ₊₁。

**余数本身趋于无穷。** 严格下降的尾段在每个固定长度上最终有共同前缀，故 [SpineFloorResidue.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloorResidue.lean) 的 `TailChain.residues` 排除了靠增加完整副本数反复选中靠左位置的情形。[SpineFloorVisits.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloorVisits.lean) 的 `TailChain.covers` 确认从第一次列出的访问起，没有遗漏任何最低访问。[SpineFloorTrace.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloorTrace.lean) 中的 `Trace.deep_or_drift` 只用从 [1,n+3] 出发的 Spine 指令：任意无限轨迹要么末项趋于无穷，要么存在反复出现的最低末项，且其每次充分晚的访问都满足上述余数结论。于是，若末项反复落在某个有限范围内，又对每个固定末项分别有最终的副本内位置上界，就不可能无限执行。这里不限制非原样复制的读取长度，也不要求所有末项有统一上界。

**与旧前缀超界的关系。** [SpineFloorRecord.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloorRecord.lean) 的 `FinalChange` 表示 Rₖ 严格小于所有后续余数。这样的 k 任意晚都存在：取未来余数最小值最后一次出现的时刻。此时不可能立即回返，第 Rₖ 项永久固定为 r(tₖ)−1。对某个旧前缀 P，若越界位置右移，则在其标准词间隙固定后，[SpineFloorMinimum.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloorMinimum.lean) 的 `TailChain.overflow_minimum` 给出

```text
把 sₖ 接到 P 后首次超界的尾段位置 = min { Rₗ | l ≥ k }。
```

此前的标准前缀会一直保留，所以以后不能选到更左侧；超界数字最终要变小，所以必有一次恰好选到这里。任意两个满足移动条件的旧前缀在共同生效时段具有相同的首次超界位置、实际数字和稳定数字。在 `FinalChange` 时刻，[SpineFloorOverflow.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloorOverflow.lean) 的 `record_overflow` 还把旧上界词在该位置的最大允许数字精确标为 r(tₖ)−1。

[SpineFloorTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFloorTest.lean) 的 `offset_test` 与 `offset_four` 把余数条件及上述两类旧前缀限制施加到同一条临界轨迹。它们没有排除固定超界、满足最小值等式的移动超界或末项趋于无穷，也没有给出全域排名。

## 把后来的尾段接回旧前缀

仍用上节的连续访问。固定第 k 次访问，写 Pₖ = pₖ ++ [b]，定义两个自然数：

```text
Dₖ = length(pₖ) − length(p₀)
Mₖ = min { Rₕ | h ≥ k }
```

**对每个 l ≥ k，取 sₗ 的任意前缀 v，只要 length(v) ≤ Mₖ + Dₖ，Pₖ ++ v 就是标准词。** 这里 k 从零开始，Dₖ ≥ k。该结论只用从种子出发的 Spine 轨迹和连续最低访问，不需要临界性。

1. [SpineTransferRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTransferRead.lean) 和 [SpineTransferSuffix.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTransferSuffix.lean) 比较在标记 b 前插入若干列的两台机器。若插入段和标记前连续 D 列都不小于 b，跨标记的根必须落在这 D 列之前。两边前 D+1 次读取的对应部分相同。选最大允许数字就继续读取；选较小数字 c 时，两边都可从 c+1 重新开始，重新取得完整的读取范围。
2. [SpineTransferCone.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTransferCone.lean) 和 [SpineTransferChain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTransferChain.lean) 证明 pₖ₊₁ 恰由 pₖ 追加一个或多个完整的 b :: sₖ 得到。新旧位置都允许 sₖ。对较小的续段，公共开头不用计入读取长度；从首次降低的数字重启后，还可接回 Dₖ 列。下一位置已经多出至少 length(sₖ)+1 列，足够把这段从任意更晚的位置先接到下一位置。
3. [SpineTransferBound.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTransferBound.lean) 的 `project_common` 因而允许共同开头长 d 时接回至多 d+1+Dₖ 列。前 Mₖ−1 列在所有后续访问中都保留。取 d = Mₖ−1 即得上式；更短的前缀直接由原词取得。

[SpineTransferBarrier.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTransferBarrier.lean) 和 [SpineTransferTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTransferTest.lean) 给出三个后果：

- 接回第 k 个位置后，固定超界和移动超界的首次拒绝位置都严格大于 Mₖ + Dₖ（从 1 开始计数）。因此不能在无穷多个旧位置上以同一个有界位置超界。
- 一旦第 k 个位置进入上文的标准词间隙，对处于间隙内的每个 l ≥ k 都有 Rₗ > Mₖ + Dₖ。因为受保护的前缀是标准的，在间隙内不会再改变。
- 若连 Pₖ ++ sₖ₊₁ 都不是标准词，则 L(tₖ₊₁) − L(tₖ+1) > Dₖ + 1。这里使用两次访问实际共有的 Rₖ−1 列。tₖ 当步复制的完整块不计入这段增长。

对任意给定长度都能找到足够晚的旧位置，使今后的这段前缀始终可接回。不能据此交换量词，断言存在一个旧位置允许所有长度。每个旧位置仍可能各有一个更远的固定超界，移动超界和末项趋于无穷也尚未排除。

## 稳定尾序列不可能最终周期化

固定一条临界轨迹和其中任意一条连续最低访问链。每个长度的尾段前缀最终不再变化，这些前缀确定一条无限数字序列 S。[SpineRiseStable.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRiseStable.lean) 的 `Cut.stable_rises` 证明：任给起点界 c 和长度 N，都能找到 j ≥ c，使得

```text
S[j] < S[j+1], S[j] < S[j+2], …, S[j] < S[j+N]。
```

下标从零开始。后 N 项之间没有单调性要求。所有这些数字在同一段前缀中永久固定，不能用每次访问中临时出现的长区段代替。

1. [SpineRiseBlock.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRiseBlock.lean) 的 `Node.read_high` 证明，非原样复制的连续读取以末项减一开始，后面的读数都严格大于这个首项。如果长短两台机器在同一次读取的第 j 个位置后给出不同上限，根必须跨过插入位置。根值严格小于标记，而第一位已经大于标记，故这次读取不可能是原样复制。由上节的共同读取范围，发生分歧时首项之后至少已有 D 列严格大于它。
2. [SpineRiseTransfer.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRiseTransfer.lean) 和 [SpineRiseCone.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRiseCone.lean) 把上述条件用于每次重启。取足够晚的旧位置 k，使前 c 列已稳定且 Dₖ ≥ N。如果待接回的前缀在末位之前没有上述区段，首个降低不会早于前 c 列，之后每次读取都能继续或重启。因此整个前缀可接回，不再要求它的总长度有界。
3. 在旧位置的标准词间隙中取首次被拒绝的数字。它之前的所有列都永久保留。若其中没有上述区段，连被拒绝的数字也能接回，矛盾。证明同时覆盖固定超界和移动超界。

[SpineRisePeriod.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRisePeriod.lean) 的 `StableRises.aperiodic` 允许任意有限的非周期开头和相位差。若此后以正整数 N 为周期，取 c 在周期段内，就同时有 S[j] = S[j+N] 和 S[j] < S[j+N]。原样复制指令的读数反复输出同一个有限块，所以在移动超界时，S 跟随的上界词 w 必须满足 `¬Plain w`。这里限制的是旧上界词，最低访问本身仍是原样复制。

[SpineRiseTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRiseTest.lean) 的 `rise_test`、`rise_four` 将这一限制用于全域和 [1,4]。非周期序列仍可能满足该条件，例如严格递增的自然数序列。尚未排除所有非周期的回返链，也没有处理末项趋于无穷的情形。

## 非原样复制的每个块首都是严格最小值

给定单块标准节点 w，末项 T > 2，原生选根位置 q，副本宽度 W = length(w) − 1 − q > 0。读数从零开始计数，记 D(i) = digit w i。若 w 不作原样复制，[SpineCopyGrowth.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCopyGrowth.lean) 证明对任意自然数 h：

```text
D(0) = T − 1
hW < i  ⇒  D(hW) < D(i)
hW ≤ i  ⇒  T − 1 + h ≤ D(i)
```

因此 D(i) 趋于无穷。块内读数不必单调。[SpineCopyEdge.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCopyEdge.lean) 证明在终层拼接与递归重建两条路径上，第 h 个块首之后的底层父列都不越过这个块首向左走。终层先平移一次完整的列区间，再对剩下的块归纳；重建时单独处理拼接头和内部列的平移量。[SpineCopyValue.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCopyValue.lean) 用底层父边回填：每次沿边增加一个正数，所以后续每列的值都严格大于块首。终层在第零行拼接且顶值为 1 的例外会产生原样复制，已由假设排除。

对临界轨迹的连续最低访问链，若有一个旧前缀 P 没有固定超界，稳定尾序列 S 就跟随某个固定上界词 w 的读数流。由上节知 w 不能作原样复制。[SpineCopyStream.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCopyStream.lean) 从第一次读取恢复 w 的单块条件，并将下标对齐。对 S 中从零计数的位置 j：

```text
length(w) + hW ≤ length(P) + j  ⇒  T − 1 + h < S[j]。
```

若 k 是永久替换时刻，即 Rₖ 严格小于其后所有副本内位置，则 S[Rₖ−1] = r(tₖ)−1。由此得到

```text
length(w) + hW < length(P) + Rₖ  ⇒  T + h < r(tₖ)。
```

[SpineCopyLaw.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCopyLaw.lean) 的 `Cut.copy_law` 证明：要么每个旧位置都有固定超界，要么上述线性界成立，稳定尾数字与永久替换时的选值都趋于无穷。后一情形还给出统一结论：对任意 B，充分晚的 l 上，任一已进入自身标准词间隙的旧前缀若发生移动超界，稳定数字 d 和实际数字 y 都满足 B < d < y。这里不要求所有旧前缀同时进入间隙。

[SpineCopyTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCopyTest.lean) 的 `copy_test`、`copy_four` 保留两种可能。稳定尾序列 S 的增长与原轨迹末项的增长是不同条件：前者仍允许原轨迹无穷多次回到同一最低末项。尚未排除所有旧位置固定超界、满足线性界的移动超界，以及原轨迹末项趋于无穷。

## 稳定尾序列的最小值间隔

记 a 为最低标记，访问时的末项为 a+1，S 为同一条临界回返链的稳定尾序列。考察在 S 前补上 a 后的序列。**若某一项 b 严格小于它右侧的所有项，那么右侧所有项至少为 b+2。** 特别地，S 中没有 a+1；在任意永久替换时刻 k 都有 r(tₖ) ≥ a+3。这两条结论也适用于固定超界。

[SpineShield.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineShield.lean) 和 [SpineShieldTransfer.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineShieldTransfer.lean) 从有限前缀入手。设其中有一项 b，自此所有后项都大于 b，且已出现 b+1。当下一次从 d+1 重启读取且 d > b 时，若根在 b 处或更左，`Node.suffix_separation` 就禁止右侧出现 b+1。因此根无法跨过前缀前方的插入段，长短两边可以重放任意长的读取。连续降低导致的重启也保留这个条件。

[SpineShieldChain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineShieldChain.lean) 和 [SpineShieldLaw.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineShieldLaw.lean) 将重放沿整条链传递。固定上述前缀已经稳定的旧位置，取进入标准词间隙后的首次拒绝。拒绝之前的数字永久保留，拒绝处的实际数字也不小于该位最终的数字。若从 b 之后一直没有回落到 b 或更小的数，则连被拒绝的数字也可接回，矛盾。故在同一条 S 中，b 之后一旦出现 b+1 且中间都大于 b，以后一定还会出现某个不超过 b 的数字。

对没有固定超界的每个旧前缀 P，[SpineShieldStream.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineShieldStream.lean) 证明相应的最小上界词 w 严格延伸 P，故从首个读数开始就能在 S 内对齐。沿用上节 T、W 和 D 的记号，[SpineShieldGrowth.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineShieldGrowth.lean) 在这个条件下把下界加强为：

```text
hW < i  ⇒  D(hW) + 1 < D(i)
D(hW) ≥ T − 1 + 2h
length(w) + hW ≤ length(P) + j  ⇒  T + 2h < S[j]
length(w) + hW < length(P) + Rₖ  ⇒  T + 2h + 1 < r(tₖ)  （仅永久替换时刻）
```

每个副本首项都严格小于之后所有读数，因此可逐块使用间隔结论。对一般非原样复制节点仍只有上节的下界。[SpineShieldTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineShieldTest.lean) 将两种超界共同满足的限制和逐个旧前缀的判据用于全域与 [1,4]。这些条件本身仍允许有间隔的无限增长，未证明所有临界轨迹都不存在。

## 上界词的底层父差

在无固定超界的分支中，令 P = p ++ [a]。取任一严格延伸 P、非原样复制且其读数流与稳定尾序列对齐的单块标准节点 w。记末项为 T，末项在原始数列中的底层父列为 j，父值为 b。[SpineShieldParent.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineShieldParent.lean) 的 `ShieldLaw.parent_gap` 给出

```text
length(p) ≤ j，   b + 3 ≤ T。
```

第一次读取把 T 改成 T−1。这个数在稳定尾序列中，故 T−1 ≥ a+2。标记 a 本身就是候选父值，所以最近的较小列 j 不会落在标记左侧。父列与末项之间的原有数字都至少是 T。若 T = b+1，展开就是原样复制；若 T = b+2，第一次读取会留下 b+1，而其后的全部读数又都严格大于 b+1。于是 b 在补上标记的稳定尾序列中严格小于所有后项，却出现了 b+1，与上节的间隔定理矛盾。

底层父列 j 与最终选根位置 q 可以不同。若 q 右侧有任意一列恰为根值加二，`Node.profile_two` 原本允许两种搜索方式。其中不提取对角线、在第 1 行结束且根的一阶差为 1 的情形，由 `Profile.row_one` 强制 T = b+2，已被排除。因此 `ShieldLaw.profile_gap` 只留下提取一次、在第 0 行结束且根的一阶差不等于 1 的情形。

[SpineParentTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineParentTest.lean) 的 `parent_test`、`parent_four` 把这两条限制用于全域和 [1,4]。限制对每个满足条件的上界词成立，包括上节提供宽度和增长下界的同一个 w。它们尚未排除其余搜索方式、固定超界或原轨迹末项趋于无穷的情形。

## 所有旧位置共用的重启搜索

设连续最低访问链的第 k 个标记前缀为 pₖ ++ [a]，S 为这条链的稳定尾序列。[SpineForkUniform.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineForkUniform.lean) 的 `Cut.uniform_restarts` 证明：存在一组固定的根位置 q、对角线提取次数 d 和终止行 r，满足

```text
q < length(p₀)，  0 < d+r，  p₀[q]+d+r+1 ≤ a。
```

任给 c，都存在 S 的一段前缀 z ++ [b] ++ t，其中 z、t 的长度都至少为 c，且 t 中每个数字都大于 b。对**每个** k，在 pₖ ++ [a] ++ z 后追加 b+1，原生搜索都得到同一组 (q,d,r)。先固定搜索参数，再选长度和稳定前缀，最后才选旧位置。这里的词满足合法输入条件，不要求它从种子可达。

1. [SpineFork.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFork.lean) 和 [SpineForkChain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineForkChain.lean) 从旧位置的一次首次拒绝出发，逆向经过有限多个相邻位置，找到一对接受情况不同的位置。在较长输入可以读出的范围内，若两边的下一位上限相等，取到上限便继续读，取较小数字就同时重启。因此必有一次重启后两边读出相同前缀、下一位上限不同。该共同前缀严格短于包含被拒绝数字的词，已经永久固定。两个上限的大小方向不作假定。
2. [SpineForkPlan.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineForkPlan.lean) 和 [SpineForkStable.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineForkStable.lean) 证明选根必须越过插入段，否则两边的整次读取相同。把新增副本全部去掉，根仍在 p₀ 内，且两边搜索的深度与终止行相同。在原位置 pₘ 上，分歧下标至少为 length(pₘ)−q，故共同读取长度可以任意大。选择足够晚的旧位置还可让重启发生在 S 的前 c 位之后。重启末项为 b+1，第一位读出 b，此后的共同读取严格高于 b。
3. [SpineForkLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineForkLimit.lean) 用根位置和搜索成本的有限界选出同一组反复出现的参数。再把每个旧位置新增的副本插回，根在插入点之前，搜索保持原结果。对固定旧位置，若从第 h 次访问起已进入标准词间隙，则 length(z) > length(sₕ) 时，加一后的词不可能是标准词：它低于间隙起始词，却高于充分晚的尾段，违反间隙条件。

若某个旧位置的 S 跟随上界词 w，记 D(j) 为它的第 j 个读数。[SpineForkTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineForkTest.lean) 的 `UniformRestarts.probes` 将上述条件化成关于单个 w 的必要条件：对任意大的 j，可以找到这样的下标，使 `read w j ++ [D(j)+1]` 合法但非标准，且原生搜索得到 (q,d,r)。同一个三元组适用于所有这样的旧位置和上界词，下标可随 w 改变。这里的 q 是加一后搜索的根，不要求等于 w 自己的根。

`fork_test` 和 `fork_four` 将这一限制用于全域与 [1,4]。固定超界同样满足统一重启结论，但未必有跟随 S 的上界词。仍须排除具备这些搜索性质的回返链，以及原轨迹末项趋于无穷的情形。

## 最近缺失层之上的回返只能固定超界

设一条临界轨迹从某时刻起缺失层固定为 A，且 A > 2。若此后反复固定数值 A+1（即末项反复取 A+2），则从这段轨迹中取得的连续最低访问链上，**每一个旧位置都必须有固定超界**。具体地，记标记 a = A+1，旧前缀为 Pₖ = pₖ ++ [a]。对每个 k，存在 u、y 和 m，使得此后每个 l ≥ m 的尾段都以 u ++ [y] 开头，Pₖ ++ u 标准，但该位置允许的每个数字都严格小于 y。u、y、m 可以依赖 k。

证明使用更一般的条件：p₀ = f ++ [h] ++ s，h = a−2，已有父链支持 h，且 s 中每项都至少为 a。[SpineProbeFrontier.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineProbeFrontier.lean) 用最后一个受到支持的列给出 h = A−1。A = 2 时这个列是初始的 1，没有所需的一阶差，故不在本结论内。

1. [SpineProbeAnchor.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineProbeAnchor.lean) 证明，在相邻访问共同重启且读数上限不同时，搜索根既要越过标记，又不能越过 h 向左。两者之间的列都至少为 a，故根只能是 h。它的一阶差为 1，标记恰好比它大二，所以必须不提取对角线，在第 1 行结束。这里使用的是两边实际的标准重启词。
2. [SpineProbeGap.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineProbeGap.lean) 将父列分解用于合法的加一输入。若重启读取的第一位 b 严格小于稳定尾序列中的全部后项，则重启末项 b+1 与底层父值的差至少是三。差一只会原样复制；差二会在父值之后留下其后继 b，此后不会再回落，违反最小值间隔。第 1 行结束且根的一阶差为 1 却强制父差为二，矛盾。
3. 因此 [SpineProbeReturn.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineProbeReturn.lean) 的 `Cut.late_dips` 得出：任给 c，在稳定尾序列中任意靠后都能找到一个数字 b，其后连续至少 c 项都严格高于它，但更远处仍会回落到 b 或更低。若稳定尾序列跟随某个非原样复制的上界词，[SpineProbeMinimum.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineProbeMinimum.lean) 证明只要 c 达到一个副本宽度就不可能回落。因为接下来的一个宽度内必有一个块首，块首又严格小于其后所有读数。原样复制已由非周期性排除。
4. 固定超界与移动超界的二择一遂只剩前者。[SpineProbeTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineProbeTest.lean) 的 `Cut.nearest_chain` 从原轨迹的反复固定条件直接给出这条链，`probe_test`、`probe_four` 分别用于全域与 [1,4]。

本结论排除了上述条件下的移动超界。它仍允许每个旧前缀各有一个固定拒绝点，且这些位置随 k 增长。其他缺失层与最低回返值的间隔、原轨迹末项趋于无穷的分支也尚未排除。

## 近锚点回返中的整块平移

沿用上节的近锚点条件。记标记为 a，连续最低访问的尾段为 sₖ，稳定尾序列为 S。**对任意一次旧访问 k、任意位置界 c 和任意高度界 N，都有 δ > N，使下列完整块出现在 S 的位置 c 或更右处：**

```text
[a+δ] ++ map (· + δ) sₖ ++ [a+δ]。
```

平移量对整个块相同。它可以依赖 k、c 和 N；没有断言每个指定的平移量都出现。

1. [SpineTranslateRow.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTranslateRow.lean)、[SpineTranslateDigit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTranslateDigit.lean) 和 [SpineTranslatePrefix.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTranslatePrefix.lean) 处理不提取对角线、在第 1 行结束且根的一阶差为 1 的单块标准节点 w。设末项为 T，根地址为 q，副本宽度为 W。对 0 ≤ i < W，读数满足 `D(i) + w[q] = w[q+i] + (T−1)`。根的高度为 1，拼接只改变底行父链接。副本内部列的底行和高行父链接全部指向副本内的对应位置。按列归纳，再从各列顶端向下回填，正行的值不变，底行统一增加 T−1−w[q]。这里只使用第一个副本。
2. [SpineTranslateChain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTranslateChain.lean) 取相邻访问间的读取分歧。短词在分歧之前至少读了 length(pₘ)−q 位，所以从根到标记前的整段已经平移进入 S。可以同时要求 m 任意大、平移段的起点任意靠右。[SpineTranslateBlock.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTranslateBlock.lean) 证明只要 m ≥ k+2，pₘ 就包含完整的 a :: sₖ 以及下一个 a。即使只生成一个完整副本，下一次访问也会补上右标记。
3. [SpineTranslateRise.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTranslateRise.lean) 的 `BlockEcho.again` 将 S 中已经稳定的有限段放回某次实际访问的尾段，再对该次访问应用整块平移。每次至少增加一，迭代即得任意高度界。先在某个 sₗ 中取得大于 a+N 的数字，再平移整个带首尾标记的块。因此在任意远处都有一段从 b > N 出发、内部全部严格高于 b、峰值高于 b+N、最后回到 b 的稳定数字。这里的回落是峰值到末端的总落差，未要求一步完成。
4. [SpineTranslateTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineTranslateTest.lean) 的 `Cut.nearest_echo` 将平移、无界回落和每个旧位置的固定超界放在同一条连续访问链上。`translate_test` 与 `translate_four` 分别用于全域和 [1,4]。这些条件排除了稳定数字有界或最终回落幅度有界的近锚点反例，尚未排除所有固定超界。

## 近锚点的首次分歧与固定拒绝位置

仍取同一条连续最低访问链，标记为 a，首次访问的左前缀为 p₀，且有近锚点。记第 k 次访问的左前缀为 pₖ，尾段为 sₖ，Rₖ 为尾段中从 1 开始计的变化位置，Mₖ = min { Rₗ | l ≥ k }。设稳定尾序列 S 以 v ++ [b] 开头。在 pₖ ++ [a] 后可以接 v，但任何能继续接的数字都小于 b。这时有

```text
length(v) ≥ length(pₖ) − length(p₀) + 2 Mₖ。
```

1. [SpineSeamCell.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSeamCell.lean)、[SpineSeamHead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSeamHead.lean) 和 [SpineSeamRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSeamRead.lean) 把第一副本的平移公式延伸到宽度 W 本身。第二副本的首列沿用末列平移后的底层父列，故 D(W) + w[q] = (T−1) + (T−1)。相当于先把原词末项 T 改成 T−1，再把这一列与前面的列一起平移。若忽略端点，恰在两份副本之间发生的分歧就不在证明范围内。
2. [SpineSeamPivot.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSeamPivot.lean) 的 `copy_cap` 证明，若重启后读出的稳定前缀 z ++ [B] 仍是旧尾段的前缀，则插入完整副本的一侧不能在 z 后接 B+1 重启。故该稳定前缀必与旧尾段不同。此前位置一直不变，首个不同位置迟早改变，因此该位置就是未来变化位置的最小值。
3. [SpineSeamCompare.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSeamCompare.lean) 和 [SpineSeamVisit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSeamVisit.lean) 的 `TailChain.first_split` 用同根、同末项的两次读取比较这个位置。若第 m 个旧尾段在该位是 H，稳定值是 L，则 L < H。令 q 为共同根，j 为从 0 开始计的首个不同读数下标，则 j = length(pₘ) − q + Mₘ，且短侧读数加 H 等于长侧读数加 L。短侧严格较小。
4. [SpineSeamBarrier.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSeamBarrier.lean) 对每个上述固定拒绝点，在 m ≥ k 的某对相邻访问中找到这次分歧。共同读出的尾段是 v 的前缀，长度为 length(z) + j。由 length(z) + 1 ≥ Mₘ、q < length(p₀)、Mₘ ≥ Mₖ 及左前缀长度单调，得到所列下界。分歧可以早于被拒绝的那一位。
5. [SpineSeamTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSeamTest.lean) 的 `Cut.accepts_prefix` 证明，不超过该界的每段稳定前缀都能接回第 k 个旧位置。`seam_test` 与 `seam_four` 分别用于全域和 [1,4]。界随 k 改变，尚不能推出某个固定位置接受任意长的稳定前缀，也未排除无限轨迹。

## 原轨迹上的首次越界时刻

对有近锚点的临界轨迹，取一次最低访问 l，写 x(l) = p ++ (a :: s) ++ [a+1]，s 中每一项都大于 a。此后每步末项都大于 a。按该步的实际指标 i(l) 取 R = i(l) mod (length(s)+1)，原副本内第 R 项是 y（从 1 开始计），选择为 c = r(l)，所以 a < c ≤ y。删掉这一步留下的全部完整块，从 l+1 开始用相同指标和选择重放。设 q 为近锚点的列号，T(k) 为原机器在时刻 k 的末项。这里使用本次实际余数 R；上节的 Mₖ 用于与稳定尾段比较。

**首次重放失败是第一个满足下列条件的 k > l**：

```text
J = length(p) − q + R
选根为 q，且满足下列两项之一：
    i(k) > J
    i(k) = J 且 r(k) + a > c + T(k)
```

1. [SpineReplayOrigin.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReplayOrigin.lean) 和 [SpineReplayFault.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReplayFault.lean) 从原指令取出实际副本。原副本被选中的 y 与新副本相同位置的 c−1 是首个不同数字。把当前末项先降低一再比较，所得词随时间按前缀增长，故 k = l+1 和已经经历多次最低访问的情形都保留这对数字。
2. [SpineProbeAnchor.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineProbeAnchor.lean) 的 `NearAnchor.controls` 允许后方再次写入 a。跨标记的根值为 a−2，第一差分为 1，直接在第 1 行结束。[SpineReplayDigit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReplayDigit.lean) 与 [SpineReplayExact.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReplayExact.lean) 得到首个不同读数下标 J（从 0 开始计），短侧上限加 a 等于 c + T(k)，长侧上限加 a 等于 y + 1 + T(k)。在 J 处两侧之差恰为 y−c+1。
3. [SpineReplayLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReplayLimit.lean)、[SpineReplayPass.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReplayPass.lean) 和 [SpineReplayFirst.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReplayFirst.lean) 将单步比较用于整个成功重放区间。选回 q 时，读过 J 就必须把不同的数字写进前缀；恰停在 J 时，两侧仍可选择同一个较小数字。首次失败之前不可能满足越界条件，而失败步本身必满足它。判断时只需要原轨迹，不必执行第二台机器。
4. [SpineReplayChain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReplayChain.lean) 的 `Cut.passage_law` 将所有连续最低访问放在同一个时钟上。共同根 q 是最初近锚点的位置。下次访问的左前缀至少增加 length(s)+1，而 1 ≤ R ≤ length(s)，故各次 J 严格递增。较大的 J 一旦越界，较小的 J 已经越界，所以首次失败时刻不递减。若两次在同一步首次失败，较早那次的 J 必严格小于该步读取长度。
5. [SpineReplayTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineReplayTest.lean) 的 `Cut.nearest_passage` 把这个顺序、整块平移、无界回落和固定拒绝放到同一条链上。`replay_test` 与 `replay_four` 分别接入全域和 [1,4]。目前仍允许一次长读取跨过多个旧下标，也没有排除反复更长的读取；这些必要条件尚不推出终止。

## 标记 3 的对角线回填与重放顺序

设最低访问时刻为 l，x(l) = p ++ [3] ++ s ++ [4]，s 每项都大于 3，以后每步末项都大于 3。令 R = i(l) mod (length(s)+1)，y 为 s 的第 R 项（从 1 开始），c = r(l)。删去本步留下的完整块，重放至首次失败 k。此时根必为第 0 列，提取一次对角线，在第 0 行结束。令 D短、D长 分别为短词、原词的读数，则首个不同读数满足

```text
J = length(p) + R
D长(J) − D短(J) ≥ y − c + 1 ≥ 1。
```

这里不要求先给出扫描缺值。缺值为 2 且反复固定 3 时，上述形状由连续最低访问链提供。

1. [SpineLiftZero.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftZero.lean) 和 [SpineLiftCell.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftCell.lean)：记当前输入词末列下标为 n、末列高度为 H。原末列的列顶值是 2，提取后的上边界按原列顶值循环。所有底层父链都到达第 0 列，所以第一副本内部以及第二副本首列都增加 H 行。
2. [SpineLiftRows.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftRows.lean) 和 [SpineLiftSum.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftSum.lean)：记 A(i,r) 为回填后第 n+i 列、第 r 行的值。A(i,H) 在 i < n 时等于原输入第 i 项，A(n,H) 等于原末项减一。对 0 < i ≤ n 和 r < H，若 P(i) 是原底层父列，则 A(i,r) = A(i,r+1) + A(P(i),r)。读数 D(i) 等于 A(i,0)。选父仍使用原末项，减一只作用于还原的读数。
3. [SpineLiftHead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftHead.lean)、[SpineLiftOrder.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftOrder.lean) 和 [SpineLiftChange.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftChange.lean)：插入整块不改变 H 和各行的 A(0,r)。在同一前缀之后，较大数字选到的父列沿底层父链回溯必经过较小数字的父列。逐行累加不会缩小两侧差距。[SpineLiftCompare.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftCompare.lean) 因而把第一个不同位置和差值下界传递到实际读数，包含短侧恰好读到第二副本首列的情形。
4. [SpineLiftFault.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftFault.lean)、[SpineLiftBefore.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftBefore.lean) 和 [SpineLiftPass.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftPass.lean)：原词在对应位置保留 y，短词在降低末项后保留 c−1。若读过 J 就不能成功重放；恰停在 J 时还需比较实际选择与短侧的当前上限。这里没有把此前直接在第 1 行结束时的差值等式套用到提取分支。
5. [SpineLiftChain.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftChain.lean) 的 `Cut.lift_chain` 给出所有连续访问的 J 严格递增、首次失败时刻不递减。`Cut.nearest_ordered` 统一处理缺值 a ≥ 2 且反复固定 a+1 的情形。[SpineLiftTest.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftTest.lean) 的 `lift_pass_test`、`lift_pass_four` 分别用于全域和 [1,4]。顺序条件仍允许同一步越过多个下标，尚未排除无限回返、移动超界或末项趋于无穷。

## 同一步可以使任意有限多个重放首次失败

[SpineBatchSeries.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBatchSeries.lean) 的 `Batch.unbounded` 从 [1,4] 出发。对任意 n，存在 n+1 次连续的最低访问，余数逐次加一，选值都至少为 7，各自删去一个完整块后的重放在同一步首次失败。这里的递增只涉及指定的有限段。

写 B(z,y) = [3] ++ z ++ [y]。一次访问的词为 p ++ B(z,y) ++ [4]。取 R = length(z)+1，7 ≤ c ≤ y。先执行 (R,c)，保留完整的 B(z,y)，在其后接上 B(z,c)。若 c ≥ 9，再执行 (1,c−1)、(1,4)，新尾段为 z ++ [c−1,c−2]，所以新余数可取 R+1，新选择可取 c−2。用 [1,4] 的几何读数使初始 y ≥ 2n+7，依次选 2n+7, 2n+5, …, 7。每次选择后，前面的完整块都可以删掉一个，余下指令和逐步后缀不变。其依据是 [SpineBatch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBatch.lean) 的全读数下界 D(i) ≥ T−1 和 [SpineBatchRun.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBatchRun.lean) 的 `play`。

最后选 7 后执行 (1,5)，得到同一长词 W。在最后一个 3 之后，各项至少为 5。由 [1,3,5] 插入前面的块和中间的高位，长短两侧都选根 0、提取一次、在第 0 行结束。[SpineBatchCross.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBatchCross.lean) 的 `crossing` 证明，执行 (length(W),4) 时，每种删除的首个分歧仍在 J = length(p)+R，差至少 y−c+1。下一轮的 J 比本轮大 R+2。因而单靠余数递增和选值下界，不能给一次读取越过的旧位置数设统一有限上限。

## 低末项迫使改变位置回退

[SpineBacktrack.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBacktrack.lean) 处理假设存在的无限临界轨迹。最低标记为 a，尾段位置从 1 开始计。若第 k 次尾段的第 j 位是 a+1，则某个 l ≥ k 满足 Rₗ < j。否则前 j−1 位永久不变，稳定尾序列的第 j 位至少是 a+2，与尾段严格字典序下降矛盾。这里必须严格早于 j，只改变第 j 位也不够。

若 tₖ < h < tₖ₊₁ 且 h 时的末项是 a+2，令 Δ = length(x(h)) − length(x(tₖ+1))。从本次选择到 h 之间增加的 Δ 列会进入下一尾段，随后末项降低为 a+1，恰在第 Rₖ+Δ 位。因此 `Cut.low_backtrack` 给出

```text
存在 l > k，Rₗ < Rₖ + Δ。
```

特别地，上述有限构造最后一次选择 7 后立即执行 (1,5)，此时 a = 3，Δ = 1。由 `Cut.unit_backtrack`，任何临界回返延续都必须有 Rₗ ≤ Rₖ。因此这个末次访问不能是永久替换。有限构造没有回答一次读取能否同时使任意多次永久替换的重放失败；Δ ≥ 2 时上式仍允许后续余数都严格大于 Rₖ。

## 相邻永久替换的位置差无界

设存在一条无限临界回返链，最低标记为 a。访问时刻记为 tₖ，左前缀记为 pₖ，副本内改变位置为 Rₖ。若 Rₖ 严格小于以后所有余数，称 k 为永久替换。称 m、l 相邻，是指两者都是永久替换且中间没有其他永久替换；允许有任意多次临时改变。

**任给 B，存在 m ≥ B 及其下一次永久替换 l，使 Rₗ > Rₘ+B。** 这个差由 m 后、下一次实际最低访问之前的某条原生指令见证。记该指令时刻为 h，长短两侧首次分歧的读数下标为 J，Δ(h) = length(x(h)) − length(x(tₘ+1))，则

```text
tₘ < h < tₘ₊₁，   B < J ≤ i(h)，   Rₘ + Δ(h) + J ≤ Rₗ。
```

1. [SpineConsecutive.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineConsecutive.lean) 证明 Rₗ 是 m 之后所有余数的最小值。第 l 次访问在 Rₗ 之前的前缀，从第 m+1 次访问起就已保留。把某次永久替换后的稳定数字加回一，得到该次真实选择 c，称所得前缀为加一前缀。
2. 固定一次足够晚的永久替换 k。它自己的加一前缀在 pₖ ++ [a] 后面合法，且不超过原来可及的尾段。这个旧位置最终进入标准词间隙，因而拒绝所有足够晚的加一前缀：每一个都不超过对应的实际尾段，却严格大于下一尾段。[SpineLastChoice.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLastChoice.lean) 取最后被接受的永久替换 m 和下一次 l。
3. [SpineChoiceStart.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineChoiceStart.lean) 从 tₘ+1 开始，把 pₘ₊₁ 缩短到 pₖ。第 m+1 次尾段中若有长度达到 Rₗ 的前缀可接回 pₖ，那么它在 Rₗ 的数字至少为第 l 次的选择，降低到该选择就会接受被拒绝的加一前缀。因此成功接回的长度严格小于 Rₗ。
4. [SpineChoiceClock.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineChoiceClock.lean) 把首次失败定位在 tₘ 与 tₘ₊₁ 之间。分歧前的共同读段连同先前保留部分共 Rₘ−1+Δ(h)+J 项，全部进入稳定尾序列。[SpineRecordGap.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRecordGap.lean) 证明根在首次访问的左前缀内，故 J 至少为 pₖ 长度减去根下标。让 k 足够晚就得到所需的 B。

低末项回退定理还给出：该区间中凡遇到末项 a+2 的时刻 t，都有 Δ(t) > Rₗ−Rₘ。因此直到 h（含 h）末项都严格大于 a+2。这里证明的是间距无界，并没有证明所有间距趋于无穷。

## 标记 3 排除移动超界

[SpineRecordThree.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRecordThree.lean) 给出精确位置。对每个旧永久替换 k，按上节取 m、l、h。即使删除的是从 pₖ 到 pₘ₊₁ 的整段历史，仍有 J = length(pₖ)+Rₖ。选根 0、提取一次、在第 0 行结束。删去的第一个块保留第 k 次的旧值 y，短词同处已经固定为 cₖ−1，两侧读数差至少为 y−cₖ+1。

此时输入首位以外的列都至少为 3。每个 3 的底层父列都是第 0 列，所以逐行求和时所有 3 都得到相同的增量。对于大于 3 的列，父链也会到 0，增量至少同样大。[SpineLiftReturn.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiftReturn.lean) 证明，在第一副本内，源段 [3] ++ s ++ [3] 若内部各项都大于 3，就读成 [b] ++ t ++ [b]，其中 length(t) = length(s)，且内部各项都大于 b。无需假设整段统一平移。

[SpineThreeExcursion.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineThreeExcursion.lean) 的 `Cut.three_excursion` 将任意旧尾段连同两端的 3 放入足够晚的 pₖ。其回填结果在 J 之前，因而在稳定尾序列中任意靠后都能找到上述等高回返。旧尾段长度无界，固定的非原样复制读数流却不允许这样的回返：只要内部长度达到一个副本宽度，就会经过一个严格小于以后所有读数的块首。原样复制已由非周期性排除。

故标记 3 时每个旧前缀都有固定拒绝点。`Cut.nearest_barriers` 将此结论与已有的非初始近锚点结果合并，覆盖缺值 A ≥ 2 且反复固定 A+1 的情况。各前缀的拒绝点仍可不同；尚未排除这些固定拒绝点并存、最低标记离缺值更远或末项趋于无穷。

## 任意标记的等高回返与固定拒绝点

把上节标记 3 的结论推广到任意最低标记 a。只要求搜索根 q 严格在旧块左端之前，且旧块连同右端都在输入末列之前。第一副本中有

```text
[a] ++ s ++ [a]  →  [b] ++ t ++ [b]，  length(t) = length(s)，  t 中每项 > b。
```

这里 s 中每项都大于 a。b 可以依赖整次读取，提取次数和终层行号都不受限制。

1. 两个端点向左找更小项时，右端跳过整个内部和等高的左端，所以端点同值、同父地址。[SpineSiblings.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSiblings.lean) 证明这一关系逐行保持：有父时两列减去同一值，无父时下一行都为零。取对角线时，零高度列无父；正高度列从最高有效行走第一步即合流。因此再次提取仍能用同一论证。
2. [SpineSiblingRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSiblingRead.lean) 证明第一副本中端点的整列、拉伸结果和上层返回值相同，逐层回填便得到相等的底层读数。内部各列则沿严格向左的父链回到左端。[SpineSiblingEdge.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSiblingEdge.lean) 证明这些父边在第一副本中保留且沿边严格升高。[SpineClosedRead.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineClosedRead.lean) 给出整段结论。
3. 对任意旧尾段，取足够晚的永久替换，使其左前缀完整包含这段和两端标记。首次分歧的根在旧块之前，分歧在旧块之后，故上述回返完整进入稳定尾序列，且出现位置可以任意靠后。若稳定尾序列由同一个非原样复制的词不断读出，取内部长度至少一个副本宽度的回返。内部必遇到一个严格小于所有后续读数的块首，它既大于左端又小于同值的右端，矛盾。原样复制与非周期性矛盾。见 [SpineClosedExcursion.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineClosedExcursion.lean)。

[SpineFixedBarrier.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFixedBarrier.lean) 的 `Cut.drift_or_barriers` 因而只留下两种可能：末项趋于无穷，或有最低回返链且每个旧位置都存在固定拒绝点。具体地，设稳定尾序列以 vₖ ++ [yₖ] 开头，pₖ ++ [a] ++ vₖ 仍标准，而此处可接的下一项都小于 yₖ。令 Mₖ 为从第 k 次访问起的最小余数，则

```text
length(vₖ) ≥ length(pₖ) − length(p₀) + Mₖ，   length(pₖ) − length(p₀) ≥ k。
```

固定的是同一旧位置对稳定尾序列的首次拒绝。换到新位置时，这个拒绝可以越来越晚；上式甚至要求它如此。排除移动超界还没有排除无限回返。

## 共同前缀计入两次，有限情形的界是紧的

先看标记 3 的两次原生读取。把词的末项去掉以后，新读出的前三项如下：

```text
[1,3,5]       → [1,3]       ++ [4,7,11]
[1,3,9,3,5]   → [1,3,9,3]   ++ [4,7,16]
```

因此候选尾词 [4,7,16] 在插入完整旧块 [3,9] 后合法，在原位置不合法，原位置第三项上限为 11。这两个位置与种子直接相连：[1,4] 选 (2,4) 到 [1,3,9,4]，再选 (1,5) 到长词。第一个选择也可以改成 (1,5) 直接到短词。

**有限区间上的双向等价。** 考察第 k 次和第 l 次最低访问，k ≤ l。记 B = length(pₖ) − length(p₀)。候选尾词 v 的每一项都大于 a，v 按字典序不超过第 l 次实际尾段，且与第 k 次尾段共享前 e 项。则

```text
length(v) ≤ B + 2(e+1)  ⇒  Standard(pₖ ++ [a] ++ v) ↔ Standard(pₗ ++ [a] ++ v)。
```

[SpineSynchronized.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSynchronized.lean) 的 `TailChain.transfer_twice_iff` 允许任意多次中间访问。每个中间尾段也共享这 e 项。对相邻位置，若 v 是原尾段前缀，两边都能接；否则从第一次降低处开始比较，取满上限就同时继续读，取小就同时重启。若有一边先拒绝，必先遇到同一次读取的两个不同上限。

为什么是两次？重启前已经保留至少 e 项。假设根 q 在插入点之前，第一次不同的读数下标为 J。旧块与短词在标记和随后 e 项上仍相同，故 J ≥ length(p) − q + e + 1。根还在这 B 项历史之前，所以 J ≥ B + e + 2。加上重启前保留的 e 项，就有至少 B + 2(e+1) 项相同，下一项才可能分开。

[SpineSourcePrefix.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSourcePrefix.lean) 和 [SpineSourceWindow.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSourceWindow.lean) 同时使用两种地址对应：末列随插入平移，共同源前缀按原下标比较。前缀内的差分列、对角线祖先和拉伸判定逐层相同。回填时，指向根左边的父引用不动，指向根及右边的父引用按副本宽度平移，两个宽度之差恰为插入长度。这个推导对任意提取深度和终层行号成立。

**对无限临界轨迹的约束。** [SpineSourceDigit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSourceDigit.lean) 的 `IntervalFault.source_bound` 把永久替换的下界加强为 J ≥ length(pₖ) − q + Rₖ。结合上文的时间定位，Rₗ ≥ Rₘ + Δ(h) + length(pₖ) − q + Rₖ。对固定拒绝点，[SpineSourceBarrier.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSourceBarrier.lean) 的 `Cut.double_minimum` 给出 length(vₖ) ≥ B + 2Mₖ。若下一次实际尾段已经无法接回第 k 个位置，则从 tₖ+1 到 tₖ₊₁ 新增长度严格大于 B + Rₖ + 1。

**有限界不能统一再加一。** [SpineSharp.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSharp.lean) 的 `Batch.sharp_window` 对任意 e 从 [1,4] 构造例子。取 z 为从 9 开始的连续 e 个 3 的幂，y 为下一个幂。旧块为 [3] ++ z ++ [y]，新读数的源词以 [3] ++ z ++ [5] 收尾。两边都保留 z，再读出 4；在长度 2(e+1)+1 处，已有长侧合法、短侧非法的候选。这里 B = 0，击中单次插入的界。候选含有 4，即 a+1，而无限临界链的稳定尾序列不能含 a+1。故这个例子不能证明稳定拒绝点的界也是紧的。

## 避开低值的精确回返与重复重启

禁用 a+1 并不能延长上节的有限保证。标记 a = 3 时，取真实选择 7，以下是 e = 0 的一组：

```text
[1,4]  →(2,4)  [1,3,9,4]  →(1,7)  [1,3,9,3,7]  →(3,4)  [1,3,9,3,6,12,27,4]
短侧 [1,3,7]     的前三个新读数：6,12,24
长侧 [1,3,9,3,7] 的前三个新读数：6,12,27
```

两次访问的末项都是 4，新尾段 [6,12,27] 中没有 4 或 5。删除 [3,9] 后，前两项仍可接回，第三项已经超过短侧上限。

[SpineSeven.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSeven.lean) 和 [SpineSevenReturn.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSevenReturn.lean) 的构造对任意共同长度 e 成立。旧块仍为 [3] ++ z ++ [y]，其中 z 从 9 起取连续 e 个 3 的幂，y 是下一项。第一次访问选 (e+1,7)，第二步选 (e+3,4)，回到同一标记。新尾段为

```text
z ++ [6] ++ t ++ [c]，  length(t) = e+1，  t 中每项 ≥ 12，  c ≥ 9。
```

两次访问之间只用一次非复制读取。去掉 c 可以接回，保留 c 就不能接回。新尾段长度恰为 2(e+1)+1。这里恢复的是完整的原生指令与标准性；没有假定这些有限选择能成为永久替换。

**相同高度不能直接重复。** 设稳定尾序列中较早已有一个 b，稍后又有一个 b，把后者加一重启时，搜索根严格早于标记 a。则两个 b 之间必有一项 y 满足 a+1 < y < b。否则从较早的 b 起找最后一次 b，后面的各项都严格大于 b。末项 b+1 使该段只能原样复制；比较一次复制的输出长度，根恰在最后一次 b，矛盾。这个证明只需搜索输入合法，见 [SpineRestartDescent.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRestartDescent.lean)。

[SpineRestartHeight.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRestartHeight.lean) 的 `Cut.restart_heights` 固定一个根、提取深度与终层行号。在这组参数下，要么能够同时把重启位置、后续高段长度、重启高度推到任意大，要么某个固定 b 在任意靠后的位置开始任意长的高段，并且某个固定 y 满足 a+1 < y < b，在稳定尾序列中反复出现。特别地，标记 3 时，若再次跨过标记把 7 降到 6，中间必须出现 5。尚不能断言这些 5 也能跨过标记重启，因此没有得到自然数上的无限严格下降。

## 稳定尾序列内部的下降与实际复制

若稳定尾序列中有一个数字反复出现，取其中最小的 y。有限多个更小的数字都只出现有限次，因此从某个位置 c 起，所有项都至少为 y。略去一段有限前缀，按 y 的每一次出现分块：

```text
… y S₀ y S₁ y S₂ y S₃ …，   每个 Sⱼ 的所有项都严格大于 y。
```

**这些实际分块按字典序不增，而且有无限严格下降子列。** 若反复发生的跨标记重启高度为 b，则可取 a+1 < y < b。标记 3、重启高度 6 时，必有 y = 5。这里的下降是分块之间的比较，不要求分块本身是以 1 起首的标准词。

1. 给定第二个 y 的位置 J，取最后一次满足 Rₖ ≤ J 的访问 k。余数趋于无穷保证足够靠后的 J 都能这样选。此时 Rₖ 严格小于以后所有余数；访问 k+1 的尾段已经和稳定尾序列共享前 J 项，后续稳定前缀按字典序不超过该次尾段。见 [SpineLastTouch.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLastTouch.lean)。
2. 从 tₖ+1 到 tₖ₊₁ 找到首次写入该 y 的指令。其写入段以末项减一开始，其余项不小于这个首项。由于当前段位于 c 以后，首项只能是 y。若选中的 y 位于该段内部，同值只能来自原样复制；若它是首项，前一个 y 和夹在中间的高段已经构成原样复制的条件。见 [SpineMarkerOrigin.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineMarkerOrigin.lean) 和 [SpineMarkerClock.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineMarkerClock.lean)。
3. 一条指令可以复制多次。每个新 y 都在副本开头，其前一个完整高段正是被复制的段。把下一次访问的标准前缀放在这条指令的某个有限展开之下，再消去已读副本，得到 Sⱼ₊₁ ≤ Sⱼ。若新高段严格延长了旧高段，延长处首项会大于下一副本的 y，违反上界。见 [SpineMarkerOrder.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineMarkerOrder.lean)。
4. 若此后各块都相同，稳定尾序列就最终周期，与任意靠后的任意长上升段矛盾。[SpineInnerDescent.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineInnerDescent.lean) 的 `Cut.inner_descent` 因而能提取严格下降子列。

[SpineInnerCopy.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineInnerCopy.lean) 还在原临界轨迹上定位了任意靠后的实际状态。其形式为 q ++ [a] ++ p ++ [y] ++ s ++ [y+1]，其中 p ++ [y] ++ s ++ [y] 是稳定前缀，s 全部大于 y。搜索根恰在下标 length(q)+1+length(p)，即前一个 y，严格位于外层标记 a 之后。反复出现的低点确实对应原生重启，但这些重启不能越过外层标记。

## 哪些低点是原轨迹上的指令起点

固定一个稳定前缀 u ++ [b]，位置 J = length(u)+1 从 1 起数。把第 J 项提高一，放在第 m 次访问的历史中，记作

```text
Hₘ(J) = pₘ ++ [a] ++ u ++ [b+1]。
```

取最后一次满足 Rₖ ≤ J 的访问 k。只要曾有一次这样的访问，余数趋于无穷就保证 k 存在。[SpineRaisedPosition.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRaisedPosition.lean) 的 `Cut.raised_position` 证明：

| 历史 | Hₘ(J) 的性质 |
| --- | --- |
| m ≤ k | 若标准，则可及。 |
| m = k+1 | 标准当且仅当它恰好等于某个 x(h)，其中 tₖ < h < tₖ₊₁；此时它是临界态。 |
| m ≥ k+2 | 不标准。 |

第一行来自第 k 次替换造成的严格下降。旧尾段与稳定尾段不可能共享到 J，所以把稳定前缀的最后一项加一，仍不超过旧尾段。第二行用到一条原生性质：一次读取的第一项是末项减一，第二项起每一项都是该前缀的最大合法延伸。若能加一，这一项就必是某次读取的第一项，加一恰好恢复它的源状态。第三行中，前 J 项已经进入上次访问的完整尾段；在下一份副本里，这 J 项都位于新标记之后，不能加一。一次指令生成多份副本时结论相同。见 [SpineRaised.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRaised.lean)。

**相邻高段严格下降时，指定的低点必是指令起点。** 在稳定尾序列中看连续三个 y：

```text
… y Sⱼ y Sⱼ₊₁ y，   Sⱼ₊₁ < Sⱼ。
```

取第三个 y 的位置 J。足够靠后时，写入它的指令从稳定下界 y 生效之后开始。若它在指令内部，写入只能是原样复制，且第三个 y 前面紧邻的两个完整高段必相等。这与严格下降矛盾。因此原临界轨迹经过的就是 Hₖ₊₁(J)，不是同一副本中更早的某个低点。见 [SpineChangedMarker.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineChangedMarker.lean)。

**从这个低点能走到哪里。** 设 l 是 k 之后下一次永久替换，故 Rₖ ≤ J < Rₗ。[SpineDropRoutes.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDropRoutes.lean) 的 `Cut.drop_routes` 对所有足够靠后的相邻严格下降给出

```text
Hₖ₊₁(J)  →⁺  Hₖ₊₁(Rₗ)       每步输出的末项都 > y，终点可及；
             Hₗ₊₁(Rₗ)  =  x(tₗ+1) 为临界态，Hₗ₊₁(J) 不标准。
```

这里 Rₗ 处的稳定数字是实际选择 r(tₗ) 减一。[SpineBranchTo.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineBranchTo.lean) 和 [SpineRecordRoute.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineRecordRoute.lean) 先从 x(tₖ+1) 沿原轨迹走到某一步，只在最后一步改用较短读取或同长度下的较小选择，到达旧历史的可及终点。

从指定的内层低点出发，[SpineFollow.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineFollow.lean) 给出固定历史中的路径判据：从 P ++ [b+1] 到 P ++ [b] ++ s ++ [d]，若源为节点、y > 1、s 中各项至少为 y、d > y，则存在每步输出末项都大于 y 的非空原生路径，当且仅当目标标准。构造时遇到等于上限的项就继续读；遇到严格低于上限的项 e，就先选 e+1，下一步首项恰好写入 e。[SpineInnerRoute.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineInnerRoute.lean) 将此判据用于上述两个位置。

因此跨历史直接拼接有两个障碍：留在旧历史，终点已可及；把整个片段移到新历史，起点已不标准。改变左侧历史本身没有被证明是内层原生步。这里得到的是任意晚的有限路径及其限制，尚未排除假想的无限临界轨迹。

## 相同高段、首次分歧与第二层稳定尾序列

在上节的假设下，可以把严格下降与指令起点的关系加强为**充要条件**。这里始终在该位置最后一次被改写所对应的历史中判断。对足够靠后的连续三个低点：

```text
… y Sⱼ y Sⱼ₊₁ y
Sⱼ₊₁ < Sⱼ  ⇔  第三个 y 是一条指令写入的第一项。
Sⱼ₊₁ = Sⱼ  ⇒  第二个 y 和第三个 y 由同一条指令写入。
```

**共同前缀不能从中间断开。** 先取写入第二个 y 的实际指令。即使这个 y 本身落在某次复制的内部，该指令继续展开也会给出 Sⱼ 和下一个 y。若其中一段前缀已经稳定，实际读取就必须覆盖它。否则，下一状态至多等于提前停止处再读一项的结果，后续已定部分严格小于该状态，达不到稳定前缀。由于各次外层访问的尾段按字典序下降，一旦完整出现了这个稳定前缀，以后也不能丢掉它。相等时，这个结论一直覆盖到第三个 y；把这个 y 加一会超过读取上限。见 [SpineMarkerStream.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineMarkerStream.lean)、[SpineCopyRun.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCopyRun.lean) 和 [SpineMarkerExact.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineMarkerExact.lean)。

**首次分歧只有两种去向。** 设前一个高段以 u ++ [d] 开头，后一个高段连同末尾 y 以 u ++ [e] 开头，e < d。若高段提前结束，e 就是 y。记新 e 的位置为 D，第二个 y 的最后改写为 k，下一次永久替换为 l。原指令写完第二个 y 和 u 时，因 e+1 ≤ d，可以选择 e+1。共同前缀不能断开，故 D ≤ Rₗ。

1. D < Rₗ：原轨迹下一状态就是这一位置加一后的词。若继续多读一项，e 就不可能低于上限。
2. D = Rₗ：原指令可以改用较短读取或同长度下的较小选择，到达旧历史里的可及词。第 l 次永久替换实际选择的恰是 e+1，换到第 l+1 次历史后，得到临界态 x(tₗ+1)。

[SpineForceNext.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineForceNext.lean) 和 [SpineDeparture.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineDeparture.lean) 对指定的首次分歧证明了上述结论；没有限制中间临时改写的次数。

**内层极限也跳过紧邻的后继。** 记外层访问尾段的稳定极限为 T₁。若其中有反复出现的数字，取反复出现的最小值 y，按 y 切出的高段 Sⱼ 最终不增，且有无限严格下降子列。该子列的任意固定长度前缀最终稳定，由不增性，夹在其间的高段也共享此前缀。因此得到第二层无限序列 T₂。对每个有限稳定前缀 w，都有

```text
T₁ 的每项 ≥ a+2，   y ≥ a+2，   T₂ 的每项 ≥ y+2 ≥ a+4。
```

理由是删除旧历史而回放失败时，在原轨迹上有任意靠后的真实指令，其搜索根越过外层标记 a。保留实际历史和该指令加一前缀的标准性，才能利用刚证明的共同前缀性质。这样的指令不能在 y 上开始，否则只能从上个 y 原样复制；也不能在紧接 y 的共同前缀 w 内开始，否则它要把复制内部的读数加一。它只能在 w 之后开始。此时若 w 中有 y+1，最近的 y 和这个 y+1 就阻止根向左越过外层标记，矛盾。见 [SpineLiveCross.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLiveCross.lean)、[SpineCrossLocation.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineCrossLocation.lean) 和 [SpineInnerGap.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineInnerGap.lean) 的 `Cut.second_limit`。

例如 a = 3、y = 5 时，第二层稳定尾序列的每一项都至少为 7。结论不要求每个有限高段处处避开 6，也没有把第二层稳定尾序列认作新的临界轨迹。

## 任意有限层的原生写入与连续分层

给定一次最低回返，令 T 表示它的各次尾段，用稳定前缀描述极限。如果某个数字反复出现，就按反复出现的最小值 b 切出高段 S₀、S₁、……。下文证明这一步可以重复：每层都有任意长的稳定前缀；只要这一层还有反复出现的数字，就能构造下一层。证明中使用的指令全部来自同一条原临界轨迹 x。

**需要传下去的证据。** [SpineWriter.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWriter.lean) 的 `Writer` 对稳定前缀 v 的最后一项记录历史 f、原指令时刻 h 和上界时刻 l > h：

- f ++ v 的最后一项在 h 之前尚未写入，执行 h 后已经写入。指令可以只写入 v 的末段。
- 对本层的每个稳定前缀 w，都有 f ++ w ≤ x(l) 去掉末项后的词。
- 用 A 记录本层的指令起点，位置从 1 起算。h 的起点在 A 中，它写入的稳定部分内部没有另一个起点。

`WrittenLimit` 要求：对任意 c，所有足够长的稳定前缀都能这样定位，且对应的写入从前 c 项之后开始。在最外层，[SpineWriterBase.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWriterBase.lean) 取目标位置最后一次被改到的访问，从紧接着的真实区间选 h，以上次改写后的下一次最低访问作 l。

**如何传到内层。** 固定内层一个足够长的稳定前缀 v，找它首次完整出现的高段 Sⱼ₊₁。由于各段不增，首次出现的位置唯一。前一段 Sⱼ 没有此前缀，但可以要求两段已共享任意指定长度的开头。

1. 写入 v 末列的指令不能从分隔两段的 b 或更早处开始。否则它在写入 b 之后，只能沿 Sⱼ 原样复制；v 又不超过 Sⱼ，就只能是 Sⱼ 的前缀，矛盾。
2. 它也不能从两段仍相同的部分开始，因为写入分隔标记的指令已经覆盖了那一段。这两条分别见 [SpineWriterStart.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWriterStart.lean) 和 [SpineWriterCopy.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWriterCopy.lean)。
3. 把 Sⱼ₊₁ 之前的部分计入 f，保留原来的 h 和 l。所有内层稳定前缀都不超过 Sⱼ₊₁，所以上界仍成立。对于指令内部的后续位置，用首次出现的唯一性排除从别的高段引入起点。见 [SpineWriterShift.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWriterShift.lean) 与 [SpineWriterInherit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWriterInherit.lean)。

**下一层为什么仍然无限。** 高段不增由原样复制上界给出。如果各段最终相等，每个足够靠后的位置都在前一段的复制范围内，连结束标记也包括在内。但任意长的稳定前缀和 `WrittenLimit` 一起要求存在任意靠后的新起点。因此各段有无限严格下降子列，子列的任意固定长度前缀最终稳定，不增性又把它传给中间各段。这里先用外层证据证明内层前缀存在，再传递写入证据，避免循环。见 [SpineWriterDrops.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineWriterDrops.lean) 和 [SpineSubLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineSubLimit.lean)。

**可排除的情形。** 在任何有限层，给定起始位置 c、高度 B、长度 L，都存在一个稳定前缀 p ++ v，使 length(p) ≥ c、length(v) = L，且 v 的每一项都大于 B。若数字趋于无穷，这直接成立；否则每深入一层，下界至少提高 1，取到足够高的整段，再逐层放回上一层的实际高段。于是每层都不可能最终有界，也不可能在每个固定长度的窗口里都保留一个小于等于 B 的数字。见 [SpineNativeLimit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineNativeLimit.lean) 的 `NativeLimit.high_run`。

[SpineLimitTower.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/SpineLimitTower.lean) 的 `Cut.layer_alternatives` 给出剩余可能：原轨迹末项趋于无穷；或发生最低回返，此后某个有限层的稳定数字趋于无穷；若没有这样的有限层，就有一条连续的无限分层链，各层反复出现的最低值严格递增。这里只把一般层的增量证明到至少 1；前两层的额外间隔来自跨标记指令，不能直接推广。严格递增的自然数列本身不构成矛盾。

## 1-Y 全域的条件结论

[Limit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/One/Limit.lean) 的 `seed_test` 证明全域终止等价于每个种子 `[1,n+2]` 对展开关系可及。`termination_iff` 证明全域终止等价于标准词字典序良基。两个等价式不提供所有种子的可及性证明。

以下公式的参数 `wf : program.Terminates` 仍待构造。令 ρ 为该参数给出的 VM 最小排名，则：

```text
ρ([1,2,4]) = ε₀                                 rank_threshold
ρ([1,3]) = sup_n ρ([1,2,4,…,2ⁿ]) = |0-Y|         powers_cofinal、First.rank_three
|0-Y| < |1-Y|                                    First.strict
|1-Y| = sup_n ρ([1,n+2])                         limit_eq
```

若全域终止，令 L = |1-Y|，则 `Prime.fixed` 给出 **ω ^ L = L**。映射 x ↦ T(S(x)) 把严格前段保序嵌入单块词，因此 ρ(T(S(x))) ≥ ω ^ ρ(x)。对共终的种子排名取上确界得到 ω ^ L ≤ L，反向由指数函数的严格单调性得到。由 L > H 和固定点的严格编号，`Prime.next_epsilon` 得到 ε_{ξ+1} ≤ L。进一步，`Band.exact_rank` 已经给出一个排名恰为 ε_(ξ+ω) 的标准词，所以 L 严格大于它。`Cascade.lower_bound` 结合 ε 数编号的严格单调性得到 **ε_(ξ+ω+1) ≤ L**。`Ribbon.lower_bound` 用排名为 ε_(ξ+ε₀) 的端点进一步得到 **ε_(ξ+ε₀+1) ≤ L**。`Stride.lower_bound` 再由第二个端点得到 ε_(ξ+H·ω+1) ≤ L。`StridePower.lower_bound` 由第三个端点给出 ε_(ξ+H^ω+1) ≤ L。`Nest.lower_bound` 利用 C 本身为 ε 函数的不动点，进一步得到 ε_(C+1) ≤ L。`Zeta.lower_bound` 再把下界提高到 ε_(Dω+1) ≤ L。`Scope.lower_bound` 用偶数尾词的上确界给出 **ε_(K+1) ≤ L**。`Slope.lower_bound` 将下界提高到 **ε_(J+1) ≤ L**。`Track.lower_bound` 由二次尾词的排名进一步得到 **ε_(M+1) ≤ L**。`Fan.lower_bound` 利用任意多个 8 的分支将下界提高到 **ε_(N+1) ≤ L**。这些下界仍要求全域终止，也不能唯一确定 L。

`seed_lower` 给出的 ε₀ + ω 是由所选子序得到的较弱下界。`isLimit` 在同一前提下排除零和后继序数。不能在缺少 `wf` 时用这些公式代替全域良基性证明。

## 提升与有限层覆盖

[Lift.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Lift.lean) 考察平坦生成域加上一列额外的词：`[1,2,4]`、`[1,2,4,8]`、……。`flat_lt` 证明每个平坦词都在这些词之前，`reflects` 证明显示为数列前后比较一致，`segment_type` 得到这个子序的序型 ε₀ + ω。它和 `Zero.epsilon_cut` 的差异可用于检查误把提升规则写成原样复制的问题。

`One.routes` 已为本地 1-Y 机器证明 `Lift.Routes` 的三个字段：

- `lift`：对每个 n，`[1,3]` 取指标 n 得到从 1 到 2ⁿ 的二次幂数列。
- `stairs`：对每个 n，`[1,2,4]` 取指标 n 得到 `stair (n+1)`。
- `flat`：每个平坦标准词的复制步骤都可在 1-Y 中执行。

`reachable` 由此给出所有入选词的生成证明。`lower` 还要求从 `[1,3]` 出发的生成域按字典序良序，才可推出该入口的排名至少为 ε₀ + ω。这里没有假定入选词穷尽严格前段。

[Limit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Limit.lean) 的 `Exhaustion` 允许各有限层使用不同表示。每层必须良序，映射必须保持并反映比较，而且像中任意点之前的所有点都要在像中。最后要证明每个全域状态都来自某层。`wellFounded` 由这些条件推出全域良基；`terminates` 还要求每条指令下降；若全域关系是良序，`limit` 得出全域序型等于各层序型的上确界。层序型严格递增时，`isLimit` 进一步排除零和后继序数。

`Zero.slices` 给出了多行读数域上的完整实例。1-Y 的全域良序、n-Y 的分层指令、ω-Y 的行标与补齐还没有对应的完整实例。有限层之间仅有保序映射不足以推得 ω-Y 的极限。
