# 用 GoogologyVM 证明矩阵良序

导入 `GoogologyProofs.BM4`。本节所有声明位于 `Googology.BM4`，可从[复验指南](checks.md)运行。证明使用 Lean 与 Mathlib 的通用序数、集合和关系库。矩阵指令、生成域、下降见证、比较和赋值都在本包内定义。

## 状态和指令

[列带](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Tape.lean)用 `List Column` 储存矩阵。列号和行号从零起。列的 `height` 是有效父链接数，`parent k` 是第 k 行的直接父列地址。高度以外的字段不参与读取。第 k 行的数值是沿该行父链走到根的步数；无链接时读作 0。看 [digit 和 matrix](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Digits.lean)。

`seed h` 的第一列没有父链接，第二列有 h 条指向首列的链接。记它为 S(h)。例如 S(3) 读作 (000)(111)。空带没有出边，非空带的指令参数是任意自然数 i：

1. 设末列为 n。若它没有父链接，直接删掉末列。
2. 否则取最高有效行 k 和父列 j，块长 w = n − j。保留 n 之前的列，在 n 放置新的块头。对低于 k 的行，块头取末列的链接；其余行继承 j 的链接。
3. 复制 j 之后至 n 的列。指向 j 之前的地址不动，其他地址加 w。保留搬移后的末列供下一轮使用。这个内部操作称作 `grow`。
4. 执行 i 次 `grow` 后删除末列，得到一次 `expand`。因此 i = 0 总是删除末列。内部复制不是独立的下降指令。

`Generated` 只接纳从某个 S(h) 出发经零次或多次指令到达的状态。`vm.Step y x` 表示从 x 到 y 的一步，`vm.Steps y x` 表示非空路径。状态合法性允许零步，严格比较不允许零步。

## 为什么终止

[Room.lean](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Room.lean)为每列分配严格递增的序数标记。有效父链接也要满足同一行的 `link` 关系。该关系按右端序数和行号依次递归。若行 k 从较大标记 b 指向较小标记 a，则 b 以下的任意有限观测可以移到 a 以下，固定原来小于 a 的参数，保留顺序、内部链接和低于 k 的边界链接。

`Room.start` 构造一对可供所有有限高度种子使用的标记。每一轮只记录有界常数和自然数上的关系表，为可实现的表选取一个见证，再取严格高于这些见证的新界。迭代可数次后，任何有限组待固定参数都会被某一轮覆盖。这个构造使用经典选择，不能当作可执行的序数求值器。

`insert_marked` 把末列前的旧观测移到父列标记以下，让新块头使用原父列的标记，后续副本沿用对应原列的标记。搬移后的末列仍持有旧末列标记。对 i 归纳，删除它后，剩余标记全部严格小于原末列标记。这就是 `smaller` 的结论。由序数归纳得到 `accessible`，再用种子可达性得到 `terminates`。证明允许每步选择不同的 i。

## 为什么可比

[Rows.lean](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Rows.lean) 的 `grow_prefix` 证明相邻复制次数的输出具有前缀关系。由 `prefix_run`，反复选择指标 0 可以截取任意前缀。因此同一状态的两个直接分支总有一个能到达另一个。对可达性证明归纳，将两个后继路径放回同一个分支比较。任意两个生成状态可选共同的较高种子，故 `comparable` 给出三歧性。

`earlier_step` 另证数字字典序严格下降。若没有新增副本，结果是严格前缀；否则第一处变化在旧末列位置，低行不变，活动行的值减一。利用传递性和可比性，`digit_order` 得到数字比较与非空路径双向等价。`matrix_injective` 证明给定足够的行数后，不同的生成状态不能读成同一矩阵。此处没有假定任意矩形数组的字典序良基。

## 行数与排名

记 ρ(x) 为 VM 的最小排名，β(h) 为至多 h 行的生成矩阵的序型，D(h,n) 为 S(h+1) 取指标 n 的结果。[Height.lean](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Height.lean) 的 `below_seed_iff` 证明上述高度条件恰好刻画 S(h+1) 的严格前段。`diagonal_shape` 和 `diagonal_digit` 证明 D(h,n) 有 n+1 列，其中第 i 列的 h 个数都是 i。删除底部全零行与补零到指定位数给出相同的数值信息。

```text
ρ(x) = typein(vm.Steps, x)
β(h) = ρ(S(h+1)) = sup_n ρ(D(h,n))
β(h) < β(h+1)
sup_h β(h) = type(vm.Steps)
```

`rank_exact` 通过 VM 的覆盖定理识别最小排名。[Cuts.lean](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Cuts.lean) 的 `increasing` 证明对角排名严格递增，故 `limit` 可以从一般排名公式中去掉后继运算。[Bottom.lean](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Bottom.lean) 证明 h > 0 时，末行各数均小于 n 的 h 行子域恰好是 D(h,n) 的严格前段，序型为 `Cuts.boundary h n`。注意 `fragment` 的首参数是末行下标 h−1。

| 行数 | VM 已证明的结果 |
| --- | --- |
| 零行 | β(0) = ω，每步删除一列 |
| 一行 | β(1) = ε₀ |
| 两行 | β(2) = ρ((000)(111))，严格大于 ε₀ |
| 三行 | β(3) = ρ((0000)(1111))，是全部第三分量有界片段的严格上确界 |

`Cuts.point_digits` 核对从 S(4) 依次执行 2、1、1、0 得到 P = (000)(111)(220)。`Cuts.strata` 证明 β(2) < ρ(P) < ρ(D(3,2)) < β(3) < β(4)。给第三分量设置任何统一有限上限，都会漏掉完整三行的一部分。

[一行证明](../../projects/googology.lean/proofs/GoogologyProofs/BM4/OneRow.lean) 把列带区间读成森林。空森林取 0，前缀值为 a、末树子森林值为 b 时，整片森林取 a + ω^b。末尾无父链接时删除一列，值减少 1。末尾是叶子调用时，展开得到 a + ω^b · (i+1)，其上确界为 a + ω^(b+1)。嵌套时利用加法和 ω 幂对右参数的连续性。由 `reads_iff_rank`，这个值等于实际 VM 排名。D(1,n) 给出 n+1 层的有限 ω 幂塔，取上确界得到 `rowType_one`。

## 补行模拟与加法吸收

[Padding.lean](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Padding.lean) 的 `Pads.simulate_keep` 证明：若目标列带的后缀覆盖源列带，保留有效行及其平移地址，则源的一步可由目标的一条非空路径模拟。模拟结束后，目标原来除末列以外的前缀仍完整保留。

[Absorption.lean](../../projects/googology.lean/proofs/GoogologyProofs/BM4/Absorption.lean) 的 `MarkedDomain.padded_add` 使用这个前缀。若带标记的 Z 以前缀 X 开始，从 X 的长度处起补行覆盖 Y，那么 ρ(X) + ρ(Y) ≤ ρ(Z)。按 Y 的可及性归纳：当 Y 的排名为零，用前缀路径；否则每一步都可在 Z 中模拟并保留 X，再用排名递推。

取 X = D(h,i)，Y = D(h,j)，Z = D(h,i+1+j)，得到 `Cuts.append_bound`。对 j 取上确界，并用任意 α < β(h) 都小于某个对角阵排名，`Cuts.absorb` 证明 α + β(h) = β(h)。特别地，β(h) + β(h+1) = β(h+1)。这里使用序数加法，加数顺序不可交换。

## 证明范围

父列是此处的原生输入表示。若接入从任意数值数组重新搜索父列的实现，还需证明搜索得到相同的父列以及每步复制相容。矩阵读取单射本身不能替代这项证明。

[二阶算术比较](z2.md)已证明 β(0) = ω，并构造了序型为 ω 的可证表示。二、三行的种子排名和片段公式仍是 VM 内部的刻画。要证明整体等式，还需证明每个可证表示嵌入矩阵 VM，且每个固定行数的完整初始段都能嵌入某个可证表示。
