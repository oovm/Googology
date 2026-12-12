# Y 数列的生成域与极限

在证明包中导入 `GoogologyProofs.Y.Lift`，下列名称相对于 `Googology.Y`。从 [GoogologyVM](../../projects/googology.lean/Googology/VM.lean) 的角度，先规定允许的种子和指令，再问可达数列的字典序型。若只要求首项为 1、各项为正，则有无限下降链 `[1,2] > [1,1,2] > …`，见 [Sequence.lean](../../projects/googology.lean/Googology/Ordinal/Sequence.lean)。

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

读数单射只保证生成状态中的原像唯一。要得到完整 0-Y 的定理，还要证明从裸数列逐层求差、沿上一层祖先链重建的父列恰好是原链接，并验证每个指标的展开相容。把这个上确界标定为二阶算术的证明论序数，还需要在独立定义的推导关系上证明上下界。

## 提升与有限层覆盖

[Lift.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Lift.lean) 考察平坦生成域加上一列额外的词：`[1,2,4]`、`[1,2,4,8]`、……。`flat_lt` 证明每个平坦词都在这些词之前，`reflects` 证明显示为数列前后比较一致，`segment_type` 得到这个子序的序型 ε₀ + ω。它和 `Zero.epsilon_cut` 的差异可用于检查误把提升规则写成原样复制的问题。

将这个下界用于一台具体机器 M，需要构造 `Lift.Routes M` 的三个字段：

- `lift`：对每个 n，`[1,3]` 取指标 n 得到从 1 到 2ⁿ 的二次幂数列。
- `stairs`：对每个 n，`[1,2,4]` 取指标 n 得到 `stair (n+1)`。
- `flat`：每个平坦标准词的复制步骤都可在 M 中执行。

`reachable` 由此给出所有入选词的生成证明。`lower` 还要求从 `[1,3]` 出发的生成域按字典序良序，才可推出该入口的排名至少为 ε₀ + ω。这里没有假定入选词穷尽严格前段。

[Limit.lean](../../projects/googology.lean/proofs/GoogologyProofs/Y/Limit.lean) 的 `Exhaustion` 允许各有限层使用不同表示。每层必须良序，映射必须保持并反映比较，而且像中任意点之前的所有点都要在像中。最后要证明每个全域状态都来自某层。`wellFounded` 由这些条件推出全域良基；`terminates` 还要求每条指令下降；若全域关系是良序，`limit` 得出全域序型等于各层序型的上确界。层序型严格递增时，`isLimit` 进一步排除零和后继序数。

`Zero.slices` 给出了多行读数域上的完整实例。1-Y 的稀疏行和提升、n-Y 的分层指令、ω-Y 的行标与补齐还没有对应的完整实例。有限层之间仅有保序映射不足以推得 ω-Y 的极限。
