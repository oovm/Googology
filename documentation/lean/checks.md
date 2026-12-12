# 复验本地证明

从 `projects/googology.lean` 开始，使用仓库锁定的工具链。先构建核心 VM，再检查序数证明和公理列表：

```sh
lake build
lake env lean examples/Countdown.lean
cd proofs
lake build
lake env lean Examples/Audit.lean
```

[依赖清单](../../projects/googology.lean/proofs/lakefile.toml)只直接引入本地核心包和 Mathlib。所有矩阵证明随默认目标构建。只检查矩阵时，可在 `proofs` 下运行 `lake build GoogologyProofs.BM4`。

[审计入口](../../projects/googology.lean/proofs/Examples/Audit.lean)逐条输出声明的公理依赖。检查退出码和输出名称，允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。出现 `sorryAx`、其他公理或缺少目标声明时，不能把该项计入证明结果。

| 修改的位置 | 需要核对的声明 |
| --- | --- |
| 标记与搬移 | `Room.start`、`smaller`、`terminates` |
| 可达性、比较与数值输出 | `comparable`、`digit_order`、`matrix_injective` |
| 高度与片段 | `below_seed_iff`、`diagonal_shape`、`diagonal_digit`、`Cuts.fragment_iff`、`Cuts.fragment_type` |
| 排名及上确界 | `rank_exact`、`rowType_diagonal`、`Cuts.limit`、`Cuts.strata`、`full_eq_sup` |
| 一行森林 | `OneRow.reads_iff_rank`、`OneRow.diagonal_rank`、`OneRow.rowType_one` |

表中短名相对于 `Googology.BM4`。适用域和证明过程见[矩阵良序](bms.md)，其他记号的检查入口见[定理索引](results.md)。
