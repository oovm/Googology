# 复验记录与计算规模

[返回专题归档](README.md)

下列结果来自结项前的运行。复验按需选择；上界证明、枚举估计和下界数据各有自己的检查方式。

## 下界与六维方向判定

[Jerome Barkley 的公开构造](https://www.nbi.dk/~barkley/graham/)给出十二维反例。归档的[压缩矩阵](data/det.c3wrc4.12.gz)是其 [det.c3wrc4.12.gz 原文件](https://www.nbi.dk/~barkley/graham/det.c3wrc4.12.gz)，作者与论文信息见 [BarkleyData 和 Barkley2008](references.bib)。

| SHA-256 对象 | 摘要 |
| --- | --- |
| gzip 原文件 | `711675696a232d9ede644aa01354c4c842de1fe42644a2fbdd10a6b5289aecea` |
| 解压矩阵 | `08777d6c5a165a0770601d4ac9ff2140c8be64a677d81ee2e532a150c7688b0f` |

在本目录使用 Python 3.12。矩阵检查需要 NumPy，方向和网格检查需要 python-sat 1.9.dev28。[verify-cube.py](verify-cube.py) 先核验解压后的摘要、对称性、颜色和对角线，再按最小顶点枚举。

```text
python verify-cube.py coloring data/det.c3wrc4.12.gz
rectangles: 267904000 monochromatic: 0

python verify-cube.py directions
variables: 364 clauses: 3542
cadical195 UNSAT
glucose4 UNSAT
```

第二项只检查六维平行线段同色的情形，不能单独用来排除任意六维染色。

## 不对称网格与投影

[verify-grid.py](verify-grid.py) 的命令见[八层稿附录 C](graham-cube-asymmetric-grid.md)。六维“九项与一项”条件给出 516 个变量、4,622 条矩形子句。把匹配削弱到“一项与一项”，脚本中的反例在 4,816 个矩形上没有单色矩形。

五维枚举中，CaDiCaL 1.9.5 与 Glucose 4 得到同样的 67 组前缀及每组的两项投影计数。还原后共有 6,341,952 张表。加权估计的[复算脚本](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/check_profiles.py)给出两个总量 49,790,505,600 和 7,977,044,589,888；[按类明细](Conditional109.md)解释为何仍需投影覆盖性证明。

## Lean 证明与审计

在 [proofs](../../projects/googology.lean/proofs/) 中使用锁定的 Lean 和 mathlib，准备步骤见 [Lean 指南](../lean/README.md)。按表中说明分别构建和运行审计。提交号对应证明归档时的源码。

| 主题 | 构建与说明 | 审计入口 |
| --- | --- | --- |
| 对称性（5060154） | [阈值与证书来源](symmetry.md) | [GrahamCubeAudit.lean](../../projects/googology.lean/proofs/Examples/GrahamCubeAudit.lean) |
| 一般上界（defe787） | [八段归结复验](Eight.md) | [GrahamEightAudit.lean](../../projects/googology.lean/proofs/Examples/GrahamEightAudit.lean)，24 项 |
| 条件估计（0103651） | [假设与权重](Conditional109.md) | [GrahamConditionalAudit.lean](../../projects/googology.lean/proofs/Examples/GrahamConditionalAudit.lean)，5 项 |

一般上界的三支共用 724,319 条派生子句和 21,404,878 次二元归结。审计只允许 `propext`、`Classical.choice` 和 `Quot.sound`。检查公理依赖不会消去定理签名里的假设。

## 停止时的规模评估

十三维有 8,192 个顶点、33,550,336 条无向边和 1,615,810,560 个共面四点组。一份染色按位存约 4 MiB，直接逐个遍历则有 $2^{33\,550\,336}$ 份。这个计数只说明朴素枚举的代价，不是其他算法的运行时间下界。

按一个坐标分为两层，每层有 267,904,000 个矩形，另有 1,080,002,560 个跨层矩形。固定两份合法的层内染色后，某个跨层矩形的两条层内边若异色，它一定安全；若同色，只需禁止其余四条边同时取该色。固定两层只检验这一对构造，不能排除其他配对。这里没有给出十三维反例或不可能性证明。
