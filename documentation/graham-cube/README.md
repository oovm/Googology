# 葛立恒数的原问题：超立方体染色

**2026-12-31 结项归档。** 项目停止投入，精确值仍未知。这里保存研究稿、形式化证明入口和复验数据，不作为后续任务清单。仓库中的结果不代表已经同行评议或认定为公开纪录。

把 $Q_n=\{0,1\}^n$ 的每对不同顶点相连，给每条线段染红或蓝。要保证存在四个互异共面的顶点，使六条线段（包括两条对角线）全部同色，最少需要多少维？记此最小维数为 $N_*$。

葛立恒数是这个问题的历史上界。原证明要让同一次选择对余下坐标的所有补全都有效，于是把整张颜色表当成一种新颜色，一轮给出的维数又决定下一轮表的大小。这个机制解释了上界为什么巨大，不能用来推测实际答案。原论文与 Gardner 介绍的数有不同的递推，详见[九层切片稿第 1 节](graham-cube-matching-slices.md)。

## 结项时能确认什么

| 结论 | 证据和适用范围 |
| --- | --- |
| $N_*\ge 13$ | Barkley 的[十二维染色](data/det.c3wrc4.12.gz)避开全部 267,904,000 个矩形。[独立检查](verification.md)属于有限计算，未在本项目形式化。 |
| $N_*\le B(191)<2\uparrow\uparrow8$ | [四次切片与不对称网格](graham-cube-asymmetric-grid.md)；[Lean 主定理](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Eight.lean)对任意无向二染色成立，无对称性或投影枚举前提。 |
| $B(111)$ | [八层稿附录 B](graham-cube-asymmetric-grid.md)的较紧估计，依赖五维投影穷举，未获完整 Lean 认证。 |
| $B(109)$ | [加权计数](Conditional109.md)的[条件定理](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Conditional109.lean)仍有显式前提 `ProfileBounds`。两种求解器一致不等于已证明此前提。 |
| 对称性阈值 $10,10,7$ | [三类对称性](symmetry.md)分别是三个互不相交的坐标对换各自保色、所有坐标置换保色、三个指定坐标分别取补保色。只在各自限制下精确。 |

从 $b=L$ 开始，依次取 $k=3,2,1,0$，每次把 $b$ 换成 $b+1+(3^k4^b-2^b)/2$，四次后得到 $B(L)$。191、111、109 表示四次切片后保留的坐标数，不是原题的维数上界。三种估计都没有给出七层上界。

## 资料与复验

- [九层切片稿](graham-cube-matching-slices.md)和[八层网格稿](graham-cube-asymmetric-grid.md)保留两种论证，引用见[文献与数据出处](references.bib)。
- [复验记录](verification.md)列出原始数据校验值、环境、命令、检查结果和停止时的计算规模。[对称性](symmetry.md)、[一般上界](Eight.md)和[条件估计](Conditional109.md)分别说明证书格式和数学依赖。
- [Lean 工程](../../projects/googology.lean/proofs/)保留可编译源码、证书及重建工具。大型证明按需复验，不需要为了阅读归档而运行求解器或重建证明。
