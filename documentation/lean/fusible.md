# 燃烧数与递归间距

**对数伪燃烧函数专题：** [从 $f(2)$ 的上下界到 $f(3)>G_{64}$ 的详细证明](../fusible/logarithmic-fusible-bounds-and-graham.md)与[箭头数分界](../fusible/arrow-threshold.md)。专题的 $f$ 是延迟 $1/2$ 的对数函数 `Googology.Fusible.LogBounds.f`。下文概览沿用基础库的命名：`Googology.Fusible.f` 是延迟 1 的间距函数。两者的整数值不可混用。

专题独立入口为 [LogBounds](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds.lean)，使用 [LogBoundsAudit](../../projects/googology.lean/proofs/Examples/LogBoundsAudit.lean) 复验。

[Lean 入口](../../projects/googology.lean/proofs/GoogologyProofs/Fusible.lean)使用命名空间 `Googology.Fusible`。在 `projects/googology.lean/proofs` 内单独复验：

```sh
lake build GoogologyProofs.Fusible
lake env lean Examples/FusibleAudit.lean
```

审计逐个检查主定理的传递公理依赖，只接受 `propext`、`Classical.choice`、`Quot.sound`。实数上的存在性证明使用实数完备性；它既不是 PA 内的终止证明，也不是浮点求值程序。

## 同一个输入，三种计算

[three_way](../../projects/googology.lean/proofs/GoogologyProofs/Fusible.lean) 比较 $x=33/16$。原递归给出 $1/2048$，即跳到 $8450/4096$。真正的严格后继是 $8449/4096$，距离只有 $1/4096$。Xu 修正递归在这个输入给出的结果也为 $1/4096$。

- [Separation](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Separation.lean) 构造 $19/16 \sim 3969/2048$，证明候选合法。它同时核对 $f(0), f(1/2), f(1), f(2)$ 与 $p(0), p(1/2), p(1)$。
- [Intervals](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Intervals.lean) 排除更近候选。表内单位为 $1/4096$，表的第一行表示开区间 $(8448,8449)$。对表示树归纳，假设融合结果落在 $(l,r)$，则两子树取值 $a\le b$ 都不超过 $l$。从 $B=l$ 开始，给定 $b\le B$，利用 $2l<a+b+4096$ 与已排除区间得到 $a$ 的下界；再利用 $a+b+4096<2r$ 收紧 $B$。当 $B+2048\le l$ 时矛盾。Lean 内核检查全部 77 行；只要求证书端点在格上，子树取值是任意实数。同一表另证 $\Delta(2)=1/1024$。
- [Meek](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Meek.lean) 按 Xu 式 (3) 定义有理输入的有限求值关系。分母取左查询的**后继**，向上取整的对数取左查询的**距离**。第二次查询在本例从 $2$ 变成 $31/16$。有界程序成功必有证明树；有证明树则所有足够大的深度预算都成功。预算耗尽只返回 `none`。未证明此修正递归全域终止，也未假设修正间距处处等于真间距。

## 伪燃烧函数在整数 3、4、5、6 处的值

这里的 $f$ 是负数上取 $-x$、非负数上满足 $f(x)=f(x-f(x-1))/2$ 的原递归。以下整数式来自所给《燃烧函数在整数4和5处的估计》§2–3 的二进区间方法。证明直接从实数递归出发，未假设文章中的数值估计。

[Dyadic](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Dyadic.lean) 令 $T_0$ 为叶，$T_{k+1}=[T_k,T_k]$。记 $L,R$ 为取左、右半段，$D$ 为连续取左半段直到叶所用的步数。右移保持序数秩，非叶左移严格降低秩。[Profiles](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Profiles.lean) 在整段上证明左右半段的函数关系，得到 $f(n)=2^{-D(T_{n+1})}$。

[Jumps](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Jumps.lean) 定义 $J_{\varnothing}(n)=n$。对非叶 $X$，$J_X(0)=0$，且

$$J_X(i+1)=J_X(i)+1+J_{LR^iX}(D(R^{i+1}X)).$$

递归按序数秩与步数的字典序下降。关键恒等式是 $D(R^n[X,Y])+n=D([X,Y])+J_X(n)$，因此右移产生的深度差与 $Y$ 无关。[InitialValues](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/InitialValues.lean) 把 $J_{T_2}(10)$ 压缩为十轮自然数递推，由内核求得 $A=D(T_4)=1541023937$。

[IntegerValues](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/IntegerValues.lean) 的四条等式如下。$M,N,P$ 均是只含有限树和自然数运算的精确表达式；没有把巨大整数展开为十进制。

| 定理 | 指数 | 函数值 |
| --- | --- | --- |
| `f_three` | $A=1541023937$ | $2^{-A}$ |
| `f_four` | $M=A+1+J_{T_3}(A)$ | $2^{-M}$ |
| `f_five` | $N=M+1+J_{T_4}(M)$ | $2^{-N}$ |
| `f_six` | $P=N+1+J_{T_5}(N)$ | $2^{-P}$ |

令 $E(x)=2^x$，记 $E^{\circ h}(a)$ 为从 $a$ 出发迭代 $h$ 次，$2\uparrow\uparrow h=E^{\circ h}(1)$。[Growth](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Growth.lean) 证明右移时尾部权重至少乘以当前深度。[TowerLower](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/TowerLower.lean) 由此推出

$$M>E^{\circ2}(A),\qquad N>E^{\circ3}(M),\qquad P>E^{\circ4}(N).$$

特别地，$1/f(5)>2\uparrow\uparrow10$、$1/f(6)>2\uparrow\uparrow14$。这两个下界比使用精确前项的递推界弱，未标定快速增长层次。

[Charge](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Charge.lean) 和 [Budget](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Budget.lean) 用已累计的跳步控制下一轮初始权重，再按链长归纳。[TowerUpper](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/TowerUpper.lean) 取 $B=2^{31}$，证明 $M\le 2^{B^{(B+B^2+1)B+3}}$。结合下界得到两条可直接使用的定理：

- `f_four_tops`：$E^{\circ4}(30)<1/f(4)<E^{\circ4}(98)$。
- `f_four_bracket`：$2\uparrow\uparrow7<1/f(4)<2\uparrow\uparrow8$。

## 一般定理

[Numbers](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Numbers.lean) 的 `Rep x h` 表示 $x$ 有一棵高为 $h$ 的合法表示树。每一步严格要求 $|a-b|<1$。证明 `numbers.IsWF` 后取严格后继，距离记为 `gap`。[Height](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Height.lean) 的 `height_gap` 同时给出最大高度 $h$ 的存在性及 $\Delta(x)=2^{-(h+1)}$。关键是从后继的任一高度 $k$ 向下扰动，结合格点间距与原数向上的合法扰动，推出 $k=h+1$。

[Recursion](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Recursion.lean) 把 $G(x)=rG(x-G(x-a))$ 的两次调用都记进有限求值树，负数返回 $-x$。任意 $a,r>0$ 下，求值存在、唯一且为正。有限树在右邻域保持同样的分支，输出局部形如 $y-kt$。若存在失败输入，取失败集下确界，两次递归输入都严格小于此界，因而在下确界处得到一棵有限树，右邻域也成功，矛盾。[Induction](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Induction.lean) 封装了此论证，与真集合良序证明共用。

[Tame](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Tame.lean) 取 $a=1,r=1/2$ 得 $f$，证明 $x+f(x)$ 合法、间隙内后继不变、$0<\Delta(x)\le f(x)$。这里用所有未被跳过的真燃烧数定义 `tame`，证明其严格后继正是 $x+f(x)$，并由上例证 `tame ⊂ numbers`。未另行重建论文的超限区间复制定义。

[Logarithm](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Logarithm.lean) 独立规定对数递归方程，在 $a>0,b>1,c\in\mathbb R$ 下证明唯一解。其解码对应 $r=b^{-c}$。半单位变体满足

$$p(x)=1+p(x-2^{-p(x-1/2)})\quad(x\ge0),\qquad p(x)=1-\log_2 f(2x)\quad(x\in\mathbb R).$$

## 从树高读出极限点

[Closure](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Closure.lean) 证明集合闭合。若一列点火对的极限时差恰为 1，不能直接按严格规则融合；用两次自融合得到同一极限值。闭性与良序性共同保证每个非负输入都落在一个左闭右开的间隙中。

[Successors](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Successors.lean) 和 [Limits](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Limits.lean) 令 $h$ 为最高表示树的高度，$e$ 为使 $2^e x$ 成为整数的最小自然数。对任一真燃烧数 $x$：

- 第 $n$ 次严格后继为 $x+2^{-h}-2^{-(h+n)}$，其最高表示高度为 $h+n$。
- $x$ 能从下方由真燃烧数任意逼近，当且仅当 $e<h$。此时对每个 $j\ge e$，$x-2^{-j}$ 都是真燃烧数。
- 若 $x>0$ 且不是极限点，则前驱为 $x-2^{-e}$，且 $h=e$。零没有前驱。

[Agreement](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Agreement.lean) 独立证明每个有理数 $x<1$ 都有 Xu 修正递归的有限求值树，且 $m(x)=f(x)=\Delta(x)$。当 $0\le x<1$，左端查询的后继为 0，修正后的第二个输入严格为负；在 $[1-2^{-n},1-2^{-(n+1)})$ 上，三者均等于 $1-2^{-(n+1)}-x$。不把这个结论外推到所有输入。

## 加权变体：递归终止与后继距离是两个问题

[Geometry](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Geometry.lean) 的 **IsGap** 要求存在一个固定的实数集合，使每个 $x$ 的严格后继恰好是 $x+D(x)$。对原来的单步长族，$[0,a/2)$ 上 $G(x)=r(a-2x)$，故只有 $r=1/2$ 才满足此条件。

[Weighted](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Weighted.lean) 允许内层步长也乘一个权重。对 $a,k,r>0$，规定负数初值 $D(x)=-x$，其余输入满足

$$D(x)=r D(x-kD(x-a)).$$

任意正参数都存在唯一的有限求值结果。它是严格后继距离的充要条件为 $r(1+k)=1$。必要性来自首段斜率。充分性通过求值树归纳同时证明输出严格小于左查询的值，以及 $0\le t<D(x)$ 时 $D(x+t)=D(x)-t$。

[Points](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Points.lean) 用所有未被跳过的点构成闭且良序的集合。平衡时它等于后继输出的闭包。$a=k=1,r=1/2$ 时它正好是原来的伪燃烧数集合。[Ladder](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Ladder.lean) 给出平衡时 $a$ 之前的全部点：$a(1-r^n)$，$n=0,1,\ldots$；$a$ 本身是极限点。

[WeightedLog](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/WeightedLog.lean) 的负数初值为 $-\log_b(-x)$，$b>1$。在 $x\ge0$ 时，

$$Q(x)=c+Q(x-k b^{-Q(x-a)}).$$

解唯一，解码 $D(x)=b^{-Q(x)}$ 是严格后继距离当且仅当 $c=\log_b(1+k)$。取 $a=1,k=2,b=3,c=1$，点列从 $0,2/3,8/9,26/27$ 开始，且 $Q(1-3^{-n})=n+1-\log_3 2$。

[Burn](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Burn.lean) 独立定义有限点火树。左、右点火时刻为 $u,v$，燃尽时刻 $z$ 必须满足 $u,v<z$ 和 $k(z-u)+(z-v)=ka$。平衡时每个递归后继都有合法点火树。$a=k=1$ 时有限点火树生成真燃烧数全集。一般参数下未把所有点火结果等同于递归后继的闭包，也未给出精确序型。

参考：[Erickson、Nivasch、Xu，§2、§4、§6、§7](https://arxiv.org/abs/2003.14342v9)；[Xu，式 (3)](https://arxiv.org/abs/1202.5614)。序型精确等于 $\varepsilon_0$和 PA 不可证明性均不在这些定理中。
