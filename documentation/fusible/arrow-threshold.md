# 对数伪燃烧函数的箭头数分界

**摘要。** [整数值与葛立恒数比较](logarithmic-fusible-bounds-and-graham.md)给出了 $G_{64}<f(3)$ 的有限证明。这里用同一递推的树表示回答一个更精确的问题：固定 $H_{\omega^\omega}$ 后，需要多少支箭头，才能从下方越过 $f(3)$？答案是 $f(2)+1$。以下给出定理、关键估计及其推导，全部序数段归纳的形式证明见附录。

## 1. 比较尺度

取 $f(x)=-\log_2(-x)$（$x<0$），$f(x)=1+f(x-2^{-f(x-1/2)})$（$x\geqslant0$）。令 $3\uparrow^0 t=3t$，$3\uparrow^{k+1}t$ 是从 1 起做 $t$ 次 $u\mapsto3\uparrow^k u$。快速增长层级使用

$$
H_0(t)=t+1,\qquad H_{\alpha+1}(t)=H_\alpha^{\circ t}(t),\qquad H_\lambda(t)=H_{\lambda[t]}(t).
$$

极限项按康托标准形拆出最右边一个幂，取

$$
(\beta+\omega^{\gamma+1})[t]=\beta+\omega^\gamma t,\qquad
(\beta+\omega^\lambda)[t]=\beta+\omega^{\lambda[t]}.
$$

特别地 $\omega[t]=t$、$(\omega^\omega)[t]=\omega^t$。因此 $H_{\omega^\omega}(t)=H_{\omega^t}(t)$。这些约定是定理的一部分。证明用树来编码具体的序数项，不假设秩相等的任意两棵树在每个有限输入上有相同读数。

**定理 1（分界）。** 对任意 $k\in\mathbb N$，

$$
\begin{aligned}
H_{\omega^\omega}(3\uparrow^k3)<f(3)&\iff k\leqslant f(2),\\
f(3)<H_{\omega^\omega}(3\uparrow^k3)&\iff f(2)<k.
\end{aligned}
$$

取 $n=f(2)$。这是整数，故

$$
\boxed{H_{\omega^\omega}(3\uparrow^n3)<f(3)<H_{\omega^\omega}(3\uparrow^{n+1}3)}.
$$

分界精确指的是这族离散的比较数，并不意味着已经得到 $f(3)$ 的相对误差估计。若要完全去掉 $f(2)$，直接代入主文定理 1 的整数常数，得到

$$
\begin{aligned}
H_{\omega^\omega}\left(3\uparrow^{2^{2^{28547255357195169207377332000}}}3\right)&<f(3),\\
f(3)&<H_{\omega^\omega}\left(3\uparrow^{2^{2^{37815391048965773622309586144}}}3\right).
\end{aligned}
$$

**定理 2（固定箭头数）。** 仍取 $n=f(2)$。两端还可以保持同一箭头数，只改变右参数：

$$
\begin{aligned}
H_{\omega^\omega}\left(3\uparrow^n\left(2^{2^{n-2}}\right)\right)&<f(3),\\
f(3)&<H_{\omega^\omega}\left(3\uparrow^n\left(3\uparrow^4(n+9)\right)\right).
\end{aligned}
$$

该式上界内仍有一项四箭头运算。定理 1 的两端则分别只出现一次箭头运算。

## 2. 从树到层级的两个比较引理

沿用主文的树 $T_j$、左右操作 $L,R$、深度 $D$、位移 $J$ 和链 $C_i$。令 $d=D(T_5)=f(2)-1$，由主文式 (12)，

$$
D(T_6)=d+1+J_{T_4}(d),\qquad f(3)=D(T_7)+1.
$$

**引理 1（下界判据）。** 对 $1\leqslant s\leqslant 2^{2^d}$，若

$$
2\leqslant z\leqslant H_{d+2}(s)+d+2,
$$

则 $H_{\omega^\omega}(z)<D(T_7)$。

**推导。** 将主文第 5 节的读法换成层级读法。树嵌入允许跳过首项，或同时匹配首项和尾树；叶嵌入任意树。右移保留嵌入。若首项嵌入 $C_i$，可执行 $H_{i+1}$：零阶链时 $H_1(t)=2t\leqslant3t$；后继链按主文式 (23) 展开 $t$ 次。极限项则按基本列下降，代替主文中的对角运算。具体地，若嵌入的是极限项 $U$，在 $LR^{t-1}$ 后保留 $U$ 或至少保留 $U[t]$。对 $U$ 的首项归纳：可跳过的项保留整棵嵌入；后继指数产生 $t$ 份，极限指数递归下降。可靠性仍由主文式 (24) 的末项和树秩下降给出。

在 $J_{T_4}(d)$ 的最后一项中，$LR^{d-1}T_3$ 的首项为 $C_{d+1}$，而 $D(R^dT_4)\geqslant2^{2^d}$。故 $J_{T_4}(d)\geqslant H_{d+2}(s)$。在下一棵树上同样保留最后一项，$LR^{j-1}T_3$ 包含秩为 $\omega^{j+1}$ 的标准项 $[C_{j+1},\varnothing]$，于是 $J_{T_5}(j)\geqslant H_{\omega^{j+1}}(j+1)$，其中 $j\geqslant1$。取 $j=z-1\leqslant D(T_6)$，用 $J_{T_5}$ 的单调性即可。这里并未从较小序数直接推出较小函数值。

**引理 2（上界判据）。** 若 $s\geqslant d$ 且

$$
H_4\!\left(H_{s+2}\left(H_4^{\circ4}(s)\right)\right)\leqslant z,
$$

则 $D(T_7)+16<H_{\omega^\omega}(z)$。

**估计的结构。** 为说明这个上界中 $s+2$ 从何而来，给出序数段归纳的不变量。对首项 $X$、规模 $r$ 和总预算 $T$，要求每个 $U=[X,Y]$ 在 $j\leqslant r$、$8D(U)\leqslant r$ 时都存在整数 $v$ 使

$$
(v+1)r\leqslant T,\qquad Q_U(j)\leqslant w(U)2^v.
$$

将这个要求对 $\rho(X)<\beta$ 及 $16\leqslant r\leqslant s$ 一并量化，称为秩界 $\beta$ 下的估计。它保留了初始权重，故可以按主文式 (18) 合并分支。记 $|X|$ 为树的非叶结点数，$|X|\leqslant D(X)$。

在 $\omega^\omega$ 以下，若一段只含连续的有限后继，就可以成批剥掉形如 $[\varnothing,Y]$ 的首项。此时 $J_{[\varnothing,Y]}(r)=r w([\varnothing,Y])$，并且 $w(Y)\leqslant w([\varnothing,Y])$，后者由主文式 (15) 得到。只要段首预算 $t$ 已控制权重，每剥一项，将预算从 $t$ 放宽到 $t^4$ 就足够，因为

$$
12(t+1)^2+8t^2\leqslant t^4\qquad(t\geqslant16).
$$

剥去 $j\leqslant t$ 项后，$t^{4^j}\leqslant H_2^{\circ3}(t)$。这是因为 $t+2j\leqslant 2^t\leqslant H_2(t)$，所以 $t4^j\leqslant H_2^{\circ2}(t)$。段首权重和段底转入较低秩时各用至多 7 次 $H_2$，整段合计 $7+3+7=17$ 次。两端的 7 次来自同一估计：先用一次扩大输入，再用四次控制有限链，最后两次吸收尾树的指数和多项式因子。

将 $\omega^k$ 段合并成 $\omega^{k+1}$ 段时，若 $\rho(X)<\beta+\omega^{k+1}$，则 $\rho(X)\leqslant\beta+\omega^k|X|$。连同末段，只需 $j=|X|+1$ 段，且 $8j\leqslant s$。于是 $17j\leqslant s+H_3(s)$，足以用两次 $H_3$ 覆盖。下一层 $2j\leqslant s$，一次 $H_4$ 即可。反复使用同一归纳，$k\geqslant3$ 时整段 $\omega^k$ 只需一次 $H_{k+1}$。这些都是充分次数。

现在 $\rho(LR^iT_3)=\omega^{i+2}$。当 $i<d\leqslant s$ 时，最高可能等于 $\omega^{s+1}$，不能用严格小于该秩的估计直接处理。先用一次 $H_4$ 处理等号处的首项，再用 $H_{s+2}$ 处理剩余的段。连同初始深度、位移和最终加总的估计，得到

$$
D(T_6)+16<H_4\bigl(H_{s+2}(H_4^{\circ4}(s))\bigr)\leqslant z.
$$

最后 $\rho(LR^iT_4)=\omega^{\omega^{i+2}}$。对 $i<D(T_6)$，它严格小于 $\omega^{\omega^{z-1}+1}$。展开 $H_{\omega^\omega}(z)$ 的基本列得到某个具体项 $Y$，满足 $\rho(Y)\geqslant\omega^{z-1}+1$ 且 $H_{\omega^\omega}(z)=H_Y^{\circ z}(z)$。在这个秩范围内的加权估计用至多七次 $H_Y$ 覆盖 $D(T_7)+16$，而 $z>16$。完整的秩下降、段底处理和最终加总见附录中的两个上界模块。

## 3. 收回有限层级

本节记 $A_k(t)=3\uparrow^k t$。对 $t\geqslant1$，有

$$
A_k(t)\leqslant H_{k+1}(2t),\qquad H_{k+1}(t)\leqslant A_k(3t).
\tag{A}
$$

对 $k$ 归纳。起点是 $H_1(t)=2t$ 和 $A_0(t)=3t$。有限层级及箭头在正整数输入上均随层数不减，随自变量严格增加，这由迭代定义归纳即得。已有第一式时，$2t\leqslant H_{k+1}(t)$ 保证一次 $A_k$ 可由两次 $H_{k+1}$ 覆盖。从 1 起迭代 $t$ 次，就不超过从 $2t$ 起迭代 $2t$ 次。反向利用 $3t\leqslant A_k(t)$，一次 $H_{k+1}$ 可由两次 $A_k$ 覆盖。从 1 起先做 $t$ 次 $A_k$ 已达到至少 $t$，再做 $2t$ 次即可。

**下侧。** 令 $n=d+1=f(2)$。当 $k\leqslant n$ 时，$A_k(3)\leqslant A_n(3)\leqslant H_{d+2}(6)$。引理 1 取 $s=6$ 即得定理 1 的下侧。若取 $t=2^{2^{n-2}}$，则 $2t\leqslant2^{2^d}$，引理 1 取 $s=2t$，结合式 (A) 即得定理 2 的下侧。

**上侧。** 在引理 2 中选 $s=d$，写 $u=H_4^{\circ4}(d)$。由式 (A)，每次 $H_4$ 可用两次 $A_3$ 覆盖，故 $u\leqslant A_4(d+8)$，进而 $3u+2\leqslant A_4(d+10)$。再用一次式 (A) 和 $d\geqslant4$，得到

$$
\begin{aligned}
H_4(H_{d+2}(u))
&\leqslant A_d^{\circ2}(A_{d+1}(3u))\\
&= A_{d+1}(3u+2)\\
&\leqslant A_{d+1}(A_4(d+10)).
\end{aligned}
$$

引理 2 直接给出定理 2 的上侧。为看出分界，再用 $A_d(3)\geqslant2d+9$，这由 $A_0(3)=9$ 和 $A_{d+1}(3)=A_d(A_d(3))$ 归纳得到。因此

$$
A_4(d+10)\leqslant A_{d+1}(3),\qquad
A_{d+1}(A_4(d+10))\leqslant A_{d+2}(3).
$$

若 $k>n$，就有 $k\geqslant d+2$。在引理 2 中取 $z=A_k(3)$ 即可。两个判据直接在外层输入 $z$ 上使用，没有调用未经证明的超限层级单调性。$\square$

## 4. 另一个不含箭头数参数的界

若只看固定层级的量级，还能得到

$$
H_{\omega^\omega}(2\uparrow\uparrow9)<f(3)<H_{\omega^\omega+1}(2).
$$

下侧用 $D(T_6)>2\uparrow\uparrow9$ 及引理 1 推导中的 $J_{T_5}$ 比较。上侧利用基本列等式

$$
H_{\omega^\omega}(2)=H_{\omega^2}(2)=H_{\omega\cdot2}(2)
=H_{\omega+2}(2)=H_{\omega+1}^{\circ2}(2).
$$

又 $H_{\omega+1}(2)=H_\omega(8)=H_8(8)\geqslant2\uparrow\uparrow8$，足以超过 $f(2)+2$。余下的 $H_\omega$ 迭代中只需六次就能依次控制引理 2 的四次 $H_4$、一次高有限层和最后一次 $H_4$。将 $z=H_{\omega^\omega}(2)$ 代入引理 2 即可。这里后继层在输入 2 上按定义仍是两次复合，这个写法比精确分界短，却放宽了上界。

## 附录 A. 形式命题与证明入口

下列声明位于 [Threshold.lean](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds/Threshold.lean)。其中 $V$ 是标准项 $\omega^\omega$ 的快速增长函数，$\operatorname{ar}(k,t)=3\uparrow^k t$。

```lean
theorem f_threshold (k : ℕ) :
    ((V (ar k 3):ℝ) < f 3 ↔ (k:ℝ) ≤ f 2) ∧ (f 3 < (V (ar k 3):ℝ) ↔ f 2 < (k:ℝ))

theorem fixedArrows {n : ℕ} (hn : (n:ℝ) = f 2) :
    (V (ar n (2^(2^(n-2)))):ℝ) < f 3 ∧ f 3 < (V (ar n (ar 4 (n+9))):ℝ)
```

| 数学步骤 | 形式证明 |
| --- | --- |
| 基本列、秩下降、有限层比较 | [Hierarchy](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds/Hierarchy.lean)：fs、fall、H、Veq、finArg |
| 树嵌入及下侧判据 | [Lower](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds/Lower.lean)：Sub.desc、Job.sound、FiniteJob.sound、low4、low5、loInt |
| 权重相对估计和两次加总 | [Segments](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds/Segments.lean)：Fine、Below、tailCharge、collect、extra、edgeC、finishC、finishB |
| 连续后继段与上侧判据 | [Upper](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds/Upper.lean)：batch、omegaBatch、rise、sharp、upperInt |
| 常数界、固定箭头数、精确分界 | [Threshold](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds/Threshold.lean)：flatBand、plain、fixedArrows、f_adjacent、f_threshold |

## 附录 B. 复验与文献

与[主文附录](logarithmic-fusible-bounds-and-graham.md)共用 Lean 4.36.0 [@Lean4]、Mathlib [@Mathlib] 及[参考文献](references.bib)。在仓库根目录执行：

```sh
cd projects/googology.lean/proofs
lake build GoogologyProofs.Fusible.LogBounds
lake env lean Examples/LogBoundsAudit.lean
```

审计仅允许 `propext`、`Classical.choice`、`Quot.sound`。内核检查的是具体序数项上的递推和自然数不等式，无需求出这些巨大的自然数。
