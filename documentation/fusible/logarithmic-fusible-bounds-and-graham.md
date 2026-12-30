# 对数伪燃烧函数：$f(2)$ 的上下界与 $f(3)>G_{64}$ 的详细证明

**摘要。** 对延迟为 $1/2$ 的对数伪燃烧函数 $f$，证明 $f(0)=2$、$f(1)=11$，并给出 $f(2)$ 的显式上下界。对 $f(2)$ 连取三次以 2 为底的对数，结果在 $94.816588507$ 与 $94.816588519$ 之间。再用有限树直接模拟葛立恒数的迭代，证明 $2\leqslant n\leqslant f(2)$ 时均有 $G_n<f(3)$。后一个证明不需要快速增长层级。整数界、葛立恒数比较和小数区间的核验方法见附录。

## 1. 问题和结论

考虑递推

$$
f(x)=\begin{cases}
-\log_2(-x),&x<0,\\
1+f\!\left(x-2^{-f(x-1/2)}\right),&x\geqslant0.
\end{cases}
\tag{1}
$$

它和燃烧数问题中常见的嵌套递归同源 [@ENX2020]。本文只研究式 (1) 的解，始终用 $f$ 表示这个对数函数。递归产生的间距与全体真燃烧数的严格后继间距是两个不同的对象。

用 $\uparrow^k$ 表示 $k$ 支 Knuth 箭头 [@Knuth1976]。为统一编号，约定 $3\uparrow^0 n=3n$。令

$$
G_0=4,\qquad G_{n+1}=3\uparrow^{G_n}3.
$$

于是 $G_1=3\uparrow\uparrow\uparrow\uparrow3$，$G_{64}$ 就是通常的葛立恒数 [@GrahamNumber]。这里 64 是迭代次数，并非箭头数。

**定理 1（整数界）。** 式 (1) 有唯一实值解。对每个非负整数 $n$，$f(n)$ 都是正整数。前两项为 $2,11$，接着有

$$
\boxed{2^{2^{2^{94}}}<f(2)<2^{2^{2^{95}}}}.
\tag{2}
$$

更精确的整数常数界是

$$
\begin{aligned}
2^{2^{28547255357195169207377332000}}&<f(2),\\
f(2)&<2^{2^{37815391048965773622309586144}}.
\end{aligned}
\tag{3}
$$

**定理 2（$f(3)>G_{64}$）。** 对每个整数 $2\leqslant n\leqslant f(2)$，有 $G_n<f(3)$。特别地，

$$
\boxed{G_{64}<f(3)}.
\tag{4}
$$

**定理 3（实数精化）。** 进一步保留每一级的阶乘倍率，可以把式 (2) 的最顶层指数夹在更短的区间内：

$$
94.816588507<\log_2\log_2\log_2 f(2)<94.816588519.
\tag{5}
$$

第 2 节建立共同的整数模型。只关心葛立恒数比较时，可以从第 2 节直接跳到第 5 节。第 6 节独立推导式 (5)。

## 2. 从区间的二分读出整数值

### 2.1 为什么递推有意义

把 $f$ 的读数换成长度 $\delta(x)=2^{-f(x)}$。这只改变同一点的读数，不改变自变量。式 (1) 等价于

$$
\delta(x)=\begin{cases}
-x,&x<0,\\
\tfrac12\delta\bigl(x-\delta(x-\tfrac12)\bigr),&x\geqslant0.
\end{cases}
\tag{6}
$$

一棵有限求值树的叶是负输入，内部结点按式 (6) 先算内层，再算外层。归纳得有限求值结果为正且唯一。再对求值树归纳：若 $x$ 有有限求值，值为 $y$，则某个右邻域内 $\delta(x+t)=y-ct$，其中 $c>0$。叶上取 $c=1$；若内层斜率为 $-a$，则外层输入增加 $(1+a)t$，只须把邻域缩小到两棵子树都适用即可。

若有不能有限求值的输入，取它们的下确界 $x_0\geqslant0$。先求 $x_0-1/2$，所得为正；第二个输入也严格小于 $x_0$。故 $x_0$ 可有限求值，且其某个右邻域也可，矛盾。取 $-\log_2\delta$ 就得到式 (1) 的解。任一解都必须沿每棵有限求值树给出同一结果，故唯一。

### 2.2 区间树

以 $\varnothing$ 表示叶，$[X,Y]$ 表示有序对。定义

$$
T_0=\varnothing,\qquad T_{j+1}=[T_j,T_j].
$$

树描述区间 $[x,x+h)$ 上的函数形状。叶表示 $\delta(x+t)=h-t$。当 $x\geqslant0$，若 $[x-1/2,x-1/2+h)$ 的树为 $X$，而 $[x-h,x)$ 的树为 $Y$，就用 $[X,Y]$ 标记当前区间。将一段水平、竖直同时缩小一半再平移，保留同一标签。

记 $L,R$ 为取左、右半段。对叶只需 $R\varnothing=\varnothing$，约定 $L\varnothing=\varnothing$ 以补全定义。对非叶有

$$
\begin{aligned}
L[\varnothing,Y]&=Y,\\
L[X,Y]&=[LX,RY] &&(X\ne\varnothing),\\
R[X,Y]&=[RX,L[X,Y]].
\end{aligned}
\tag{7}
$$

第一行是关键。若左查询区间为叶，则 $0\leqslant t<h/2$ 时内层值为 $h-t$，因此

$$
\delta(x+t)=\tfrac12\delta(x-h+2t).
$$

这正是 $Y$ 的缩小副本。第二行对应左查询取左半、相邻区间取右半。第三行中，右半段的前一段恰是刚刚算出的左半段。三条规则在缩小副本上仍成立，因而可按标签构造归纳。

定义秩 $\rho(\varnothing)=0$、$\rho([X,Y])=\rho(Y)+\omega^{\rho(X)}$。由式 (7) 归纳，右移保秩，非叶左移降秩；其中用到 $\alpha<\beta$ 时 $\omega^\alpha+\omega^\beta=\omega^\beta$。所以连续向左必到叶。令 $D(X)$ 为所需步数。每步区间长度减半而左端不动，故左端值为 $h\,2^{-D(X)}$。

起始区间 $[-1/2,0)$ 为叶。此后每次把长度 $1/2$ 的区间向右推进一段，两个来源都是前一段，于是标签按 $T_j$ 演进。每推进两段，整数输入增加一。故

$$
\boxed{f(n)=1+D(T_{2n+1})}\qquad(n\in\mathbb N).
\tag{8}
$$

多出的 $1$ 来自区间宽度 $1/2$。后文只使用树的整数运算，不需要求出任何非整数点的函数值。

### 2.3 一次跳过许多右移

对叶取 $J_{\varnothing}(i)=i$。对非叶 $X$ 取 $J_X(0)=0$，定义

$$
J_X(i+1)=J_X(i)+1+J_{LR^iX}\bigl(D(R^{i+1}X)\bigr).
\tag{9}
$$

右边依次降低步数或降低树秩，所以定义良好。每个 $J_X$ 严格递增且 $J_X(i)\geqslant i$。由递推相减或对 $j$ 归纳可得

$$
J_X(i+j)=J_X(i)+J_{R^iX}(j).
\tag{10}
$$

**引理 1（位移）。** 对任意树 $X,Y$，

$$
\begin{aligned}
D([X,Y])&=D(X)+1+D(R^{D(X)}Y),\\
D(R^i[X,Y])+i&=D([X,Y])+J_X(i).
\end{aligned}
\tag{11}
$$

**证明。** 第一式连续使用式 (7)，直至首项成为叶。第二式对 $\rho(X)$ 归纳。首项为叶时右移不变。否则把第一式用于 $R[X,Y]=[RX,L[X,Y]]$，并将归纳假设用于首项为 $LX$ 的树 $L[X,Y]$，得

$$
D(R[X,Y])-D([X,Y])=J_{LX}(D(RX)).
$$

这里用了 $D([X,Y])=1+D(L[X,Y])$。连续右移时首项依次为 $R^jX$；把等式相加即得式 (9) 和第二式。$\square$

在第一式中令 $X=Y=T_{j+1}$，再用第二式消去位移。对每个 $j\geqslant0$ 都有

$$
D(T_{j+2})=D(T_{j+1})+1+J_{T_j}(D(T_{j+1})).
\tag{12}
$$

这是累积深度的恒等式。它会在两处发挥不同作用：估计上界时控制全部加数，估计下界时允许只留下最后一个加数。

### 2.4 十步算出第一个大常数

令 $C_0=\varnothing$、$C_{d+1}=[\varnothing,C_d]$。有 $RC_d=C_d$、$D(C_d)=d$。代入式 (9) 归纳得

$$
J_{C_d}(i)=i c_d,\qquad c_0=1,\qquad c_{d+1}=1+(d+1)c_d.
\tag{13}
$$

由式 (12)，$D(T_1)=1$、$D(T_2)=3$、$D(T_3)=10$，所以 $f(0)=2$、$f(1)=11$。由 $R^iT_2=[C_1,C_{i+1}]$ 得 $LR^iT_2=C_{i+2}$ 及 $D(R^{i+1}T_2)=i+4$。因此从 0 开始，第 $i$ 步加 $1+(i+4)c_{i+2}$，$i=0,\ldots,9$。十个部分和为

$$
\begin{gathered}
21,\ 102,\ 493,\ 2776,\ 18433,\\
141734,\ 1237745,\ 12088256,\ 130457469,\ 1541023926.
\end{gathered}
$$

再加 $10+1$，得到 $D(T_4)=1541023937$。以下用 $a=1541023937$、$m=a+1$ 这两个普通整数缩短算式。由式 (8)、(12)，

$$
f(2)=a+2+J_{T_3}(a).
\tag{14}
$$

## 3. 如何估计一条很长的链

最后一个加数到底有多大？由式 (7)，$LR^iT_3$ 具有 $[C_{i+2},Y]$ 的形式，尾树 $Y$ 随位置变化。第 $a$ 步的链长已达 $m$。我们需要对**任意尾树**都成立的估计。

### 3.1 权重和累计量

定义

$$
\begin{aligned}
w(\varnothing)&=1,\\
w([X,Y])&=1+J_Y(D([X,Y]))-J_Y(D(X)),\\
Q_X(i)&=w(X)+J_X(i).
\end{aligned}
$$

**引理 2（权重传递）。** 对任意树 $U$ 和非负整数 $i,n$，

$$
J_U(i+n)\geqslant J_U(i)+n w(U).
\tag{15}
$$

若 $U=[X,Y]$，则 $w(R^iU)\leqslant Q_U(i)$。若还有 $X\ne\varnothing$，则

$$
\begin{aligned}
w(LU)&=w(U),\\
w(RU)&\geqslant J_{R^{D(RX)}LU}(D(U))\geqslant w(U)D(U).
\end{aligned}
\tag{16}
$$

**证明。** 式 (10) 给出 $J_Y(j+1)=J_Y(1)+J_{RY}(j)$，代入权重定义即得 $w(LU)=w(U)$。又由式 (11) 及右移不减深度，

$$
D(RU)\geqslant D(RX)+D(U).
$$

将此式代入 $w(RU)$，再用式 (10)，即得式 (16) 的第一个不等式。对树秩归纳，同时证明式 (15)、(16)：把式 (15) 的归纳假设用于较低秩的 $LU$，起点取 $D(RX)$，得到式 (16) 的第二个不等式。于是右移不减权重。另由式 (9) 和权重定义，$J_U(1)\geqslant w(U)$，逐项累加即得式 (15)。当 $X=\varnothing$ 时 $RU=U$ 且 $J_U(n)=nw(U)$；叶的情形直接成立。最后，$i>0$ 时把 $w(R^iU)$ 按定义展开，舍去被减项，利用式 (9) 即得 $w(R^iU)\leqslant Q_U(i)$；$i=0$ 时为等号。$\square$

有两个直接推论。其一是

$$
w(R^iU)\leqslant J_U(i+1).
\tag{17}
$$

其二是：若 $U=[X,Y]$、$X\ne\varnothing$，对 $0\leqslant i<n$ 的每个子项 $Z=LR^iU$ 都有 $Q_Z(D(R^{i+1}U))\leqslant w(Z)2^v$，则

$$
Q_U(n)\leqslant w(U)2^{n(v+1)}.
\tag{18}
$$

事实上 $w(Z)=w(R^iU)\leqslant Q_U(i)$ 且 $w(Z)\geqslant1$，故式 (9) 每一步使累计量最多乘以 $1+2^v\leqslant2^{v+1}$。关键在于下一步的初始权重已经包含在上一步的累计量中。

### 3.2 先保留每一级的倍率

考虑 $U=[C_d,Y]$。式 (11)、(13) 给出精确关系

$$
D(R^iU)=D(U)+i(c_d-1).
\tag{19}
$$

这一步把随轮次变化的深度写成了等差数列。下面的两个估计分别从大链向小链归纳。这里的 $e$ 为非负整数。

**引理 3（上界）。** 选整数 $b_j\geqslant0$ 满足 $1+c_j\leqslant 2^{b_j}$，$1\leqslant j\leqslant d$。若 $D(U),n\leqslant2^e$，则

$$
Q_U(n)\leqslant w(U)2^{2^{u_d(e)}},\qquad
u_d(e)=(d+1)(e+1)+\sum_{j=1}^d j b_j.
\tag{20}
$$

**证明。** $d=0$ 时 $Q_U(n)=(n+1)w(U)\leqslant2^n w(U)$。若 $d>0$，由式 (19)，当前各次右移的深度至多 $2^{e+b_d}$。每个子项的首项为 $C_{d-1}$，其深度和求值输入也至多为这个数。用归纳假设和式 (18)，可取 $v=2^{u_{d-1}(e+b_d)}$。由于

$$
n(v+1)\leqslant 2^{e+1}v,\qquad
u_d(e)=e+1+u_{d-1}(e+b_d),
$$

得到式 (20)。$\square$

**引理 4（下界）。** 固定起始链长 $d_0\geqslant1$。对 $j>d_0$，选非负整数 $b_j$ 满足 $4\cdot2^{b_j}\leqslant c_j$。当 $d\geqslant d_0$ 时，

$$
\begin{aligned}
w(R^{2^{e+1}}U)&\geqslant w(U)2^{2^{l_d(e)}},\\
l_d(e)&=(d-d_0+1)e+\sum_{j=d_0+1}^d(j-d_0)b_j.
\end{aligned}
\tag{21}
$$

**证明。** $d=d_0$ 时每次右移至少使权重翻倍，取前 $2^e$ 步即可。设 $d>d_0$，记 $h=e+b_d$。前 $2^e$ 步只用来增加深度。对 $i\geqslant2^e$，式 (19) 保证

$$
D(R^iU)\geqslant 2^{h+1}+1.
$$

把 $R^iU$ 写成 $[C_d,Y_i]$。式 (16) 右边所用的树是 $L[C_d,Y_i]$ 再右移 $D(RC_d)$ 步，首项仍为 $C_{d-1}$，权重至少为 $w(R^iU)$。在它上面应用归纳假设，走 $2^{h+1}$ 步，再用预留的一步按式 (17) 把权重变成跳步。于是后 $2^e$ 步中，每一步都使权重至少乘以 $2^{2^{l_{d-1}(h)}}$。由 $l_d(e)=e+l_{d-1}(e+b_d)$ 即得所需。$\square$

## 4. 证明 $f(2)$ 的上下界

### 4.1 下界只取最后一个子项

令 $d_0=2^{25}+2$。在 $d_0<j\leqslant m$ 上取 $b_j=25(j-d_0)$。式 (13) 给出 $c_{d_0}\geqslant4$，随后每一级至少乘 $2^{25}$，满足引理 4 的条件。

在式 (14) 中只保留 $J_{T_3}(a)$ 的最后一个子项。它的首项为 $C_m$，输入 $D(R^aT_3)\geqslant D(T_3)=10$。在引理 4 中取 $e=0$，用两步右移，再用式 (17) 消耗一步。输入至少为 3 就足够了。因此

$$
\begin{aligned}
\log_2\log_2 f(2)&>l_m(0)\\
&=25\sum_{j=1}^{1507469504}j^2\\
&=28547255357195169207377332000.
\end{aligned}
$$

### 4.2 上界计入所有子项

令 $B=2^{31}$，有 $a+5\leqslant B$。由式 (13) 归纳，$1+c_j\leqslant B^j$ 对 $1\leqslant j\leqslant m$ 成立。例如由 $c_{j-1}\leqslant B^{j-1}$ 和 $j+2\leqslant B$ 即得。因此引理 3 可取 $b_j=31j$。

若 $0\leqslant i\leqslant a$，则 $D(R^iT_3)\leqslant B^B$。为看清这一点，用第 2.4 节的递推证明 $J_{T_2}(i)\leqslant B^{i+2}$：归纳步中，旧值、常数 1 和新项之和至多为 $(i+6)B^{i+2}$，而 $i<a$ 时 $i+6\leqslant B$。式 (11) 给出 $D(R^iT_3)\leqslant10+B^{i+2}\leqslant B^B$。

首项链长不超过 $m$，子项的深度和输入都不超过 $2^{31B}$。对每个子项应用式 (20)，再用式 (18)，得到

$$
Q_{T_3}(a)\leqslant w(T_3)2^{a(2^u+1)},\qquad
u=(m+1)(31B+1)+31\sum_{j=1}^m j^2.
$$

由权重定义，$w(T_3)=1+J_{T_2}(10)-J_{T_2}(3)\leqslant a$。令 $k=2^{u+32}$，则 $a(2^u+1)\leqslant k$，$a+5\leqslant k<2^k$。所以 $Q_{T_3}(a)\leqslant2^{2k}$。式 (14) 因而给出

$$
f(2)+3<2^{2k+1}\leqslant 2^{2^{u+34}}.
$$

用 $\sum_{j=1}^m j^2=m(m+1)(2m+1)/6$ 算出

$$
u+34=37815391048965773622309586144.
$$

这就证明了式 (3)。两个 29 位整数分别大于 $2^{94}$、小于 $2^{95}$，故式 (2) 也成立。$\square$

## 5. 证明 $f(3)>G_{64}$：一棵树怎样做 64 次葛立恒迭代

现在只需式 (7) 至 (14)。目标是看出 $J_{T_5}(64)$ 的最后一个加数为什么已经能容纳 $G_{64}$。证明的难点是：每做完一次运算，**输出必须能变成下一次的箭头数**。

### 5.1 在树上读一串运算

为写清迭代，暂记 $A_k(t)=3\uparrow^k t$、$g(t)=3\uparrow^t3$。于是 $A_0(t)=3t$，$A_{k+1}(t)=A_k^{\circ t}(1)$，而 $G_n=g^{\circ n}(4)$。例如 $G_2$ 要用 $G_1$ 支箭头。

把 $[X,Y]$ 看成首项 $X$ 后接尾树 $Y$，记

$$
\ell(\varnothing)=0,\qquad \ell([X,Y])=1+\ell(Y).
$$

若树形为 $[X,Y]$ 且 $X\ne\varnothing$，称它**可增长**。这个条件比非叶更强。由式 (7) 归纳可直接核对：

$$
\begin{aligned}
\ell(U)&\leqslant D(U),&\ell(RU)&\geqslant\ell(U),&\ell(LU)&\geqslant\ell(U)-1.
\end{aligned}
$$

若 $U$ 可增长，则 $RU$ 仍可增长，且 $\ell(RU)\geqslant\ell(U)+1$、$\ell(LU)\geqslant\ell(U)$。这是因为右移把原来的左半段插到了新首项之后。

从正整数 $t$ 开始，按下列规则读树 $W$。每次处理一个首项后，继续读尾树；最后必须留下至少两项。

1. 在 $\ell(W)\geqslant2$ 时可以停止，输出当前整数。
2. 可以跳过首项，整数不变。
3. 若首项 $X$ 满足 $\ell(X)\geqslant k$，可以将 $t$ 替换为 $A_k(t)$。
4. 若首项 $X$ 可增长，可以将 $t$ 替换为 $g(t)$。

第 4 条看起来很强，必须证明它确实可以从跳步递推中实现。记 $W\colon t\Rightarrow y$ 表示有一种合法读法输出 $y$。

### 5.2 为什么这些运算没有高估跳步

**引理 5（读法的可靠性）。** 对任意尾树 $Q$，若 $W\colon t\Rightarrow y$ 且 $t\geqslant1$，则

$$
y\leqslant J_{[W,Q]}(t).
\tag{22}
$$

**证明。** 先看两条保留规则。若 $W$ 有一种读法，$RW$ 有相同读法：首项为叶时整树不变；否则首项右移后长度不减、可增长性也保留，只要跳过新插入的一项，再读取右移后的旧尾树。对此按读法长度归纳即可。

若 $W=[X,Y]$ 且 $X\ne\varnothing$，令 $B_i=LR^i[X,Y]$。式 (7) 给出

$$
B_0=[LX,RY],\qquad B_{i+1}=[LR^{i+1}X,RB_i].
\tag{23}
$$

因此 $Y$ 的读法也能在每个 $B_i$ 上执行：跳过新增首项并使用上一条保留规则。若 $X=\varnothing$，则 $B_i=Y$，结论同样成立。

现对 $\rho(W)$ 归纳证明式 (22)。停止读时由 $J_U(t)\geqslant t$ 即得。否则 $\ell(W)\geqslant3$。记 $t=i+1$，由式 (9) 只保留最后一个加数，得到某个尾树 $Q'$，使

$$
J_{[W,Q]}(t)\geqslant J_{[LR^iW,Q']}\bigl(D(R^t[W,Q])\bigr).
\tag{24}
$$

由于每次右移至少增加当前首项右移后的深度，这个输入满足 $D(R^t[W,Q])\geqslant3t$。而 $\rho(LR^iW)<\rho(W)$，故可以用归纳假设。只须在 $LR^iW$ 上找到一个起始值不超过 $3t$ 的读法，仍输出 $y$。分四种情况：

- **跳过。** 直接保留 $Y$ 的读法，从 $t$ 开始。
- **零支箭头。** 从 $3t$ 开始读 $Y$ 即可。
- **固定的 $k+1$ 支箭头。** 此时 $\ell(X)\geqslant k+1$。每个 $LR^jX$ 都有长度至少 $k$。式 (23) 每次增加一个可执行 $A_k$ 的首项，旧读法在右移后保留。因此 $B_i$ 可以从 1 开始做 $i+1=t$ 次 $A_k$，接着读 $Y$。得到的中间值恰为 $A_{k+1}(t)$。
- **用当前值作为箭头数。** 若 $X$ 可增长，则 $\ell(LR^iX)\geqslant\ell(X)+i\geqslant t$。从 3 开始，仅用 $B_i$ 的首项就能执行 $A_t(3)=g(t)$，然后继续原来的尾树读法。此时 $3\leqslant3t$。

四种情况都可由式 (24) 和跳步的单调性传回原树。特别地，最后一种没有预先给出任何巨大的固定箭头数。$\square$

### 5.3 找到 64 个可连续使用的位置

**引理 6。** 对所有 $n\geqslant2$，$G_n\leqslant J_{T_5}(n)$。

**证明。** 取 $X=Y=T_3$，式 (23) 中的 $B_i$ 就是 $LR^iT_4$。它每一步新增的首项为 $LR^iT_3=[C_{i+2},Y_i]$。由于 $C_{i+2}$ 非叶，这个首项可增长，允许执行一次 $g$。初始尾树 $RT_3$ 已有至少两项，可以停止。由式 (23) 及右移保留读法，归纳得到

$$
LR^iT_4\colon t\Rightarrow g^{\circ(i+1)}(t).
$$

令 $i=n-1,t=4$，在 $T_5=[T_4,T_4]$ 上再用一次式 (24)。由于 $D(R^nT_5)\geqslant3n\geqslant4$，用引理 5 得

$$
G_n=g^{\circ n}(4)\leqslant J_{T_5}(n).
\tag{25}
$$

例如 $n=64$ 时，选的是 $LR^{63}T_4$。第一个位置已经存在，再增加 63 个，恰好执行 64 次。$\square$

**定理 2 的证明。** 由式 (8)、(12)，$D(T_6)\geqslant D(T_5)+1=f(2)$。所以，只要 $2\leqslant n\leqslant f(2)$，就有

$$
\begin{aligned}
G_n&\leqslant J_{T_5}(n)\\
&\leqslant J_{T_5}(D(T_6))\\
&<D(T_6)+2+J_{T_5}(D(T_6))=f(3).
\end{aligned}
$$

最后的严格不等号来自保留下来的正整数项。由式 (14)，甚至不用估计 $J_{T_3}(a)$，就已有 $f(2)\geqslant1541023939>64$。取 $n=64$ 即证。$\square$

## 6. 进一步缩小三重对数的区间

式 (3) 把每一级倍率统一放宽了。要看清第二重对数的主要贡献，应回到式 (13) 的精确解

$$
c_j=j!\sum_{s=0}^j\frac1{s!},\qquad j!\leqslant c_j<3j!.
$$

记 $F(x)=x\ln x-x+1$。由递增函数 $\ln x$ 的积分比较，

$$
F(j)\leqslant\ln(j!)\leqslant F(j)+\ln j.
$$

在引理 4 中取 $d_0=1$，对 $j\geqslant2$ 取 $b_j=\lfloor\log_2(c_j/4)\rfloor$。因为 $c_2=5$，这些数都非负，且 $b_j\geqslant F(j)/\ln2-3$。在引理 3 中另取 $b_j=\lceil\log_2(1+c_j)\rceil$，则 $b_j\leqslant(F(j)+\ln j)/\ln2+3$。两处都沿用第 4 节的末步估计。

写 $z=\log_2\log_2 f(2)$、$r=3m(m+1)/2$。两次取整造成的误差分别不超过 $r$，所以

$$
\begin{aligned}
z&>\frac{\sum_{j=1}^{m}(j-1)F(j)}{\ln 2}-r,\\
z&<\frac{\sum_{j=1}^{m}j(F(j)+\ln j)}{\ln 2}
 +r+(m+1)(31\cdot2^{31}+1)+34.
\end{aligned}
$$

不必真的累加十五亿多项。以下三个积分都从 1 开始：

$$
\begin{aligned}
I(x)&=\int_1^x t F(t)\,\mathrm{d}t
=x^3\left(\frac{\ln x}{3}-\frac49\right)+\frac{x^2}{2}-\frac1{18},\\
S(x)&=\int_1^x F(t)\,\mathrm{d}t
=x^2\left(\frac{\ln x}{2}-\frac34\right)+x-\frac14,\\
K(x)&=\int_1^x t\ln t\,\mathrm{d}t
=x^2\left(\frac{\ln x}{2}-\frac14\right)+\frac14.
\end{aligned}
$$

被积函数在 $[1,\infty)$ 上非负递增。下界中的和至少为 $I(m)-S(m+1)$，上界中的和至多为 $I(m+1)+K(m+1)$。因此

$$
\begin{aligned}
z&>\frac{I(m)-S(m+1)}{\ln2}-r,\\
z&<\frac{I(m+1)+K(m+1)}{\ln2}+r+(m+1)(31\cdot2^{31}+1)+34.
\end{aligned}
\tag{26}
$$

最后只须控制对数的舍入误差。先把正整数写成 $2^k x$，其中 $1\leqslant x\leqslant2$。令 $t=(x-1)/(x+1)$，则 $0\leqslant t\leqslant1/3$。对 $1/(1-t^2)$ 的几何级数积分，得到有理包围

$$
0\leqslant\ln x-2\sum_{i=0}^{31}\frac{t^{2i+1}}{2i+1}
\leqslant\frac{2t^{65}}{65(1-t^2)}.
$$

将下界向下取整、上界向上取整，得

$$
34884879517701259655017009393<z<34884879765523396379823364379.
$$

对这两个整数用同样的有理包围求 $\log_2$，即得式 (5)。所有运算的方向见[有理数核验脚本](verify-log-bounds.py)。$\square$

## 7. 结论与进一步比较

$f(2)$ 的三重对数可以通过阶乘的加权和定位；$f(3)$ 则已经足以把一次箭头运算的结果当作下一次箭头数，连续重复至少 $f(2)$ 次。后一个结论对第 6 节的数值精度毫无依赖。

更强的[箭头数分界](arrow-threshold.md)给出另一种比较：固定快速增长层级 $H_{\omega^\omega}$ 后，$H_{\omega^\omega}(3\uparrow^k3)$ 小于 $f(3)$ 的最大整数 $k$ 恰为 $f(2)$。该比较需要指定基本列；本文的定理 2 不依赖这种选择。

## 附录 A. 形式命题

[对数递推定义](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/Logarithm.lean)中，参数 $1/2,2,1$ 确定唯一解。本文用的函数是 `Googology.Fusible.LogBounds.f`；父命名空间中同名的单位延迟间距函数不出现在本文命题中。证明使用式 (6) 的[区间模型](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds/Profile.lean)。以下为命名空间 `Googology.Fusible.LogBounds` 中的命题，省去证明项。`tower h a` 表示从 $a$ 起连做 $h$ 次以 2 为底的乘方；`L`、`R` 为式 (3) 的两个十进制常数。

```lean
theorem f_rule : LogRule (1/2) 2 1 f
theorem f_zero : f 0 = 2
theorem f_one : f 1 = 11
theorem integer (n : ℕ) : f n = ((depth (tree (2*n+1))+1 : ℕ):ℝ)
theorem two : (tower 2 L : ℝ) < f 2 ∧ f 2 < (tower 2 R : ℝ)
theorem twoTowers : (tower 3 94 : ℝ) < f 2 ∧ f 2 < (tower 3 95 : ℝ)
def graham (n : ℕ) := (fun k => hyperoperation (k+2) 3 3)^[n] 4
theorem graham_lt {n : ℕ} (hn : 2 ≤ n) (le : n ≤ depth (tree 5)+1) :
    (graham n : ℝ) < f 3
theorem graham64 : (graham 64 : ℝ) < f 3
```

[整数估计](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds/Two.lean)直接证明第 4 节使用的整数倍率特例。[箭头定义](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds/Arrows.lean)证明箭头数 $k$ 与超运算编号 $k+2$ 的对应。[葛立恒迭代](../../projects/googology.lean/proofs/GoogologyProofs/Fusible/LogBounds/Graham.lean)中的 `Run.sound` 和 `major` 对应引理 5、6。

## 附录 B. 复验范围

采用 Lean 4.36.0 [@Lean4] 和工程清单锁定的 Mathlib [@Mathlib]。从仓库根目录执行：

```sh
cd projects/googology.lean/proofs
lake build GoogologyProofs.Fusible.LogBounds
lake env lean Examples/LogBoundsAudit.lean
```

[公理审计](../../projects/googology.lean/proofs/Examples/LogBoundsAudit.lean)检查 41 个声明的传递依赖，只接受 `propext`、`Classical.choice`、`Quot.sound`。式 (2)、(3)、(4) 属于这条复验路径。第 6 节的实数精化是另行给出的数学证明；式 (26) 到式 (5) 的有理数运算由以下命令从仓库根目录复验，不属于 Lean 公理审计。

```sh
python -B documentation/fusible/verify-log-bounds.py
```

## 参考文献

[参考文献数据](references.bib)收录[燃烧数论文](https://arxiv.org/abs/2003.14342v9)、[Knuth 箭头记号](https://doi.org/10.1126/science.194.4271.1235)、[葛立恒数定义](https://mathworld.wolfram.com/GrahamsNumber.html)、[Lean 4](https://doi.org/10.1007/978-3-030-79876-5_37) 和 [Mathlib](https://github.com/leanprover-community/mathlib4)。
