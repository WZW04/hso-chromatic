# 固定顶点数和染色数时，哪张图的双曲 Sombor 指数最大？

这是 Das 和 Ahmad 在[论文第 5 节、问题 2](https://arxiv.org/pdf/2510.23460#page=24)中提出的极值问题。以下给出一个候选证明。读者可以对照[英文短文](hso-chromatic.pdf)逐步核查。证明与程序由 OpenAI Codex 完成，尚未经过独立同行评审。

[Lean 4 主定理](../HSO.lean)证明了最优整数的唯一性、最大值的可达性、全图上界和取等图的同构唯一性。[公理检查](../HSO/Audit.lean)覆盖全部证明模块，包括私有引理。[复现步骤见 README](../README.md#verification)。

## 问题与结论

考虑有 $n$ 个顶点、染色数为 $k$ 的连通简单图。染色数是给顶点涂色、使相邻顶点颜色不同所需的最少颜色数。记顶点 $v$ 的度数为 $d_v$。每条边的权重只由两端的度数决定。全图的指数是这些权重的总和。

$$
w(x,y)=\frac{\sqrt{x^2+y^2}}{\min(x,y)},\qquad
\mathrm{HSO}(G)=\sum_{uv\in E(G)} w(d_u,d_v).
$$

若 $n=k$，只有完全图 $K_n$ 符合条件。以下设 $2\le k<n$。

**定理。** 最大值由唯一一种图取得，唯一性按图同构理解。构造这张图只需三步。

1. 取一个有 $k$ 个顶点的完全图，在其中选出 $r$ 个顶点。
2. 新增 $n-k$ 个顶点，新顶点之间不连边。
3. 把每个新顶点都连到预先选出的同一组 $r$ 个顶点。

记所得图为 $J_{n,k}(r)$。令

$$
N=n-1,\qquad t=k-1,\qquad h=n-k,\qquad
F(x)=\sqrt{N^2+x^2},\qquad \lambda=F(t)/t-\sqrt2.
$$

令 $\Phi(x)=\lambda x(k-x)+hF(x)$。所求最大值为

$$
\boxed{\sqrt2\binom{k}{2}+\max_{1\le r\le t,\ r\in\mathbb Z}\Phi(r)}.
$$

最佳 $r$ 唯一，且可以二分查找。构造显然连通。原来的完全图必须用 $k$ 种颜色，新顶点可以共用任意一个未选顶点的颜色。原完全图内有 $r(k-r)$ 条边的权重为 $\sqrt2+\lambda$，其余边的权重为 $\sqrt2$。每个新顶点贡献 $r w(r,N)=F(r)$，故上式中的各个候选值都可达到。

## 一个九顶点反例

[Patel 和 Baldaniya 的定理 2.4](https://doi.org/10.9734/jamcs/2026/v41i42125)给出的上界恰好等于取 $r=k-1$ 时的值。取 $n=9,\ k=5$，直接数边即可比较两张图。

| 图 | 边数 | 双曲 Sombor 指数 | 近似值 |
|---|---:|---|---:|
| $J_{9,5}(3)$ | 22 | $4\sqrt2+6\sqrt5+4\sqrt{73}$ | 53.24928 |
| $J_{9,5}(4)$ | 26 | $6\sqrt2+20\sqrt5$ | 53.20664 |

第一张图在原来的五个顶点中再选一个，让四个新顶点都与它相连，就成为第二张图。加这四条边会让指数下降，因为

$$
4\sqrt{73}>14\sqrt5+2\sqrt2
\quad\Longleftrightarrow\quad
180>56\sqrt{10}
\quad\Longleftrightarrow\quad
32400>31360 .
$$

这也解释了为什么不能直接把图补成完全多部图再估计上界。加边同时会改变已有边的权重。

## 一、先找出度数最高的 $k$ 个顶点

把度数最高的 $k$ 个顶点记作集合 $C$，同度数时任选，剩下的顶点记作 $L$。此时还不知道 $C$ 是否构成完全图。

$C$ 中每个顶点的度数至少为 $t$。否则全图至多有 $k-1$ 个顶点度数不低于 $k-1$。先给这些顶点分配互不相同的颜色，再依次给其余顶点涂色。后者每个至多有 $k-2$ 个邻居，故总能从 $k-1$ 种颜色中选出可用的一种，与染色数为 $k$ 矛盾。

对 $i\in C$，记 $m_i$ 为它在 $C$ 中除自身外未相邻的顶点数， $e_i$ 为它在 $L$ 中的邻居数。对 $v\in L$，记 $c_v$ 为它在 $C$ 中的邻居数。设 $C$ 内缺了 $M$ 条边， $L$ 内有 $\ell$ 条边。于是

$$
d_i=t+e_i-m_i,\quad 0\le m_i\le e_i\le h,\quad
\sum_{i\in C} m_i=2M,\quad \sum_{v\in L}(d_v-c_v)=2\ell.
$$

## 二、分别估计两部分边权

**两端都在 $C$ 中的边。** 对 $t\le x\le y\le N$，令 $z=y-x$。函数 $\sqrt{1+(1+z/t)^2}$ 在 $[0,h]$ 上是凸函数，用端点连线给它作上界可得

$$
w(x,y)\le\sqrt{1+(1+z/t)^2}\le\sqrt2+\frac{\lambda}{h}z.
$$

对 $C$ 内所有无序顶点对求和。每个 $m_i$ 至多被计入 $t$ 次。对每个 $v\in L$，恰有 $c_v(k-c_v)$ 对顶点中只有一个与 $v$ 相邻。用三角不等式，

$$
\sum_{\{i,j\}\subset C}|d_i-d_j|
\le\sum_{\{i,j\}\subset C}|e_i-e_j|+2tM
\le\sum_{v\in L}c_v(k-c_v)+2tM.
$$

上式左边也包含了不相邻顶点对的非负项，因此 $C$ 内部的总边权满足

$$
W_C\le\sqrt2\left(\binom{k}{2}-M\right)
+\frac{\lambda}{h}\left(\sum_{v\in L}c_v(k-c_v)+2tM\right). \tag{1}
$$

**其余所有边。** 若 $v\in L$ 与 $i\in C$ 相邻，则 $d_v\le d_i$。在 $d_i\le y\le N$ 上， $w(d_v,y)$ 的右导数为 $y/(d_v\sqrt{d_v^2+y^2})$，至少是 $1/(\sqrt2 N)$。从 $d_i$ 积分到 $N$，得到

$$
w(d_v,d_i)\le F(d_v)/d_v-\frac{N-d_i}{\sqrt2 N}.
$$

若一条边两端都在 $L$ 中，度数分别为 $x\le y$，则 $w(x,y)\le F(x)/x$ 且 $F(y)/y\ge\sqrt2$。所以这条边的权重不超过 $F(x)/x+F(y)/y-\sqrt2$。把两类边的贡献按 $L$ 中的端点相加，得到

$$
W_{\mathrm{out}}\le\sum_{v\in L} F(d_v)-\sqrt2\ell
-\frac{1}{\sqrt2 N}\sum_{i\in C}e_i(h-e_i+m_i).
$$

在 $[0,N]$ 上， $F'(x)=x/F(x)\le1/\sqrt2$，且只有在右端点取等。于是 $F(d_v)\le F(c_v)+(d_v-c_v)/\sqrt2$，当 $d_v>c_v$ 时严格小于。再利用

$$
e_i(h-e_i+m_i)=hm_i+(e_i-m_i)(h-e_i)\ge hm_i,
$$

便有

$$
W_{\mathrm{out}}\le \sum_{v\in L}F(c_v)-\frac{2Mh}{\sqrt2 N}. \tag{2}
$$

式 (2) 取等要求 $\ell=0$，并且每个 $i\in C$ 都满足 $(e_i-m_i)(h-e_i)=0$。

## 三、取等条件确定图的结构

将式 (1) 和式 (2) 相加，

$$
\mathrm{HSO}(G)\le\sqrt2\binom{k}{2}
+\frac1h\sum_{v\in L}\Phi(c_v)
+2M\left(\frac{t\lambda}{h}-\frac1{\sqrt2}-\frac{h}{\sqrt2 N}\right).
$$

关键在于 $M$ 的系数严格为负。将根式有理化两次可得

$$
0<\frac{t\lambda}{h}-\frac1{\sqrt2}
=\frac{h(N+t)}{\sqrt2(\sqrt2 N+F(t))(F(t)+\sqrt2 t)}
<\frac{h}{\sqrt2 N}.
$$

最后一步用到 $\sqrt2 N+F(t)>N+t$ 和 $F(t)+\sqrt2 t>N$。

上面的平均值不超过 $\Phi$ 在整数 $0,\ldots,k$ 上的最大值。两个端点可以排除。显然 $\Phi(1)>\Phi(0)$。由于 $k\le N$，又有 $F(k)-F(t)\le1/\sqrt2<t\lambda/h$，所以 $\Phi(t)>\Phi(k)$。这就得到定理中的上界。

要达到上界，必须有 $M=0$，故 $C$ 是完全图、所有 $m_i=0$。再由式 (2) 的取等条件得到， $L$ 中没有边，且每个 $e_i$ 只能为 $0$ 或 $h$。因此 $L$ 中所有顶点都与 $C$ 中同一组顶点相连，极值图只能是 $J_{n,k}(r)$。

## 四、排除两个相邻整数并列

从 $t\lambda/h>1/\sqrt2$ 和 $t<N$ 得

$$
\Phi''(x)=-2\lambda+\frac{hN^2}{(N^2+x^2)^{3/2}}\le-2\lambda+h/N<0.
$$

严格凹性说明并列最大值只能出现在两个相邻整数上。假设 $\Phi(r+1)=\Phi(r)$，其中 $1\le r<t$。令 $a=2r-t$，则

$$
h(F(r+1)-F(r))=a(F(t)/t-\sqrt2).
$$

左边为正，故 $0<a\le r<t$。平方并整理，得 $U-V=b$，其中

$$
U=h^2 F(r)F(r+1),\qquad V=\frac{a^2}{t}\sqrt2 F(t),
$$

$$
2b=h^2(2N^2+r^2+(r+1)^2)-a^2(3+N^2/t^2).
$$

因为 $2b>2N^2+2r^2-3r^2-N^2=N^2-r^2>0$，所以 $b$ 是非零有理数。又因为 $U^2,V^2$ 都是有理数， $U+V=(U^2-V^2)/b$ 也是有理数。结合 $U-V=b$ 可知 $U$ 是有理数。

但令 $B=N^2+r(r+1)$，直接展开得到

$$
B^2<(F(r)F(r+1))^2=B^2+N^2<(B+1)^2 .
$$

两个相邻完全平方数之间的整数，其平方根必为无理数。这与 $U$ 为有理数矛盾。最佳 $r$ 因而唯一，定理得证。

差分 $\Phi(r+1)-\Phi(r)$ 严格递减且不会等于零。找到第一个负差分的下标就得到最佳 $r$。如果差分全部为正或没有差分，就取 $r=t$。[求解程序](../computation/solve.py)用整数平方根给根式作上下界，直到能严格判定正负。
