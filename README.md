# Maximum hyperbolic Sombor index at fixed chromatic number

[English paper](paper/hso-chromatic.pdf) · [中文证明](paper/proof-zh.md) · [Lean theorem](HSO.lean) · [Solver](computation/) · [Prior work](paper/)

[Das and Ahmad, Problem 2](https://match.pmf.kg.ac.rs/electronic_versions/Match96/n2/match96n2_513-544.pdf#page=30) asks which connected simple graphs on $n$ vertices with chromatic number $k$ maximize

$$
\mathrm{HSO}(G)=\sum_{uv\in E(G)}
\frac{\sqrt{d_u^2+d_v^2}}{\min(d_u,d_v)}.
$$

**The maximizing graph is unique up to isomorphism.** For $2\le k<n$, start with a clique on $k$ vertices. Choose $r$ vertices of that clique. Join each of the $n-k$ remaining vertices to exactly those same $r$ vertices, with no edges among the new vertices. Call the result $J_{n,k}(r)$. When $k=n$, only the complete graph is possible.

## Why the choice of r matters

For $n=9$ and $k=5$, the best choice is three shared neighbors. Adding the four dashed edges gives the new vertices a fourth neighbor and **lowers** the index.

![Two 5-chromatic graphs on nine vertices. The graph with 22 edges scores 53.24928, above 53.20664 for the graph with 26 edges.](paper/nine-vertices.svg)

The five filled vertices form the clique. Each hollow vertex sees every teal vertex. The right-hand graph attains the proposed upper bound in [Patel and Baldaniya, Theorem 2.4](https://journaljamcs.com/index.php/JAMCS/article/download/2125/4453/4033#page=3). The left-hand graph exceeds it. See the [exact comparison](paper/README.md#the-nine-vertex-test) and [Lean counterexample](HSO/Graph/Counterexample.lean).

## Sharp bound

Put $N=n-1$, $t=k-1$, $h=n-k$, $F(x)=\sqrt{N^2+x^2}$ and $\lambda=F(t)/t-\sqrt{2}$. For $2\le k<n$ the maximum is

$$
\sqrt{2}\binom{k}{2}+
\max_{r\in\{1,\ldots,t\}}\{\lambda r(k-r)+hF(r)\}.
$$

The first differences decrease strictly and never vanish. This gives a unique integer $r$ and a [binary search](computation/solve.py) for it.

## Verification

Run from the repository root with [elan](https://github.com/leanprover/elan) installed. Lean and Mathlib are pinned to v4.19.0.

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true HSO/Audit.lean
~~~

| Goal | Where to start |
|---|---|
| Check the statement against the problem | [Main theorem](HSO.lean) · [Edge-sum identity](HSO/Graph/Edges.lean) |
| Follow the proof from the paper to Lean | [Proof guide and axiom audit](HSO/) |
| Find the winner for given parameters | [Python solver and exhaustive checks](computation/) |
| Compare the claim with earlier work | [Literature and GitHub search, 30 December 2026](paper/) |

OpenAI Codex developed the argument and code. The Lean proof checks the stated theorem. Independent peer review is pending. No priority claim is made.
