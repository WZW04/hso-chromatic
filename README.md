# The maximum hyperbolic Sombor index at fixed chromatic number

[Three-page proof (PDF)](hso-chromatic.pdf) · [Lean 4 proof](HSO.lean) · [中文证明](proof-zh.md) · [Exhaustive check](verify.py)

**Research preprint, 30 December 2026.** This note addresses [Problem 2 of Das and Ahmad](https://arxiv.org/pdf/2510.23460#page=24). Among connected simple graphs with the same number of vertices and the same chromatic number, which one maximizes the hyperbolic Sombor index?

$$
\mathrm{HSO}(G)=\sum_{uv\in E(G)}
\frac{\sqrt{d_u^2+d_v^2}}{\min(d_u,d_v)}.
$$

## Result

For $2\le k<n$, the maximizing graph is unique up to isomorphism. Start with a clique of $k$ vertices, select $r$ of them, and join each of $n-k$ new vertices to exactly those same $r$ vertices. The new vertices have no edges among themselves. Write $J_{n,k}(r)$ for this graph.

Put $N=n-1$, $t=k-1$, $h=n-k$, $F(x)=\sqrt{N^2+x^2}$ and $\lambda=F(t)/t-\sqrt{2}$. Then the maximum is

$$
\sqrt{2}\binom{k}{2}+
\max_{1\le r\le t,\ r\in\mathbb Z}\{\lambda r(k-r)+h F(r)\}.
$$

The expression in braces is strictly concave, and a separate argument excludes ties at consecutive integers. Thus the optimal $r$ can be found with a logarithmic number of comparisons. When $k=n$, the only possible graph is the complete graph.

## Why adding edges can hurt

[Patel and Baldaniya, Theorem 2.4](https://doi.org/10.9734/jamcs/2026/v41i42125) gives an upper bound equal to the value at $r=k-1$. The following example exceeds it. Both graphs have nine vertices and chromatic number five.

| Graph | Degree multiset | Edges | Exact HSO | Approximation |
|---|---|---:|---|---:|
| $J_{9,5}(3)$ | $8^3,4^2,3^4$ | 22 | $4\sqrt2+6\sqrt5+4\sqrt{73}$ | 53.24928 |
| $J_{9,5}(4)$ | $8^4,4^5$ | 26 | $6\sqrt2+20\sqrt5$ | 53.20664 |

Superscripts in the second column denote multiplicity. Adding four edges transforms the first graph into the second. The index falls by $4\sqrt{73}-14\sqrt5-2\sqrt2>0$, as squaring reduces the comparison to $180>56\sqrt{10}$. Thus completing a multipartite graph can decrease the index.

## Proof outline

Take the $k$ highest-degree vertices as a set $C$. A greedy coloring argument gives $d_i\ge k-1$ on $C$. Bound the weight inside $C$ using a convex chord, and charge the remaining edges to their endpoints outside $C$. Combining the two estimates gives a strictly negative coefficient for every missing edge inside $C$. Equality forces $C$ to be a clique, its complement in the vertex set to be independent, and all outside vertices to have the same neighborhood. The last step identifies a unique integer $r$.

## Check the formal proof

The project pins Lean and Mathlib to v4.19.0. With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

[HSO.maximum](HSO.lean) takes a finite vertex type of size $N+1$ and a parameter $0<t<N$. It proves existence of a unique optimal integer, attainment, the universal bound for connected graphs of chromatic number $t+1$, the equality characterization, and uniqueness up to graph isomorphism. The same file proves the complete-graph case, including one vertex.

| Question | Lean source |
|---|---|
| What does the index measure? | [Definitions](HSO/Defs.lean) and [agreement with the unordered edge sum](HSO/Edges.lean) |
| How do coloring and the construction enter? | [Graph](HSO/Graph.lean), [Boundary](HSO/Boundary.lean), [Attain](HSO/Attain.lean) |
| Where does the sharp bound come from? | [Bounds](HSO/Bounds.lean), [Sums](HSO/Sums.lean), [Core](HSO/Core.lean), [Outside](HSO/Outside.lean), [Upper](HSO/Upper.lean) |
| Why is the optimizer unique? | [Equality](HSO/Equality.lean), [Unique](HSO/Unique.lean), [Best](HSO/Best.lean) |
| Can adding edges lower the index? | [Nine-vertex counterexample](HSO/Counterexample.lean) |

[Audit.lean](Audit.lean) prints the main statements and checks the transitive axiom dependencies of all safe declarations in the proof modules, including private lemmas. It fails on any dependency outside Lean's standard `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the computation

Python 3.10 or newer suffices. No third-party packages are required.

~~~sh
python solve.py 9 5
python verify.py
~~~

The solver uses binary search and integer square-root intervals of increasing precision. The verifier is independent of the solver. It generates unlabeled simple graphs by adding a minimum-degree vertex, tests isomorphism exactly, computes the chromatic number by backtracking and evaluates edge weights with certified integer bounds. A comparison with overlapping bounds must pass an explicit isomorphism test.

For orders 2 through 9, the verifier checked 273,192 connected isomorphism classes in 36 pairs of parameters. Each pair had exactly one extremal class, as predicted. See [the recorded run](verification.txt). These finite checks are supplementary. The proof applies to arbitrary orders.

## References and status

1. K. C. Das and S. Ahmad. [On Hyperbolic Sombor Index of Graphs](https://doi.org/10.46793/match.96-2.25125). *MATCH Communications in Mathematical and in Computer Chemistry* 96 (2026), 513–544, Problem 2. [Preprint](https://arxiv.org/abs/2510.23460).
2. M. J. Patel and K. S. Baldaniya. [Some Results on Hyperbolic Sombor Index](https://doi.org/10.9734/jamcs/2026/v41i42125). *Journal of Advances in Mathematics and Computer Science* 41(4) (2026), 144–152, Theorem 2.4.
3. The graph-count checks use [OEIS A000088](https://oeis.org/A000088) and [OEIS A001349](https://oeis.org/A001349).

OpenAI Codex developed the proof and code. This is a proposed solution, pending independent peer review. No priority claim is made.
