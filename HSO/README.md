# Lean proof guide

[Project](../README.md) · [Main theorem](../HSO.lean) · [Paper](../paper/hso-chromatic.pdf) · [Audit](Audit.lean)

Start with `HSO.maximum` in [the entry point](../HSO.lean). Its parameters are the order $N+1$ and the chromatic number $t+1$, with $0<t<N$. It gives a unique optimal integer, an attaining graph, an upper bound with equality precisely for the model, and an isomorphism between any two maximizers.

`HSO.complete_case` handles $n=k$, including $n=1$. [`HSO.connected_two`](Graph/Boundary.lean) rules out a connected graph with one color and more than one vertex.

## From the paper to the proof

| Paper | Lean declarations | What they establish |
|---|---|---|
| 1 · Definition | [`index`, `model`](Defs.lean) · [`index_eq_edge_sum`](Graph/Edges.lean) | The ordered-pair definition counts each undirected edge twice before division by two. |
| 1 · Construction | [`model_valid`, `model_iso`](Graph/Coloring.lean) · [`model_index`](Graph/Attain.lean) | Each permitted model is connected, has the required chromatic number and attains its claimed value. |
| 2 · Counterexample | [`counterexample_nine`](Graph/Counterexample.lean) | The index strictly decreases for an explicit proper supergraph of the same order and chromatic number. |
| 3 · Degree split | [`high`](Graph/Coloring.lean) · [neighbor counts](Bounds/Sums.lean) | The $k$ highest-degree vertices have degree at least $k-1$. |
| 3 · Edge estimates | [Weights](Bounds/Weights.lean) · [`core_bound`](Bounds/Core.lean) · [`outside`](Bounds/Outside.lean) | Bound the edges inside the core and the edges touching its complement. |
| 4 · Equality | [`upper`](Bounds/Upper.lean) · [`saturated`](Bounds/Equality.lean) | A maximizing graph has a clique and a single shared attachment set. |
| 5 · Integer optimum | [`unique_best`](Optimization/Unique.lean) · [`best`](Optimization/Best.lean) | Rule out ties and exclude the two extra endpoints used in the bound. |

The proof uses `score` for the paper's $\Phi/h$. [`value_eq`](../HSO.lean) converts back to the displayed objective. The paper uses derivatives to study concavity. Lean establishes strict decrease of the discrete differences directly in `score_differences_strictAnti`.

## Reproduce the audit

From the repository root, follow the [build instructions](../README.md#verification). The public import remains `import HSO`. To inspect the main result in a separate Lean file, use

~~~lean
import HSO

#check HSO.maximum
#print axioms HSO.maximum
~~~

[Audit.lean](Audit.lean) also examines the transitive dependencies of every safe declaration in the imported HSO modules, including private lemmas. It fails if any axiom other than `propext`, `Classical.choice` or `Quot.sound` appears. The 30 December 2026 run checked 159 safe declarations in 15 modules. This check covers the mathematical formalization. The Python programs have a [separate verification procedure](../computation/).
