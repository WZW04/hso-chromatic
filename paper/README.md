# Paper and prior work

[English proof · 3 pages](hso-chromatic.pdf) · [中文证明](proof-zh.md) · [Lean proof guide](../HSO/) · [Project](../README.md)

**Search update · 30 December 2026.** We found an earlier published upper bound for the same problem. It fails on nine vertices. We did not locate an earlier correct solution for all orders and chromatic numbers in the material reviewed. The search cannot establish priority.

## Which problem?

[Das and Ahmad](https://match.pmf.kg.ac.rs/electronic_versions/Match96/n2/match96n2_513-544.pdf#page=30), *MATCH* 96 (2026), p. 542, Problem 2, ask for the graphs maximizing the hyperbolic Sombor index at fixed order and chromatic number. Their graph convention on p. 514 requires finite, simple, connected graphs. The [preprint](https://arxiv.org/abs/2510.23460) dates to 27 October 2025.

[Mondal and Raza](https://match.pmf.kg.ac.rs/electronic_versions/Match96/n2/match96n2_545-585.pdf#page=40), *MATCH* 96 (2026), p. 584, also list fixed chromatic number as future work. They already give a counterexample to monotonicity under edge addition. The point of the example below is that it violates a specific chromatic-number bound.

## The nine-vertex test

[Patel and Baldaniya](https://journaljamcs.com/index.php/JAMCS/article/view/2125), published 31 March 2026, give an upper bound in [Theorem 2.4, pp. 146–148](https://journaljamcs.com/index.php/JAMCS/article/download/2125/4453/4033#page=3). It equals the value for $J_{n,k}(k-1)$. The proof on p. 147 compares a graph to its complete multipartite supergraph. Both graphs below have chromatic number five.

| Graph | Edges | HSO | Approximation |
|---|---:|---:|---:|
| $J_{9,5}(3)$ | 22 | $4\sqrt{2}+6\sqrt{5}+4\sqrt{73}$ | 53.24928 |
| $J_{9,5}(4)$ | 26 | $6\sqrt{2}+20\sqrt{5}$ | 53.20664 |

The first graph is a proper subgraph of the second. Its advantage is $4\sqrt{73}-14\sqrt{5}-2\sqrt{2}>0$. Squaring positive quantities reduces the comparison to $180>56\sqrt{10}$ and then $32400>31360$. The [Lean counterexample](../HSO/Graph/Counterexample.lean) verifies the graph conditions and strict inequality. No correction to this bound was located in the search.

## Closely related results

| Source | What was checked |
|---|---|
| [Albalahi et al.](https://arxiv.org/abs/2510.24809) and [Lean4Human](https://github.com/lean4human/L4H-20261211-011046-9231-EveryHyperbolicSomborMaximizerHasAUniversalVertex/blob/fc97e97303f004d1614127b69dc4923f5fb02453/README.md) | The maximizer question fixes the cyclomatic number $m-n+1$ and asks about a universal vertex. Fixing the chromatic number allows the edge count $m$ to vary. |
| [Google DeepMind, PaperLib](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/TopologicalIndex/HyperbolicSombor.lean) and [formalization of arXiv:2510.24809](https://github.com/google-deepmind/formal-papers-2025/blob/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/arxiv/2510.24809/README.md) | These provide HSO definitions, comparisons and counterexamples. We found no classification at fixed chromatic number in these files. |
| [Allikvere, audit of topological graph indices](https://doi.org/10.5281/zenodo.21888348) | Table 1 on p. 6 summarizes 24 cases. The citation to Das and Ahmad on p. 28 concerns a different equality characterization. |
| [Corrections on Sombor, Mostar and Zagreb indices](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_431-449.pdf#page=4) | Section 3.1 discusses a lower bound for the ordinary Sombor index. That index omits the minimum-degree denominator in each edge weight. |

## Search record

The search included journal versions, preprints, citation lists, and GitHub repositories, code, commits and issues. We checked the weight, the fixed parameters, the direction of optimization and the equality cases. Counts below are snapshots. Databases overlap and their counts should not be added.

| Source | Query or route | Results screened |
|---|---|---|
| [OpenAIRE](https://api.openaire.eu/search/publications?title=hyperbolic%20sombor&size=100&format=json) | Title search for `hyperbolic sombor` | 23 records, 15 with descriptions. The [combined keyword search](https://api.openaire.eu/search/publications?keywords=%22hyperbolic%20Sombor%22%20AND%20%22chromatic%20number%22&size=100&format=json) returned Patel and Baldaniya alone. |
| [OpenAlex](https://api.openalex.org/works?filter=cites:W7126400811) and [Semantic Scholar](https://www.semanticscholar.org/search?q=On%20Hyperbolic%20Sombor%20Index%20of%20Graphs) | Works citing Das and Ahmad | 13 and 8 citing records respectively. The latter were also in the former. |
| [Crossref](https://api.crossref.org/works?query.title=hyperbolic%20sombor&rows=100) | First 100 title-search hits, retaining titles containing both terms | 22 records, 9 with abstracts. |
| [zbMATH Open](https://api.zbmath.org/v1/document/_search?search_string=ti%3A%22hyperbolic%20Sombor%22) and [arXiv](https://export.arxiv.org/api/query?search_query=all:%22hyperbolic%20Sombor%22&max_results=60) | Title and all-field phrase searches respectively | 8 and 5 records respectively. |
| [GitHub code](https://github.com/search?q=%22hyperbolic+Sombor%22&type=code) and [repositories](https://github.com/search?q=%22hyperbolic+Sombor%22&type=repositories) | `"hyperbolic Sombor"`, `HyperbolicSombor`, `"Sombor" "chromatic"`, `2510.23460` and paper identifiers | The exact phrase returned 71 file hits. The six hits combining it with `chromatic` were arXiv feed files. This project was excluded as evidence of independent work. |

Some articles were accessible only as abstracts or previews. Indexing delays, other terminology, unindexed manuscripts and private repositories limit what a negative search can show. Lean checks the theorem as stated and cannot establish publication priority.
