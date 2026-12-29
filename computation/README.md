# Computing the maximizing graph

[Project](../README.md) · [Proof](../HSO.lean) · [Recorded run](verification.txt)

Run both programs from the repository root with Python 3.10 or later. They use only the standard library.

## Find the optimal r

~~~sh
python computation/solve.py 9 5
~~~

[solve.py](solve.py) takes the order $n$ and chromatic number $k$. Here it returns $r=3$. Start with a five-vertex clique and connect each of four new vertices to the same three clique vertices. See the [two candidate graphs](../paper/nine-vertices.svg).

The solver locates the sign change in the first differences by binary search. It compares radicals using integer square-root bounds, increasing precision until the sign is certified. [The no-tie proof](../HSO/Optimization/Unique.lean) guarantees termination. For $n=k$ it returns the complete graph directly.

## Reproduce the finite check

~~~sh
python computation/verify.py
~~~

[verify.py](verify.py) runs independently of the solver. It constructs unlabeled graphs by adding a minimum-degree vertex, checks isomorphism, determines chromatic numbers by backtracking and compares the edge sums with certified intervals. If intervals overlap, it must exhibit an isomorphism to the predicted graph.

The [recorded output](verification.txt) covers 273,192 connected isomorphism classes on two through nine vertices and 36 pairs of parameters. Each pair has exactly one extremal class. The final line encloses the difference between the two nine-vertex examples, scaled by $10^{15}$.

Graph counts are checked against [OEIS A000088](https://oeis.org/A000088) and [A001349](https://oeis.org/A001349). The [Lean proof](../HSO/) handles arbitrary finite orders.
