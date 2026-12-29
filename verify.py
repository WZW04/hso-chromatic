"""Exhaustive finite checks of the hyperbolic Sombor extremal formula.

Run with Python 3.10 or later. Only the standard library is used.
Graphs are tuples of adjacency bit masks, one per vertex.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb, isqrt

# OEIS A000088 (all simple graphs) and A001349 (connected simple graphs).
ALL = (1, 1, 2, 4, 11, 34, 156, 1044, 12346, 274668)
CONNECTED = (0, 1, 1, 2, 6, 21, 112, 853, 11117, 261080)
SCALE = 10**15


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def colors(graph):
    """A vertex invariant, used only to prune exact isomorphism tests."""
    deg = [row.bit_count() for row in graph]
    return tuple(tuple(sorted(deg[j] for j in bits(row))) for row in graph)


def isomorphic(g, h, cg, ch):
    """Try every color-preserving bijection, checking adjacency as we go."""
    options = [[v for v, c in enumerate(ch) if c == color] for color in cg]
    order = sorted(range(len(g)), key=lambda u: len(options[u]))
    image = [-1] * len(g)

    def extend(i, used):
        if i == len(g):
            return True
        u = order[i]
        for v in options[u]:
            if used & (1 << v):
                continue
            if all((g[u] >> w) & 1 == (h[v] >> image[w]) & 1
                   for w in order[:i]):
                image[u] = v
                if extend(i + 1, used | (1 << v)):
                    return True
        return False

    return extend(0, 0)


def next_order(parents):
    """Generate all simple graphs, including disconnected parents.

    Delete any minimum-degree vertex to obtain a parent. Reversing this
    operation only requires adding a vertex whose new degree is minimum.
    The parent need not be connected even if the child is connected.
    """
    buckets = defaultdict(list)
    for g in parents:
        new_bit = 1 << len(g)
        minimum = min(row.bit_count() for row in g)
        smallest = sum(1 << v for v, row in enumerate(g)
                       if row.bit_count() == minimum)
        for mask in range(new_bit):
            d = mask.bit_count()
            # If d = minimum + 1, every old minimum must gain an edge.
            if d > minimum + 1 or (d > minimum and smallest & ~mask):
                continue
            rows = list(g)
            for u in bits(mask):
                rows[u] |= new_bit
            child = tuple(rows) + (mask,)
            c = colors(child)
            bucket = buckets[tuple(sorted(c))]
            if not any(isomorphic(child, h, c, ch) for h, ch in bucket):
                bucket.append((child, c))
                yield child


def connected(graph):
    seen = frontier = 1
    while frontier:
        u = (frontier & -frontier).bit_length() - 1
        frontier ^= 1 << u
        frontier |= graph[u] & ~seen
        seen |= graph[u]
    return seen == (1 << len(graph)) - 1


def chromatic_number(graph):
    """Backtrack over independent color classes, opening colors in order."""
    order = sorted(range(len(graph)), key=lambda v: -graph[v].bit_count())
    classes = [0] * len(graph)

    def feasible(i, used, limit):
        if i == len(graph):
            return True
        v = order[i]
        for j in range(min(used + 1, limit)):
            if graph[v] & classes[j]:
                continue
            classes[j] |= 1 << v
            if feasible(i + 1, max(used, j + 1), limit):
                return True
            classes[j] ^= 1 << v
        return False

    return next(k for k in range(1, len(graph) + 1) if feasible(0, 0, k))


@cache
def weight(x, y):
    """Enclose SCALE * sqrt(x^2 + y^2) / min(x,y) in integer bounds."""
    radicand = (x*x + y*y) * SCALE**2
    denominator = min(x, y)
    lo = isqrt(radicand) // denominator
    return lo, lo + int((lo * denominator)**2 != radicand)


def hso(graph):
    degree = [row.bit_count() for row in graph]
    lo = hi = 0
    for v, row in enumerate(graph):
        for u in bits(row & ((1 << v) - 1)):
            a, b = weight(degree[u], degree[v])
            lo += a
            hi += b
    return lo, hi


def candidate(n, k, r):
    """K_k plus independent vertices, each joined to the first r vertices."""
    g = [0] * n
    for u, v in combinations(range(n), 2):
        if v < k or u < r:
            g[u] |= 1 << v
            g[v] |= 1 << u
    return tuple(g)


def best_candidate(n, k):
    """Compare all candidates directly; certify a strict winner if n > k."""
    values = []
    for r in (range(1, k) if n > k else [k - 1]):
        g = candidate(n, k, r)
        require(chromatic_number(g) == k, (n, k, r, "candidate coloring"))
        lo, hi = hso(g)
        # Check the formula by its three edge types, independently of hso().
        counts = [(comb(r, 2) + comb(k-r, 2), 1, 1),
                  (r * (k-r), k-1, n-1), ((n-k)*r, r, n-1)]
        formula = tuple(sum(count * weight(x, y)[j] for count, x, y in counts)
                        for j in (0, 1))
        require((lo, hi) == formula, (n, k, r, "formula"))
        values.append((lo, hi, r, g))
    values.sort(reverse=True)
    lo, hi, r, g = values[0]
    for _, upper, other, _ in values[1:]:
        require(upper < lo, (n, k, r, other, "candidate intervals overlap"))
    return lo, hi, r, g


def verify(limit=9):
    parents = [(0,)]
    for n in range(2, limit + 1):
        winners = {k: best_candidate(n, k) for k in range(2, n + 1)}
        hits = [0] * (n + 1)
        total = count = 0
        children = []
        for g in next_order(parents):
            total += 1
            if n < limit:
                children.append(g)
            if not connected(g):
                continue
            count += 1
            k = chromatic_number(g)
            bound, _, r, model = winners[k]
            _, upper = hso(g)
            if upper >= bound:
                # Overlap never suffices for equality. Exhibit an isomorphism.
                require(isomorphic(g, model, colors(g), colors(model)),
                        (n, k, r, "unexpected graph or insufficient precision", g))
                hits[k] += 1
        require(total == ALL[n] and count == CONNECTED[n], (n, total, count))
        require(hits[2:] == [1] * (n-1), (n, "extremizer counts", hits))
        print(f"n={n}: {total} unlabeled graphs, {count} connected, "
              f"{n-1} unique extremizer{'' if n == 2 else 's'}", flush=True)
        parents = children

    a, b = hso(candidate(9, 5, 3)), hso(candidate(9, 5, 4))
    require(a[0] > b[1], "expected r=3 to beat r=4")
    print(f"n=9, k=5: {a[0]-b[1]} <= {SCALE} * (HSO(r=3) - HSO(r=4)) "
          f"<= {a[1]-b[0]}")


if __name__ == "__main__":
    verify()
