"""Find the unique HSO maximizer for order n and chromatic number k.

All comparisons use certified square-root intervals. Python 3.10+.
"""
import argparse
from math import comb, isqrt


def difference_sign(n: int, k: int, r: int) -> int:
    """Sign of Phi(r+1)-Phi(r), for 1 <= r < k-1 and k < n."""
    t, h, N = k - 1, n - k, n - 1
    a = 2 * r - t
    if a <= 0:
        return 1

    # Multiply the difference by t. It becomes
    # ht(F(r+1)-F(r)) + at sqrt(2) - a F(t).
    terms = ((h * t, N*N + (r+1)**2), (-h * t, N*N + r*r),
             (a * t, 2), (-a, N*N + t*t))
    bits = 32
    while True:
        lower = upper = 0
        for coefficient, radicand in terms:
            z = radicand << (2 * bits)
            x = isqrt(z)
            y = x if x*x == z else x + 1
            lower += min(coefficient * x, coefficient * y)
            upper += max(coefficient * x, coefficient * y)
        if lower > 0:
            return 1
        if upper < 0:
            return -1
        # Section 5 rules out ties, so refinement must terminate.
        bits *= 2


def winner(n: int, k: int) -> int | None:
    """Return the common neighborhood size, or None for the complete graph."""
    if n == k and n >= 1:
        return None
    if not 2 <= k < n:
        raise ValueError("A connected graph requires n=k=1 or 2 <= k <= n.")
    left, right = 1, k - 1
    while left < right:
        mid = (left + right) // 2
        if difference_sign(n, k, mid) > 0:
            left = mid + 1
        else:
            right = mid
    return left


def describe(n: int, k: int) -> str:
    r = winner(n, k)
    if r is None:
        return f"Complete graph K_{n}.\nHSO = {comb(n, 2)} sqrt(2)"
    t, h, N = k - 1, n - k, n - 1
    equal_edges = comb(k, 2) - r * (k - r)
    mixed_edges = r * (k - r)
    return (
        f"r = {r}\n"
        f"Start with K_{k}. Join each of {h} independent new vertices "
        f"to the same {r} clique vertices.\n"
        f"HSO = {equal_edges} sqrt(2) + ({mixed_edges}/{t}) sqrt({N*N+t*t}) "
        f"+ {h} sqrt({N*N+r*r})"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of vertices")
    parser.add_argument("k", type=int, help="chromatic number")
    args = parser.parse_args()
    try:
        print(describe(args.n, args.k))
    except ValueError as error:
        parser.error(str(error))
