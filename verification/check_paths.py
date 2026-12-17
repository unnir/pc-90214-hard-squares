"""Coefficient checks from the path definitions. All comparisons are exact.

Entries in column y of the weighted path matrices are monomials of
degree |y|, or zero. The test removes that common power of z.
"""
from functools import cache
from itertools import product

import numpy as np

from check_boundary import inc, same, words


def compatible(x, y):
    return not any(a == b == "1" for a, b in zip(x, y, strict=True))


def direct(s, y):
    if "11" in s:
        return (False, False, False)
    l = compatible(s[2:], y[:max(0, len(y)-2)])
    m = l and s[-1] == "0" and (len(y) == 1 or y[-2] == "0")
    c = l and y[-1] == "0"
    return l, m, c


@cache
def slices(s, y):
    # Evaluate (1) on an individual basis vector with its weight removed.
    if len(s) == 1:
        return True, s == "0", y == "0"
    l, m, c = slices(s[:-1], y[:-1])
    v = l if s[-1] == "0" else m
    return v, s[-1] == "0" and c, v and y[-1] == "0"


def test_suffix(k):
    count = 0
    for s, y in product(words(k), repeat=2):
        triple = direct(s, y)
        if triple != slices(s, y):
            raise ValueError(("recurrence", s, y))
        for tail, predicted in zip(("00", "10", "01"), triple, strict=True):
            x = "0"+s+tail
            actual = "11" not in x and compatible(x[2:], "0"+y)
            if actual != predicted:
                raise ValueError(("suffix", k, s, y, tail))
            count += 1
    return count


def left_image(m):
    p, w = words(m), words(m+2)
    loc = {x: i for i, x in enumerate(w)}
    z, inv = inc(p)
    sign = np.diag([(-1)**x.count("1") for x in p])
    weighted_input = inv.T @ sign  # Ω with z^|y| divided out
    transfer = np.array([[compatible(x, y) for y in p] for x in p], dtype=np.int64)
    same(z @ weighted_input, transfer, "open transfer", m)
    # Insert 00 minus 10, apply the full length-m+2 incidence matrix.
    ids = [[loc[b+x] for x in p] for b in ["00", "10"]]
    zz = inc(w)[0]
    actual = (zz[:, ids[0]] - zz[:, ids[1]]) @ weighted_input
    theory = np.array([[x[0] == "0" and compatible(x[2:], y) for y in p]
                       for x in w], dtype=np.int64)
    same(actual, theory, "left column map", m)
    return actual.size


if __name__ == "__main__":
    print("Suffix entries, lengths 1–10:", sum(test_suffix(k) for k in range(1, 11)))
    print("Left image entries, m = 0–10:", sum(left_image(m) for m in range(11)))
