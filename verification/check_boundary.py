"""Direct integer incidence tests for (8), (10) and the insertions in (11)-(13)."""
from functools import cache
from itertools import product

import numpy as np


@cache
def words(n):
    return tuple(s for s in map("".join, product("01", repeat=n)) if "11" not in s)


@cache
def inc(w):
    z = np.array([[all(a >= b for a, b in zip(i, j)) for j in w] for i in w], dtype=np.int64)
    sign = np.array([(-1)**i.count("1") for i in w], dtype=np.int64)
    return z, (sign[:, None] * sign[None, :]) * z


LETTERS = {"00": "I", "10": "U", "01": "D", "11": "X"}
BITS = {c: pair for pair, c in LETTERS.items()}


def label(x, y):
    return "".join(LETTERS[a + b] for a, b in zip(x, y, strict=True))


def entry(x, y, word):
    for i, j, s in zip(x, y, word, strict=True):
        if (i != j if s == "I" else i + j != BITS[s]):
            return 0
    return 1


def matrix(row, col, word):
    return np.array([[entry(x, y, word) for y in col] for x in row], dtype=np.int64)


def same(x, y, *details):
    if not np.array_equal(x, y):
        raise ValueError((details, x, y))


def table(n):
    w = words(n)
    z, inv = inc(w)
    ix = {x: i for i, x in enumerate(w)}
    inner = words(n-2)
    rows = tuple(x for x in inner if x[0] == x[-1] == "0")
    left, _ = inc(rows)
    opts = {"U": [("1", "0", 1)], "X": [("1", "1", 1), ("0", "0", -1)]}
    channels = 0
    for x, y in product(w, repeat=2):
        s = label(x, y)
        ends = [s[:2], s[::-1][:2]]
        if not all(t in ("UD", "UI", "XI", "ID") for t in ends):
            continue
        mid = inv @ matrix(w, w, s) @ z
        for a, b in product("UX", repeat=2):
            cols = tuple(t for t in inner if (a == "U" or t[0] == "0")
                         and (b == "U" or t[-1] == "0"))
            _, right = inc(cols)
            target = np.zeros((len(rows), len(cols)), dtype=np.int64)
            for (p, q, f), (r, t, g) in product(opts[a], opts[b]):
                target += f*g*mid[np.ix_([ix[p+i+r] for i in rows],
                                         [ix[q+i+t] for i in cols])]
            ans = left @ target @ right
            u = list(s[1:-1])
            factor = 1
            restrictions = []
            for e, ch, i, j in [(ends[0], a, 0, 1), (ends[1], b, -1, -2)]:
                if e == "ID":
                    factor *= -1
                    if ch == "X":
                        u[i] = "I"
                        restrictions.append(j)
                if e[0] == "U" and ch == "X":
                    factor = 0
            theory = factor * matrix(rows, cols, "".join(u))
            for j in restrictions:
                theory[:, [i for i, t in enumerate(cols) if t[j] == "1"]] = 0
            same(ans, theory, n, s, a, b)
            channels += 1
    return channels


def nonzeros(v, idx):
    # Choose the occupied spectators explicitly. Keep exactly the
    # entries whose two indices are both independent.
    optional = [i for i, c in enumerate(v) if c == "I"]
    row, col = zip(*(BITS[c] for c in v))
    for bits in product("01", repeat=len(optional)):
        x, y = list(row), list(col)
        for i, t in zip(optional, bits):
            x[i] = y[i] = t
        a, b = "".join(x), "".join(y)
        if a in idx and b in idx:
            yield idx[a], idx[b]


def retained(n):
    # Two positions with output bits (0,1) isolate the retained Ds.
    w = words(n+1)
    idx = {x: i for i, x in enumerate(w)}
    z, inv = inc(w)
    row = words(n-3)
    col = ("0",) if n == 4 else tuple("0"+x+"0" for x in words(n-5))
    left = inv[[idx[a+"0"+x+"01"] for a in "01" for x in row]]
    right = z[:, [idx["01"+y+"10"] for y in col]]
    count = 0
    for x, y in product(row, col):
        u = label(x, y)
        expected = inc(row)[1] @ matrix(row, col, u) @ inc(col)[0]
        # Compare (p, p', d) individually, without assuming commutation.
        # The two extracted outputs are D w DU and UD w DU.
        for a, b, low, high in (("U", "I", 0, -1), ("I", "U", 1, -1),
                                 ("I", "I", -1, 1)):
            v = a+"D"+u+"D"+b
            ix, iy = zip(*nonzeros(v, idx))
            actual = left[:, ix] @ right[iy, :]
            same(actual, np.vstack((low*expected, high*expected)), n, v)
            count += 1
    return count


def insertions(m):
    # Start with a basis of square cores. Reconstruct the two sectors
    # of the rectangular word using a spectator and its X correction.
    p = words(m)
    row = words(m+2)
    col = tuple("0"+y+"0" for y in p)
    count = 0
    for x, y in product(p, repeat=2):
        s = label(x+"0", "0"+y)
        core = matrix([a+"0" for a in p], ["0"+b for b in p], s)
        for rev in (False, True):
            orient = (lambda t: t[::-1]) if rev else (lambda t: t)
            hit = matrix(row, col, orient(s+"U"))
            miss = matrix(row, col, orient(s+"I"))
            if s[-1] == "I":
                miss -= matrix(row, col, orient(s[:-1]+"XI"))
            for actual, tail in [(hit, "01"), (miss, "00")]:
                target = np.zeros_like(actual)
                for i, a in enumerate(p):
                    for j, b in enumerate(p):
                        target[row.index(orient(a+tail)), p.index(orient(b))] = core[i, j]
                same(actual, target, m, s, rev, tail)
                count += 1
    return count


if __name__ == "__main__":
    print("Endpoint sectors, lengths 4–9:", sum(table(n) for n in range(4, 10)))
    print("Retained site tests, widths 4–10:", sum(retained(n) for n in range(4, 11)))
    print("Insertion tests, m = 0–5:", sum(insertions(m) for m in range(6)))
