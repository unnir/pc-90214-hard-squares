"""An independent check on the original cycle matrix, without the word reduction.

The input is Zhang and Cui's pinned minus.json, fetched separately.
Only the exceptional example is checked by this program.
"""
from hashlib import sha256
import json
from pathlib import Path
import sys

import numpy as np


DIGEST = "b5e57fee010b43686a2d494dc5e57898011f5be818ce274ca8925aa30e91980a"


def cycle(n):
    rows = [x for x in range(1 << n)
            if not x & (x << 1) and not (x & 1 and x >> (n-1))]
    return rows, {x: j for j, x in enumerate(rows)}


def density(terms, n, rows, loc):
    q = np.zeros((len(rows), len(rows)), dtype=np.int64)
    for word, c in terms.items():
        fixed = sum(1 << i for i, a in enumerate(word) if a != "I")
        source = sum(1 << i for i, a in enumerate(word) if a in "DX")
        target = sum(1 << i for i, a in enumerate(word) if a in "UX")
        for _ in range(n):
            for j, y in enumerate(rows):
                if y & fixed != source:
                    continue
                x = (y & ~fixed) | target
                if x in loc:
                    q[loc[x], j] += c
            fixed, source, target = [(x >> 1) | ((x & 1) << (n-1))
                                     for x in (fixed, source, target)]
    return q


def test(terms, n):
    rows, loc = cycle(n)
    v = np.array(rows, dtype=np.int64)
    c = ((v[:, None] & v[None, :]) == 0).astype(np.int64)
    parity = np.array([(-1)**x.bit_count() for x in rows], dtype=np.int64)
    t = c * parity[None, :]
    # T at -1 has entries zero or ±1. The sum of absolute contributions
    # to either product entry is bounded by n times the coefficient 1-norm.
    for name, coeffs in [("forward", terms), ("reflected", {w[::-1]: a for w, a in terms.items()})]:
        q = density(coeffs, n, rows, loc)
        i, j = np.nonzero(q)
        if not np.any(i != j):
            raise ValueError((n, name, "no off-diagonal entry"))
        # Subtract QT and TQ one nonzero entry of Q at a time.
        delta = np.zeros_like(q)
        for a, b in zip(i, j):
            delta[a, :] += q[a, b] * t[b, :]
            delta[:, b] -= q[a, b] * t[:, a]
        if np.any(delta):
            raise ValueError((n, name, "commutator is nonzero"))
        # Changing the activity to +1 should cause the same terms to fail.
        on_empty = q.sum(axis=1) - c @ q[:, loc[0]]
        if not np.any(on_empty):
            raise ValueError((n, "positive-activity control unexpectedly passed"))
    print(f"N={n}, rows={len(rows)}, both orientations non-scalar and commute at -1, +1 control fails")


if __name__ == "__main__":
    data = Path(sys.argv[1]).read_bytes()
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("use minus.json at the pinned revision in the README")
    example = json.loads(data)
    for n in (*range(6, 12), 15):
        test(example["terms"], n)
