"""Check the known z=-1 charge directly on every cycle of length at least 11.

Each symbol is the pair of row bits encoded as x + 2*y. See the README
for the disjoint case (a potential) and the overlap case (a finite patch).
"""
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys


def pairs(n, alphabet):
    if n == 0:
        yield ()
        return
    for p in pairs(n - 1, alphabet):
        for a in alphabet:
            if not p or not p[-1] & a:
                yield p + (a,)


def rules(terms):
    out = []
    for w, c in terms.items():
        fixed = sum(2 << i for i, t in enumerate(w) if t != "I")
        target = sum(2 << i for i, t in enumerate(w) if t in "UX")
        source = sum(2 << i for i, t in enumerate(w) if t in "DX")
        sign = (-1)**(source.bit_count() + target.bit_count())
        out.append((fixed, target, source, c, sign))
    return out


def prove(terms):
    r = max(map(len, terms))
    moves = rules(terms)
    # Exterior bits are included when checking the hard-core rule.
    # The disjointness and signs outside the window are dealt with separately.
    @cache
    def local(p):
        x = sum((a & 1) << i for i, a in enumerate(p))
        y = sum((a >> 1) << i for i, a in enumerate(p))
        v = 0
        for mask, a, b, c, sign in moves:
            if x & mask == a:
                u = (x & ~mask) | b
                if not (u & (u << 1) or u & y):
                    v += c
            if y & mask == b:
                u = (y & ~mask) | a
                if not (u & (u << 1) or u & x):
                    v -= sign * c
        return v

    # Start at the all-zero word and verify every edge, including back edges.
    vertices = {(0,)*(r+1): 0}
    todo = list(vertices)
    edges = 0
    while todo:
        prefix = todo.pop()
        for a in range(3):
            if a & prefix[-1]:
                continue
            p = prefix + (a,)
            suffix = p[1:]
            value = vertices[prefix] + local(p)
            if suffix not in vertices:
                vertices[suffix] = value
                todo.append(suffix)
            if vertices[suffix] != value:
                raise ValueError(("inconsistent potential", p))
            edges += 1
    if len(vertices) != sum(1 for _ in pairs(r+1, range(3))):
        raise ValueError("missed a disjoint vertex")

    # The central site is in x and y. Only translates whose r-site
    # interior covers it can contribute. Check all possible patches.
    patches = 0
    for p in pairs(2*r+1, range(4)):
        if p[r] != 3:
            continue
        patches += 1
        total = sum(local(p[i:i+r+2]) for i in range(r)
                    if 3 not in p[:i] and 3 not in p[i+r+2:])
        if total:
            raise ValueError(("overlap patch", p, total))
    print(f"Disjoint pairs: {len(vertices)} vertices, {edges} potential differences")
    print(f"Overlapping pairs: {patches} zero sums on length {2*r+1} patches")


if __name__ == "__main__":
    data = Path(sys.argv[1]).read_bytes()
    if sha256(data).hexdigest() != "b5e57fee010b43686a2d494dc5e57898011f5be818ce274ca8925aa30e91980a":
        raise ValueError("use minus.json at the pinned revision in the README")
    prove(json.loads(data)["terms"])
    print("Forward charge commutes at -1 on every cycle of length ≥ 11. Reflection follows by symmetry.")
