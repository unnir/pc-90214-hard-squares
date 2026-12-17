"""Independent column recursion on the underlying graphs. No diagonal masks."""
from functools import cache
from pathlib import Path
from check_values import read, p


@cache
def columns(j, shape, i):
    # Bit t+1 represents array row t. Columns need only vertical independence.
    legal = [0]
    for t in range(-1 if i < len(shape) else i-len(shape)+1, j):
        bit = 1 << (t+1)
        if t == -1:
            choices = [int(shape[i] == "Y")]
        elif t == 0 and shape[i] == "Y":
            choices = [0]
        else:
            choices = [0, 1]
        legal = [x | bit*b for x in legal for b in choices if not (b and (x & (bit >> 1)))]
    return legal


def evaluate(j, shape, z):
    # Counts below are exact integers, reducing only the final answer.
    totals = {0: 1}
    for i in range(len(shape) + j-1):
        next_column = {}
        for v in columns(j, shape, i):
            incompatible = v >> 2
            ways = sum(a for u, a in totals.items() if not (incompatible & u))
            if ways:
                next_column[v] = ways * z**v.bit_count()
        totals = next_column
    return sum(totals.values()) % p


def check(limit):
    data = read(sorted((Path(__file__).parent / "values").glob("*.txt")))
    tested = 0
    for (j, z), values in sorted(data.items()):
        if j > limit:
            continue
        for shape, expected in zip(("Y*", "YY*", "Y*Y*"), values):
            value = evaluate(j, shape, z)
            if value != expected:
                raise ValueError((j, shape, z, value, expected))
            tested += 1
    print(f"Direct columns agree for {tested} array counts, j from 5 through {limit}.")


if __name__ == "__main__":
    check(13)
