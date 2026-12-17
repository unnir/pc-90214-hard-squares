"""Recompute the full diagonal certificate in a temporary directory, then compare it."""
import argparse
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

from check_values import read, verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 7))
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    stored = read(sorted((base / "values").glob("*.txt")))
    verify(stored)
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "strip"
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        subprocess.run(compiler + ["-std=c++20", "-O3", "-Wall", "-Wextra",
                                   str(base / "strip.cpp"), "-o", str(binary)], check=True)

        def evaluate(z):
            path = Path(tmp) / f"{z}.txt"
            intervals = [(26, 26), (64, 64)] if z == 136 else [(5, 90)]
            with path.open("w") as out:
                for lo, hi in intervals:
                    subprocess.run([str(binary), str(lo), str(hi), str(z)],
                                   stdout=out, check=True)
            print(f"Finished residue {z}", flush=True)
            return path

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            paths = list(pool.map(evaluate, [12, 79, 44, 31, 16, 136]))
        replayed = read(paths)
        verify(replayed)
        if replayed != stored:
            for index in sorted(set(stored) | set(replayed)):
                if replayed.get(index) != stored.get(index):
                    print(index, replayed.get(index), stored.get(index))
            sys.exit("Replay mismatch.")
    print("All 432 rows match, including 1,296 individual array evaluations.")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Use Python without -O so validation checks run.")
    main()
