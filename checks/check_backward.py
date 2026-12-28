"""Independent checks for backward pairs, the orbit rule and Pascal coordinates.

Default checks use only Python. With --full the exact forward and inverse
enumerations in orbits.c are both rerun for 2 <= p <= 40. This extra check
requires Clang or GCC and may take several minutes on a desktop CPU.
"""
from __future__ import annotations

import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_sequences import save
from greedy import generate

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def orbit_rows() -> dict[int, tuple[int, int, int]]:
    with (HERE / "orbits.csv").open(encoding="utf-8", newline="") as src:
        rows = list(csv.DictReader(src))
    out = {}
    for row in rows:
        p, steps, length, span = (int(row[k]) for k in ("p", "orbit", "gap_period", "span"))
        if length != 2*steps or not (0 < steps <= 2**(p-2)) or not length < span <= p*length:
            raise AssertionError(row)
        if span+1 > length + 2**(p-1) or (span+1 == 2**p) != (length == 2**(p-1)):
            raise AssertionError(("span bound", p))
        out[p] = (steps, length, span)
    if list(out) != list(range(2, 41)) or len(rows) != 39:
        raise AssertionError("The period table must contain p = 2, ..., 40 in order")
    return out


def greedy_gaps(p: int):
    """Try g=1,2,... until x-(p-1)g is absent. No orbit state is used."""
    seen = set()
    x = 1
    while True:
        seen.add(x)
        g = 1
        while x - (p-1)*g in seen:
            g += 1
        x += g
        yield g


def compose(p: int):
    h = p-1
    start = (1,)*h
    w = start
    while True:
        if len(w) == 1:
            yield h
            yield h+1
            return
        x, y = w[:2]
        yield x
        yield y
        w = w[2:] + (x+1,) + (1,)*(y-1)
        if w == start:
            raise AssertionError(("premature return", p))


def check_orbit(p: int, length: int, span: int) -> None:
    gaps = tuple(compose(p))
    if (len(gaps), sum(gaps), gaps.count(p), gaps[-1]) != (length, span, 1, p):
        raise AssertionError(("composition", p))
    even, odd = gaps[::2], gaps[1::2]
    if sum(odd) != length:
        raise AssertionError(("odd sum", p))
    for k in range(1, p+1):
        if even.count(k) != sum(y > k for y in odd):
            raise AssertionError(("frequency", p, k))
    actual = greedy_gaps(p)
    for r in range(2):
        for i, g in enumerate(gaps):
            if next(actual) != g:
                raise AssertionError(("greedy", p, r, i))
    if p <= 15:
        entries = generate((p, 1-p))
        x = next(entries)
        for i, z in enumerate(islice(entries, 2*length)):
            if z-x != gaps[i % length]:
                raise AssertionError(("three tests", p, i))
            x = z


def pascal(e: int, b: int) -> dict[str, int]:
    """Enumerate all bitwise submasks of each column, independently of Lean."""
    q = 2**e
    p, h = q+b, q+b-1
    length = 3**e + 2*b - 1
    span = (q+1)*h+b
    points = [0] if b else []
    for k in range(1-b, q):
        r = k
        while True:
            points.append(b + r*h + k+b-1)
            if r == 0:
                break
            r = (r-1) & k
    points.sort()
    if len(points) != length or points[0] != 0 or points[-1] != span-p:
        raise AssertionError(("coordinates", e, b))
    actual = greedy_gaps(p)
    for i, start in enumerate(points):
        end = points[i+1] if i+1 < length else span
        if end-start != next(actual) or (end-start == p) != (i+1 == length):
            raise AssertionError(("staircase", e, b, i))
    return dict(e=e, b=b, p=p, length=length, span=span)


def check_c(rows, jobs: int):
    """Compile both traversals. Only the human-readable table is retained."""
    local = ROOT / ".work/tools/lean-4.37.1-windows/bin/clang.exe"
    compiler = str(local) if local.is_file() else shutil.which("clang") or shutil.which("gcc")
    if not compiler:
        raise SystemExit("Install Clang or GCC to use --full")
    flags = [compiler, "-O3"]
    if local.is_file():
        flags += ["-DNO_HEADERS", "-fuse-ld=lld", "-rtlib=compiler-rt"]
    work = ROOT / "tmp"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as d:
        executables = []
        for mode in ("forward", "inverse"):
            binary = Path(d) / (mode + (".exe" if os.name == "nt" else ""))
            extra = ["-DINVERSE"] if mode == "inverse" else []
            subprocess.run([*flags, *extra, "-o", binary, HERE / "orbits.c"], check=True)
            executables.append(binary)

        def one(spec):
            binary, p = spec
            out = subprocess.check_output([binary, str(p)], text=True).splitlines()
            if len(out) != 2 or tuple(map(int, out[1].split(","))) != (p, *rows[p]):
                raise AssertionError((binary.name, p, out))
            return binary.name, p

        tasks = [(binary, p) for p in sorted(rows, key=lambda k: -rows[k][0])
                 for binary in executables]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for binary, p in pool.map(one, tasks):
                if rows[p][0] > 10**9:
                    print(f"Confirmed p={p} with {binary}", flush=True)
    print("All 39 forward and inverse C results agree with orbits.csv.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also rebuild and run both C traversals")
    parser.add_argument("--jobs", type=int, default=4, help="simultaneous C processes")
    parser.add_argument("--update", action="store_true", help="refresh backward.csv")
    args = parser.parse_args()
    rows = orbit_rows()
    small = [*range(2, 22), 26, 32, 33]
    for p in small:
        _, length, span = rows[p]
        check_orbit(p, length, span)
    print(f"Matched two periods by direct greedy gaps for {len(small)} backward pairs.")
    coords = [pascal(e, b) for e in range(1, 13) for b in (0, 1)]
    save("backward.csv", coords, args.update)
    print(f"Matched {sum(t['length'] for t in coords):,} gaps on 24 Pascal grids.")
    if args.full:
        check_c(rows, args.jobs)


if __name__ == "__main__":
    main()
