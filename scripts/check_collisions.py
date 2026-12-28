"""Finite checks used in sections 3, 4 and 10 of paper 12.

Run with Python 3.10 or later. Uses the machine in checks/machines, whose rows
are compared with the packed Lean data by checks/check_index.py. This script is
a companion to the written proof and is outside the Lean axiom audit.
"""

from collections import Counter
from itertools import pairwise
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
M = json.loads((ROOT / "checks/machines/index89.json").read_text(encoding="utf-8"))["states"]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def expand(w):
    return tuple(q for s in w for q in M[s][1:])


def outputs(w):
    return [i for i, s in enumerate(w) if M[s][0]]


def f(points, i):
    return points[i]-2*points[i+1]+2*points[i+2]+points[i+3]


def printed_data():
    """Cross-check reported finite data against the actual source tables."""
    src = (ROOT / "paper/enumeration.tex").read_text(encoding="utf-8")
    rows = re.findall(r"\\textcolor\{accent\}\{(\d+)\}&(\d+)&(\d+)&(\d+)", src)
    require(len(rows) == 89 and {int(i) for i, *_ in rows} == set(range(89)), "printed states")
    require(all(M[int(i)] == list(map(int, row)) for i, *row in rows), "printed transitions")
    poly = (ROOT / "Conjectures/Index/EigenData.lean").read_text(encoding="utf-8")
    first = src.split("c_{11})&=(")[1].split(")")[0]
    last = src.split("c_{23})&=(")[1].split(")")[0]
    require("[" + first + "," + last + "]" in poly, "printed polynomial")
    require(r"\(31,9,2,0\)" in src, "printed coverage counts")
    require(r"\((1,2,1,1)\)&164" in src and r"\((2,3,1,2)\)&8" in src, "printed collisions")
    print("Matched the printed transition and collision tables and polynomial coefficients.")


def initial():
    w = (0,)
    for _ in range(14):
        w = expand(w)
    require(set(w) == set(range(89)), "reachability")
    a = outputs(w)
    require(a[29:31] == [41, 44], "gap of three")
    require([f(a, i) for i in range(4)] == [7, 9, 11, 14], "small targets")
    require(2*a[4]+5 >= 15, "unseen small targets")
    require((f(a, 28), f(a, 29)) == (91, 89), "order inversion")
    require(a[8:13] == [12, 13, 15, 16, 17] and a[38:43] == [54, 56, 59, 60, 62],
            "example witnesses")
    require(sum(x < 1872 for x in a) == 1329 and sum(x < 1920 for x in a) == 1366,
            "initial boundary interval")


def collisions():
    seen = {(0, 1, 2)}
    pending = list(seen)
    while pending:
        row = expand(pending.pop())
        for offset in range(2):
            triple = row[offset:offset+3]
            if triple not in seen:
                seen.add(triple)
                pending.append(triple)
    require(len(seen) == 183, "unexpected triple count")
    counter = Counter()
    for w in sorted(seen):
        letters = expand(expand(expand(w)))
        for d in range(8):
            j = outputs(letters[d:d+15])
            require(j[0] < 3 and all(b-a <= 3 for a, b in pairwise(j)), (w, d))
            for t in (15, 16):
                hits = [i for i, x in enumerate(j) if x <= 5 and f(j, i) == t]
                require(len(hits) <= 2, (w, d, t))
                if len(hits) == 2:
                    i, h = hits
                    gaps = tuple(b-a for a, b in pairwise(j[i:h+4]))
                    counter[h-i, gaps] += 1
    require(counter == {(1, (1, 2, 1, 1)): 164, (1, (2, 3, 1, 2)): 8}, counter)
    for (step, pattern), n in sorted(counter.items()):
        print(f"Index distance {step}, gaps {pattern}, {n} matching tests.")


def growth():
    loss = [3-4*bit for bit, _, _ in M]
    for _ in range(17):
        loss = [loss[l]+loss[r] for _, l, r in M]
    z = {i for i, x in enumerate(loss) if x == 0}
    require(z == {35, 40, 45, 46, 53} and min(loss) == 0 and max(loss) == 10248, z)
    words = [str(bit) for bit, _, _ in M]
    missing = []
    for k in range(1, 13):
        words = [words[l]+words[r] for _, l, r in M]
        if k == 3:
            require(all(words[i] == "01110111" for i in z), "periodic descendants")
        if k >= 9:
            missing.append(sum(i not in z and "101001101" not in w for i, w in enumerate(words)))
    require(missing == [31, 9, 2, 0], missing)
    print(f"Nonzero states missing the second pattern after 9 to 12 steps: {missing}.")


if __name__ == "__main__":
    printed_data()
    initial()
    collisions()
    growth()
