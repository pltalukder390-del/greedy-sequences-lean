"""Reconstruct the binary recognizer for (1,-2,2,1) and check its certificates.

This is a reproducible discovery and testing script. The Lean proof never
consults the sample, the Python code or the JSON output.
"""

from __future__ import annotations

import argparse
import json
from itertools import takewhile
from pathlib import Path
import re

from greedy import generate
from progression import minimize
from check_sequences import save

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "Conjectures/Index"
COEFF = [1, 0, 0, -2, -3, 0, -10, -3, -2, -3, 11, -2, 18, 12, -8, 9, -1, -12,
         -8, -1, -1, 5, 1, -6]
SAMPLE = (1, 2, 6, 7, 8, 10, 17, 100, 1000, 10**4, 10**5, 10**6, 10**10,
          10**20, 10**30, 2**240-1, 10**100, 10**120-1)


def reconstruct():
    """Infer a finite table, then hold out most positions for a separate test."""
    stop = 2**20
    train = 220000
    terms = list(takewhile(lambda x: x < stop, generate((1, -2, 2, 1))))
    marks = bytearray(stop)
    for n in terms:
        marks[n] = 1

    def key(i):
        return i if i < 10 else bytes(marks[i-10:i+5])

    states = {}
    rows = []
    outputs = []

    def number(i):
        return states.setdefault(key(i), len(states))

    for n in range(train):
        j = number(n)
        dest = number(2*n), number(2*n+1)
        if j == len(rows):
            rows.append(dest)
            outputs.append(marks[n])
        else:
            assert rows[j] == dest and outputs[j] == marks[n]
    assert len(rows) == len(states)
    m = minimize(rows, outputs)
    assert len(m) == 89
    q = bytearray([0])
    while len(q) < stop:
        q = bytearray(j for s in q for j in m[s][1:])
    assert bytearray(m[s][0] for s in q) == marks
    assert max(y-x for x, y in zip(terms, terms[1:])) == 3
    assert set(q[:2**14]) == set(range(89))
    print(f"Rebuilt {len(rows)} raw states and {len(m)} minimal states, "
          f"matched all {stop:,} positions ({len(terms):,} terms).")
    return m, terms


def expand(m, states):
    return tuple(j for s in states for j in m[s][1:])


def packed(values, width, bias=0):
    assert all(0 <= x+bias < 2**width for x in values)
    return sum((x+bias) << (width*j) for j, x in enumerate(values))


def verify_machine(m):
    src = (SRC / "State.lean").read_text(encoding="utf-8")
    assert f"def edges : ℕ := {hex(packed(expand(m, range(len(m))), 8))}" in src
    assert f"def outputs : ℕ := {hex(packed([s[0] for s in m], 1))}" in src
    triples = {(0, 1, 2)}
    while True:
        nxt = {expand(m, w)[d:d+3] for w in triples for d in (0, 1)}
        if nxt <= triples:
            break
        triples.update(nxt)
    expected = {tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+),(\d+)\)", src)}
    assert triples == expected and len(triples) == 183
    for w in triples:
        block = expand(m, expand(m, expand(m, w)))
        for d in range(8):
            v = [m[s][0] for s in block[d:d+15]]
            selected = [i for i, x in enumerate(v) if x]
            assert selected[0] <= 2
            hits = set()
            for i, x in enumerate(selected):
                if x <= 5:
                    a, b, c, z = selected[i:i+4]
                    hits.add(a - 2*b + 2*c + z)
            for z in (15, 16):
                start = block[d+z//2]
                assert (z in hits) == (m[m[start][1+z%2]][0] == 0)
    print(f"Checked {len(triples)} triples at all eight offsets.")


def vector_rows(file):
    src = (SRC / file).read_text(encoding="utf-8")
    return {int(k): int(body, 16) for k, body in re.findall(
        r"\| (\d+) => (0x[0-9a-f]+)", src)}


def certify_growth(m):
    def step(v):
        return [v[l]+v[r] for _, l, r in m]

    levels = [[3-4*bit for bit, _, _ in m]]
    for _ in range(24):
        levels.append(step(levels[-1]))
    assert {i: packed(v, 16, 4) for i, v in enumerate(levels[:19])} == vector_rows("Weights.lean")
    assert levels[17][0] == 10248
    assert all(0 <= a <= 10248 and 3*a <= 2*b and 10*b <= 19*a
               for a, b in zip(levels[17], levels[18]))
    lead = [(x-y)//4 for x, y in zip(levels[24], levels[23])]
    assert all(5*x <= a <= 7*x for x, a in zip(levels[17], lead))
    out = {}
    row = lead
    for k, c in enumerate(COEFF[1:]):
        assert all(abs(x) <= 14*a and (k > 6 or x >= 0) for x, a in zip(row, lead))
        out[k] = packed(row, 24, 10**6)
        row = [x+c*a for x, a in zip(step(row), lead)]
    assert not any(row)
    assert out == vector_rows("EigenData.lean")
    assert str(COEFF).replace(" ", "") in (SRC / "EigenData.lean").read_text(encoding="utf-8")
    a, b = 1781668504740113, 10**15

    def polynomial_numerator(n):
        return sum(c*n**(23-i)*b**i for i, c in enumerate(COEFF))

    assert polynomial_numerator(a) < 0 < polynomial_numerator(a+1)
    assert (a+1)**6 < 32*b**6
    print("Reconstructed 19 block-weight vectors and 23 polynomial rows with integer arithmetic.")


def invert(m, n):
    """Binary search on the prefix rank. Lean uses a single descent instead."""
    lo, hi = 0, 3*n
    levels = [[bit for bit, _, _ in m]]
    for _ in range(hi.bit_length()):
        levels.append([levels[-1][i]+levels[-1][j] for _, i, j in m])

    def rank(x):
        ans = state = 0
        for k in reversed(range(x.bit_length())):
            _, l, r = m[state]
            if x >> k & 1:
                ans += levels[k][l]
                state = r
            else:
                state = l
        return ans

    while lo < hi:
        mid = (lo+hi)//2
        if rank(mid+1) < n:
            lo = mid+1
        else:
            hi = mid
    assert rank(lo) == n-1 and rank(lo+1) == n
    return lo


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--update", action="store_true", help="regenerate JSON and CSV")
    args = cli.parse_args()
    m, terms = reconstruct()
    verify_machine(m)
    certify_growth(m)
    raw = dict(vector=[1, -2, 2, 1], base=2, initial=0, columns=["bit", "zero", "one"], states=m)
    file = HERE / "machines/index89.json"
    if args.update:
        file.write_text(json.dumps(raw, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")
    assert json.loads(file.read_text(encoding="utf-8")) == raw
    records = [dict(n=n, a=invert(m, n)) for n in SAMPLE]
    for row in records:
        if row["n"] <= len(terms):
            assert row["a"] == terms[row["n"]-1]
    save("index.csv", records, args.update)
    print(f"Validated {len(records)} indices by binary search, up to {max(SAMPLE)}.")


if __name__ == "__main__":
    main()
