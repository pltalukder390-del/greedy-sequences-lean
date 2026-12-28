"""Independent finite checks for the two counterexamples to Conjecture 1.19.

Use only integer operations. Build the sum of the digit matrices, compute
its full characteristic polynomial from traces, and compare automaton
output against Definition 1.1. The Lean proofs quantify over all inputs.
"""
from __future__ import annotations

import argparse
from itertools import islice
from pathlib import Path
import re

from check_sequences import save
from greedy import generate
from progression import minimize

HIDDEN = (1, 0, 1, 1, 1, 0, 1)
ROOT = Path(__file__).resolve().parents[1]


def machine(c):
    if c == HIDDEN:
        # A human-readable reconstruction of the packed table in State.lean.
        text = (ROOT / "Conjectures/Hidden/State.lean").read_text(encoding="utf-8")
        code = re.search(r"def packed : ℕ :=\s*(0x[0-9a-f]+)", text)
        if not code or len(code[1]) != 77:
            raise ValueError("invalid transition table")
        digits = [int(x, 16) for x in code[1][2:][::-1]]
        if max(digits) > 14:
            raise ValueError("table entry out of range")
        rows = [digits[5*i:5*i+5] for i in range(15)]
        return rows, [int(i not in (0, 8)) for i in range(15)]
    t, u = c
    if u != t or t < 2:
        raise ValueError(c)
    # Reorder states as miss, both, before. The first state reads position 0.
    b = 2*t
    return [[0]+[1]*(b-1), [1]*(t-1)+[2, 0]+[1]*(t-1), [1]*(b-1)+[2]], [0, 1, 1]


def charpoly(rows):
    """Leading coefficient first. Newton's identities, without floating-point rounding."""
    n = len(rows)
    powers = [[int(i == j) for j in range(n)] for i in range(n)]
    coeffs = [1]
    traces = [0]
    for k in range(1, n+1):
        powers = [[sum(powers[j][t] for j in row) for t in range(n)] for row in rows]
        traces.append(sum(powers[j][j] for j in range(n)))
        value = -sum(coeffs[k-i]*traces[i] for i in range(1, k+1))
        if value % k:
            raise AssertionError("non-integral coefficient")
        coeffs.append(value//k)
    return coeffs


def expand(roots):
    coeffs = [1]
    for r in roots:
        coeffs = [x-r*y for x, y in zip(coeffs+[0], [0]+coeffs)]
    return coeffs


def check(c, length):
    rows, out = machine(c)
    b = sum(c)
    roots = ([5, 3, 1, 1, 1, -1, -1, -1, -1]+[0]*6) if c == HIDDEN else [b, 1, -1]
    if charpoly(rows) != expand(roots):
        raise AssertionError("characteristic polynomial")
    if len(minimize(rows, out)) != len(rows):
        raise AssertionError("not minimal")
    a = list(islice(generate(c), length))
    states = bytearray(a[-1]+1)
    i = 0
    for x in range(1, len(states)):
        states[x] = rows[states[x//b]][x%b]
        member = a[i] == x
        if member != bool(out[states[x]]):
            raise AssertionError(("characteristic sequence", c, x))
        if member:
            i += 1
    if len(set(states)) != len(rows):
        raise AssertionError("unreachable state")
    errors = [(b+1)*i - b*x for i, x in enumerate(a, 1)]
    if c == HIDDEN:
        if min(errors) < 0 or max(errors) > 19:
            raise AssertionError("bounded error")
    else:
        upper = lower = 1
        k = 0
        pos = {x: e for x, e in zip(a, errors)}
        while lower <= a[-1]:
            if pos[upper] != 1+k or pos[lower] != 1-k:
                raise AssertionError(("drift", c, k))
            k += 1
            upper = b*b*upper+1
            lower = b*b*lower+b
    return dict(c=" ".join(map(str, c)), base=b, states=len(rows), second=roots[1],
                terms=length, positions=a[-1], min_error=min(errors), max_error=max(errors))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="rewrite spectral.csv")
    args = parser.parse_args()
    vectors = [HIDDEN, *((n, n) for n in (2, 3, 4, 5, 7, 11, 31))]
    samples = [check(c, 100000) for c in vectors]
    save("spectral.csv", samples, args.update)
    print(f"{len(samples)} exact characteristic polynomials, "
          f"{sum(x['positions'] for x in samples):,} membership checks.")
