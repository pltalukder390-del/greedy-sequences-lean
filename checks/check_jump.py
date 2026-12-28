"""Check the expanding-jump counterexample by a direct greedy run.

The generator implements Definition 1.1 using only the coefficient vector.
The predicted gaps, jump positions and two endpoint counts are checked
after that computation. No asymptotic claim relies on this finite test.
"""
from __future__ import annotations

import argparse
import itertools

from check_sequences import direct, save
from greedy import generate

VECTOR = (6, -6, 6, -8, -10, 16, -3)
OPENING = (1, 1, 1, 2, 1, 2, 1, 2, 1)
TURN = (3, 1, 1, 1, 2, 1, 2, 1, 3, 2, 1, 1)


def endpoint(r: int) -> tuple[int, int, int]:
    u = 4**r
    return ((112*u - 10 + 12*r)//3, (224*u - 32 + 15*r)//3, 14*u + 1)


def blocks(g: int):
    yield from OPENING
    for _ in range(4*g - 13):
        yield 2
        yield 1
    yield from TURN
    yield 4*g - 3


def check(rounds: int) -> list[dict]:
    initial = direct(VECTOR, 151)
    if initial != list(itertools.islice(generate(VECTOR), 151)):
        raise AssertionError("Two definitions disagree on the initial segment")
    it = generate(VECTOR)
    n = 34
    y = next(itertools.islice(it, n, None))
    g = y - initial[n-1]
    data = []
    for r in range(rounds + 1):
        if (n, y, g) != endpoint(r):
            raise AssertionError((r, n, y, g))
        # n is the zero-based index, so there are n+1 terms through y.
        if 2*(n+1) != y + 3*r + 6 or 13*n != 8*(y-g) + 12*r + 50:
            raise AssertionError(("endpoint identity", r))
        data.append(dict(r=r, index_zero=n, before=y-g, after=y, gap=g,
                         count_before=n, count_after=n+1))
        if r == rounds:
            break
        old = y
        for gap in blocks(g):
            z = next(it)
            n += 1
            if z - y != gap:
                raise AssertionError((r, n, y, z, gap))
            g, y = z-y, z
        if y != 4*old + 37 - 15*r:
            raise AssertionError(("arrival", r))
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="refresh jump.csv")
    args = parser.parse_args()
    rows = check(7)
    save("jump.csv", rows, args.update)
    print(f"Matched {rows[-1]['index_zero'] + 1:,} terms through gap {rows[-1]['gap']:,}.")
