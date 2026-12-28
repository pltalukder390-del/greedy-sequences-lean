"""Cross-check the formulas using two implementations of Definition 1.1."""

from __future__ import annotations

import argparse
import csv
import itertools
from pathlib import Path

from greedy import Death, Vector, certify, generate, word

HERE = Path(__file__).resolve().parent
CASES = (
    (2,), (1, 1), (-3, 5), (1, -2, 2, 1), (-3, 2, 3),
    (3, 0, -1, 1), (2, -1, 1), (1, -1, 2),
    (-3, -3, 2, 6), (6, 2, -3, -3),
)


def direct(c: Vector, count: int) -> list[int]:
    """Slow implementation. Recompute all completed windows at each step."""
    d = len(c) - 1
    a = list(range(1, d + 1))
    while len(a) < count:
        old = [sum(u * v for u, v in zip(c, a[j:])) for j in range(len(a) - d)]
        p = a[-1] if a else 0
        for x in range(p + 1, p + 2 * len(a) + 3):
            trial = a[len(a) - d:] + [x]
            v = sum(u * v for u, v in zip(c, trial))
            if x not in old and v != x and v not in a:
                a.append(x)
                break
        else:
            return a
    return a


def cross_check() -> int:
    n = 0
    for size in range(1, 5):
        for c in itertools.product(range(-2, 3), repeat=size):
            if not c[0] or not c[-1]:
                continue
            expected = direct(c, 48)
            got = []
            try:
                for x in itertools.islice(generate(c), 48):
                    got.append(x)
            except Death as death:
                if death.args[0] != len(expected):
                    raise AssertionError((c, expected, got))
            if got != expected:
                raise AssertionError((c, expected, got))
            n += 1
    return n


def check_word(e: int, rounds: int) -> dict[str, int]:
    t = 2**e - 2
    P = t + 1
    length = t * P + (e - 2) * 2**(e-1) + 1
    span = 2 * t * P
    pattern = word(e)
    if (len(pattern), sum(pattern), max(pattern), pattern.count(P)) != (
            length, span, P, 2**(e-1)):
        raise AssertionError(("word totals", e))

    # The actual choices depend only on the blocked array. The prediction is
    # consulted after making each choice. Coordinates start at a(0)-1 = 0.
    blocked = bytearray(rounds * span + 1)
    x = 0
    for r in range(rounds):
        for i, gap in enumerate(pattern):
            y = x + 1
            while y < len(blocked) and blocked[y]:
                y += 1
            if y >= len(blocked) or y - x != gap:
                raise AssertionError(("gap", e, r, i, y - x, gap))
            v = x + P * (y - x)
            if v < len(blocked):
                blocked[v] = 1
            x = y
        if x != (r + 1) * span:
            raise AssertionError(("span", e, x))
    return dict(e=e, t=t, length=length, span=span, periods=rounds, gaps_tested=rounds * length)


def save(name: str, rows: list[dict], update: bool) -> None:
    import io
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    path = HERE / name
    if update:
        path.write_text(buf.getvalue(), encoding="utf-8", newline="\n")
    elif path.read_text(encoding="utf-8") != buf.getvalue():
        raise AssertionError(f"Unexpected result in {name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="regenerate both CSV tables")
    args = parser.parse_args()
    print(f"Two definitions agreed on {cross_check()} small coefficient vectors.")
    cases = [certify(c) for c in CASES]
    save("signed.csv", cases, args.update)
    print(f"Checked {len(cases)} signed examples, including early termination.")
    records = [check_word(e, 3) for e in range(2, 13)]
    save("dyadic.csv", records, args.update)
    print(f"Matched {sum(row['gaps_tested'] for row in records):,} gaps for 2 <= e <= 12.")


if __name__ == "__main__":
    main()
