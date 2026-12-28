"""Build and independently verify sample automata and arithmetic-progression data."""

from __future__ import annotations

import argparse
import csv
from functools import lru_cache
import io
import json
from itertools import islice
from pathlib import Path

from greedy import generate
from progression import (
    bounds, evaluate, filename, machine, prefix, sigma_limit, term, window_values,
)

HERE = Path(__file__).resolve().parent
SAMPLES = [(2, 2), (2, 4), (2, 8), (2, 36), (3, 3)]
TABLE = [(2, d) for d in (1, 2, 3, 4, 8, 16, 32, 36, 40, 64, 100, 256, 1000)]
TABLE += [(3, 3), (3, 6), (4, 2), (4, 4), (5, 10), (7, 7)]
BIG = (10**30, 10**60 + 17, 2**240 - 1, 3**150 + 123456)


def independent(s: int, d: int):
    """Distant terms by inverse thresholds, with no DFA state or window update."""
    D = (s - 1) * d
    P = s * D // 2
    B = sigma_limit(s, d)
    seed = prefix(s, d, 4 * (D + B + s))

    @lru_cache(maxsize=None)
    def eta(n):
        if n < len(seed):
            return seed[n] - n - 1
        # |n - s*eta(n)| <= B, so the first failing threshold lies here.
        lo, hi = max(0, (n - B) // s), (n + B) // s + 1
        if hi + D >= n:
            raise AssertionError("recursive descent")
        while lo < hi:
            i = (lo + hi) // 2
            rho = (s - 1) * (i + 1) + P + sum(eta(i + j * d) for j in range(s))
            if rho <= n:
                lo = i + 1
            else:
                hi = i
        return lo

    return lambda k: k + eta(k - 1)


def test_block(s, d, size):
    w, M = bounds(s, d)
    D = (s - 1) * d
    a = prefix(s, d, size + w + 2)
    c = tuple(int(i % d == 0) for i in range(D+1))
    if a[:D + 256] != list(islice(generate(c), D + 256)):
        raise AssertionError(("greedy", s, d))
    rank = [sum(a[i:i + D + 1:d]) - (i + 1) for i in range(size + d)]
    bias = [rank[i] - s * (i + 1) for i in range(size)]
    eta = [x - i - 1 for i, x in enumerate(a)]
    delta = [i // s - eta[i] for i in range(size)]
    block = sum(rank[:d])
    start = block
    P = s * (s - 1) * d // 2
    B = sigma_limit(s, d)
    if bias[0] != P - 1 or delta[B] != B // s:
        raise AssertionError(("maxima", s, d))
    for k in range(size):
        if not M - start <= block <= start:
            raise AssertionError(("block", s, d, k))
        if not 0 <= bias[k] <= P - 1 or not 0 <= k - s*eta[k] <= B:
            raise AssertionError(("bounds", s, d, k))
        if s == 2 and not (d - 2 <= 2*bias[k] and 0 <= 2*delta[k] <= d):
            raise AssertionError(("two", d, k))
        if s >= 3 and 2*bias[k] < (s-1)*(d-1):
            raise AssertionError(("many", s, d, k))
        if (s, d) == (3, 3) and not 3 <= bias[k] <= 8 - k % 3:
            raise AssertionError(("triple", k))
        block += rank[k + d] - rank[k] - w
    if (s, d) == (3, 3) and (bias[0], bias[6]) != (8, 3):
        raise AssertionError("sharp endpoints")
    for k in (1, d+1, B+1, 4321, size):
        if window_values(s, d, k) != (a[k-1], delta[k-1], bias[k-1]):
            raise AssertionError(("window", s, d, k))
    return dict(s=s, d=d, indices=size, min_Lambda=min(bias), max_Lambda=max(bias),
                min_Delta=min(delta), max_Delta=max(delta))


def compare_or_save(path: Path, data: str, update: bool):
    if update:
        path.parent.mkdir(exist_ok=True)
        path.write_text(data, encoding="utf-8", newline="\n")
    elif path.read_text(encoding="utf-8") != data:
        raise AssertionError(f"Unexpected data in {path.name}")


def check_machine(s, d, update):
    M = machine(s, d, max_states=500000)
    # One row per state, starting with state 0.
    rows = M.pop("states")
    payload = json.dumps(M, ensure_ascii=False, indent=2)[:-2]
    payload += ',\n  "states": [\n    ' + ',\n    '.join(
        json.dumps(row, separators=(",", ":")) for row in rows) + '\n  ]\n}\n'
    M = json.loads(payload)
    if M["states"] != rows:
        raise AssertionError("serialization")
    if evaluate(M, 0) != 0 or rows[0][1] != 0:
        raise AssertionError("leading zero")
    size = 131072
    for k, x in enumerate(prefix(s, d, size), 1):
        if term(M, k) != x:
            raise AssertionError(("term", s, d, k))
    via_inverse = independent(s, d)
    for n in BIG:
        a, delta, bias = window_values(s, d, n)
        if a != term(M, n) or a != via_inverse(n) or delta != evaluate(M, n):
            raise AssertionError(("distant", s, d, n))
        if bias != sum(via_inverse(n + i*d) for i in range(s)) - (s+1)*n:
            raise AssertionError(("distant", s, d, n))
    compare_or_save(filename(s, d), payload, update)
    print(f"({s},{d}) {M['window_count']} windows, {len(rows)} states, "
          f"delta(10^30) = {evaluate(M, BIG[0])}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="regenerate CSV and automata")
    args = parser.parse_args()
    output = [test_block(s, d, 100000) for s, d in TABLE]
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=list(output[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(output)
    compare_or_save(HERE / "progressions.csv", buf.getvalue(), args.update)
    print(f"Passed {len(output)} tests of 100000 block sums.")
    for s, d in SAMPLES:
        check_machine(s, d, args.update)
    print(f"Passed {len(SAMPLES)} prefix comparisons and {len(SAMPLES)*len(BIG)} distant terms.")


if __name__ == "__main__":
    main()
