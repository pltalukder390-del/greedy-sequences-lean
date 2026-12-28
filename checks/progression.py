"""Construct a base-s output automaton for the one-based deviation.

The window algorithm reads one digit at a time and computes the term as
well as both deviations. A standalone Lean implementation with proofs
is in Conjectures/Progressions. The minimized example tables are optional.
"""

from __future__ import annotations

import argparse
import json
from collections import deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
MACHINES = HERE / "machines"


def prefix(s: int, d: int, length: int) -> list[int]:
    """Greedy definition for a nonnegative progression. a[0] = 1."""
    if s < 2 or d < 1 or length < 0:
        raise ValueError("require s >= 2, d >= 1 and length >= 0")
    D = (s - 1) * d
    terms = list(range(1, min(length, D) + 1))
    future = deque()
    for n in range(D, length):
        candidate = terms[-1] + 1
        if future and future[0] == candidate:
            future.popleft()
            candidate += 1
        if future and future[0] <= candidate:
            raise ArithmeticError("two adjacent forbidden positions")
        terms.append(candidate)
        hit = sum(terms[n - D:n + 1:d])
        if hit <= candidate or (future and hit - future[-1] < s):
            raise ArithmeticError("output order")
        future.append(hit)
    return terms[:length]


def bounds(s: int, d: int) -> tuple[int, int]:
    w = s * d
    mass = (s - 1) * d * (d + 1) // 2 + d * (s * (s - 1) * d // 2)
    M = mass + d * w
    return w, M


def sigma_limit(s: int, d: int) -> int:
    if s < 2 or d < 1:
        raise ValueError("require s >= 2 and d >= 1")
    return s * (s - 1) * d // 2 + s - 2


def minimize(rows: list[tuple[int, ...]], outputs: list[int]):
    """Refine the output partition, retaining the initial state at index 0."""
    def partition(values):
        ids = {}
        return [ids.setdefault(x, len(ids)) for x in values]

    classes = partition(outputs)
    while True:
        new = partition((classes[i], *(classes[j] for j in row))
                        for i, row in enumerate(rows))
        if new == classes:
            break
        classes = new
    result = []
    for i, c in enumerate(classes):
        record = [outputs[i], *(classes[j] for j in rows[i])]
        if c == len(result):
            result.append(record)
        elif result[c] != record:
            raise AssertionError("inconsistent quotient")
    return result


def transitions(s: int, d: int):
    """Make a seed and a digit transition without enumerating a state graph."""
    B = sigma_limit(s, d)
    D = (s - 1) * d
    L, R = B // (s - 1) + 1, s * d
    W = L + R + 1
    pack = bytes if B < 256 else tuple
    P = s * (s - 1) * d // 2
    C = s * (s - 1) + (s + 1) * P
    terms = prefix(s, d, s * L + R + 1)
    sig = [i - s * (a - 1 - i) for i, a in enumerate(terms)]
    if min(sig) < 0 or max(sig) > B:
        raise AssertionError("bad starting bound")

    def seed(p):
        return min(p, L), pack(sig[max(0, i)] for i in range(p - L, p + R + 1))

    def children(p, block):
        if p < L:
            return [seed(s * p + r) for r in range(s)]
        # For v in [-L,R-D], compute rho(p+v) - s*p in parent coordinates.
        thresholds = []
        for j in range(W - D):
            t = s * s * (j - L) + C - sum(block[j:j + D + 1:d])
            if t % s or (thresholds and t // s <= thresholds[-1]):
                raise AssertionError("rank identity")
            thresholds.append(t // s)
        expanded = []
        j = 0
        for u in range(-L, R + s):
            while j < len(thresholds) and thresholds[j] <= u:
                j += 1
            if not 0 < j < len(thresholds):
                raise AssertionError("the scan needs a wider window")
            expanded.append(u - s * (j - L))
        if min(expanded) < 0 or max(expanded) > B:
            raise AssertionError("sigma bound")
        child = pack(expanded)
        return [(L, child[r:r + W]) for r in range(s)]

    return L, R, seed(0), children


def window_values(s: int, d: int, n: int) -> tuple[int, int, int]:
    """Return (a(n), Delta(n), Lambda(n)) for a one-based input."""
    if n < 1:
        raise ValueError("the index must be positive")
    L, _, state, children = transitions(s, d)
    digits = []
    m = n
    while m:
        m, r = divmod(m, s)
        digits.append(r)
    for r in reversed(digits):
        state = children(*state)[r]
    block = state[1]
    delta = block[L - 1] // s
    P = s * (s - 1) * d // 2
    total = (s + 1) * P - s - sum(block[L - 1 + i*d] for i in range(s))
    if total % s:
        raise AssertionError("nonintegral deviation")
    return ((s + 1) * n - 1) // s - delta, delta, total // s


def machine(s: int, d: int, max_states: int = 500000) -> dict:
    """Enumerate reachable windows and minimize for the Delta output only."""
    L, R, initial, children = transitions(s, d)
    B = sigma_limit(s, d)
    windows = [initial]
    indices = {windows[0]: 0}
    rows = []
    for w in windows:
        row = []
        for v in children(*w):
            if v not in indices:
                if len(windows) >= max_states:
                    raise MemoryError(f"more than {max_states} windows, use a smaller example")
                indices[v] = len(windows)
                windows.append(v)
            row.append(indices[v])
        rows.append(tuple(row))
    if rows[0][0] != 0:
        raise AssertionError("leading zeros")

    outputs = [v[1][L-1] // s for v in windows]
    states = minimize(rows, outputs)
    return {"s": s, "d": d, "initial": 0, "sigma_bound": B, "left": L, "right": R,
            "window_count": len(windows),
            "columns": ["output", *[f"digit_{i}" for i in range(s)]], "states": states}


def evaluate(M: dict, n: int) -> int:
    if n < 0:
        raise ValueError("index must be nonnegative")
    digits = []
    state = M["initial"]
    while n:
        n, r = divmod(n, M["s"])
        digits.append(r)
    for r in reversed(digits):
        state = M["states"][state][1 + r]
    return M["states"][state][0]


def term(M: dict, n: int) -> int:
    if n < 1:
        raise ValueError("terms use indices n >= 1")
    s = M["s"]
    return ((s + 1) * n - 1) // s - evaluate(M, n)


def filename(s: int, d: int) -> Path:
    return MACHINES / f"s{s}_d{d}.json"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("s", type=int)
    parser.add_argument("d", type=int)
    parser.add_argument("n", type=int, help="one-based term index")
    parser.add_argument("--window", action="store_true", help="ignore stored automata")
    args = parser.parse_args()
    s, d, n = args.s, args.d, args.n
    if s < 2 or d < 1 or n < 1:
        parser.error("require s >= 2, d >= 1, n >= 1")
    p = filename(s, d)
    if p.exists() and not args.window:
        M = json.loads(p.read_text(encoding="utf-8"))
        if (M["s"], M["d"]) != (s, d):
            raise ValueError("wrong automaton labels")
        print(f"states = {len(M['states'])}")
        a, delta = term(M, n), evaluate(M, n)
        bias = sum(term(M, n + j*d) for j in range(s)) - (s + 1)*n
    else:
        print("method = window")
        a, delta, bias = window_values(s, d, n)
    print(f"delta({n}) = {delta}")
    print(f"Lambda({n}) = {bias}")
    print(f"a({n}) = {a}")


if __name__ == "__main__":
    main()
