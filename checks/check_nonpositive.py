"""Find quiet repetitions and finite deaths for small zero-sum coefficient vectors."""
from __future__ import annotations

import argparse
from itertools import product

from check_sequences import save
from greedy import Death, generate


def vectors(size: int, radius: int):
    for prefix in product(range(-radius, radius+1), repeat=size-1):
        last = -sum(prefix)
        if prefix[0] and last and abs(last) <= radius:
            yield prefix + (last,)


def classify(c, limit=2000):
    """Use finite conditions; an expired search is reported as unresolved."""
    d = len(c)-1
    x = list(range(1, d+1))
    stream = generate(c)
    for i in range(d):
        if next(stream) != x[i]:
            raise AssertionError(("initial", c))
    seen = {}
    height = 0
    for k in range(limit+1):
        key = tuple(y-x[k] for y in x[k:])
        if key in seen:
            n = seen[key]
            return "cycle", n, k, x[k]-x[n], x
        p = x[-1]
        base = sum(u*v for u, v in zip(c[:-1], x[k:]))
        try:
            y = next(stream)
        except Death as death:
            if death.args != (k+d,) or c[-1] != 1 or base:
                raise AssertionError(("death", c, k))
            return "death", -1, k, 0, x
        value = base+c[-1]*y
        # The maximum of an affine function on integer trials occurs at an endpoint.
        if max(height, value, base+c[-1]*(p+1)) <= p:
            seen[key] = k
        else:
            seen.clear()
        height = max(height, value)
        x.append(y)
    return "unknown", -1, -1, 0, x


def census(size, radius, cases):
    table = []
    for c in vectors(size, radius):
        kind, n, m, span, a = classify(c)
        if kind == "cycle":
            it = generate(c)
            for i in range(m+2*(m-n)+size):
                y = next(it)
                if i >= m and y != a[n+(i-n) % (m-n)] + (i-n)//(m-n)*span:
                    raise AssertionError(("repetition", c, n, m, i))
        table.append((kind, n, m, span, c))
        if kind != "unknown":
            cases.append(dict(c=" ".join(map(str, c)), result=kind, n=n, m=m, span=span,
                              terms=" ".join(map(str, a))))
    survivors = [x for x in table if x[0] == "cycle"]
    deaths = [x for x in table if x[0] == "death"]
    winner = max(survivors, key=lambda x: x[2]-x[1])
    return dict(size=size, radius=radius, vectors=len(table), cycles=len(survivors),
                deaths=len(deaths), unknown=len(table)-len(survivors)-len(deaths),
                largest_gap_word=winner[2]-winner[1],
                max_m=max(x[2] for x in survivors), example=" ".join(map(str, winner[-1])))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="rewrite the two census files")
    args = parser.parse_args()
    cases = []
    samples = [census(size, 3, cases) for size in range(2, 7)]
    save("zero.csv", samples, args.update)
    save("zero-cases.csv", cases, args.update)
    print("Small zero-sum vectors. "
          f"{sum(r['cycles'] for r in samples):,} quiet repetitions, "
          f"{sum(r['deaths'] for r in samples):,} deaths, "
          f"{sum(r['unknown'] for r in samples):,} undecided.")
