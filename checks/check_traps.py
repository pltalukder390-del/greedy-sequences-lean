"""Generate short periodicity certificates for the signed vectors of Sections 3.6–3.7.

Exhaustive over coefficient vectors of the stated size and minimum.
A failed finite-prefix search says nothing about eventual periodicity.
Positive certificates are also submitted to the Lean verifier.
"""

from __future__ import annotations

import argparse
from itertools import islice

from check_sequences import save
from greedy import Death, generate


def vectors(size, low):
    def extend(prefix, rest, total):
        if rest == 1:
            if total and min(*prefix, total) == low:
                yield (*prefix, total)
            return
        for x in range(low, total-low*(rest-1)+1):
            if prefix or x:
                yield from extend((*prefix, x), rest-1, total-x)
    yield from extend((), size, 2)


def verify(c, a, j, h, q):
    """Find the first M in the available prefix meeting the certificate criteria."""
    s, d = sum(c), len(c)-1
    if j < 0 or h < 1 or q <= 0 or s < 2:
        return None

    def term(i):
        return a[i] if i < j else a[j+(i-j) % h] + q*((i-j)//h)

    def forbidden(k):
        return sum(z*term(k+i) for i, z in enumerate(c))

    if any(term(i) != x for i, x in enumerate(a)):
        return None
    occupied = {term(j+t) % q for t in range(h)}
    images = {forbidden(j+t) % (s*q) for t in range(h)}
    if any((r % q in occupied) == (r in images) for r in range(s*q)):
        return None
    old = max(forbidden(i) for i in range(j+h))
    for M in range(j+h, len(a)-d-h+1):
        if term(M+d-1) < old:
            continue
        if all(forbidden(i) + c[-1]*(x-term(i+d)) > x
               for i in range(M, M+h)
               for x in range(term(i+d-1)+1, term(i+d)+1)):
            return M
    return None


def search(c, length=448, max_period=48):
    a = list(islice(generate(c), length))
    gaps = [y-x for x, y in zip(a, a[1:])]
    for h in range(1, max_period+1):
        if gaps[-160:] != gaps[-160-h:-h]:
            continue
        j = 1+next((i for i in range(len(gaps)-1-h, -1, -1) if gaps[i] != gaps[i+h]), -1)
        q = a[j+h]-a[j]
        M = verify(c, a, j, h, q)
        if M is not None:
            return dict(c=" ".join(map(str, c)), j=j, h=h, q=q, M=M,
                        terms=" ".join(map(str, a[:j+h])))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="refresh traps.csv and trap-cases.csv")
    args = parser.parse_args()
    rows, cases = [], []
    for low in (-1, -2, -3):
        for size in range(2, 7):
            total = dead = periodic = 0
            for c in vectors(size, low):
                total += 1
                try:
                    result = search(c)
                except Death:
                    dead += 1
                    continue
                if result is not None:
                    cases.append(result)
                    periodic += 1
            rows.append(dict(minimum=low, size=size, vectors=total, deaths=dead,
                             periodic=periodic, undecided=total-dead-periodic))
        group = rows[-5:]
        print(f"minimum {low}: {sum(x['vectors'] for x in group):,} vectors, "
              f"{sum(x['deaths'] for x in group)} deaths, "
              f"{sum(x['periodic'] for x in group)} certified periods.", flush=True)
    save("traps.csv", rows, args.update)
    save("trap-cases.csv", cases, args.update)


if __name__ == "__main__":
    main()
