"""Executable checks for the signed and dyadic greedy sequence notes.

Standard library only, Python >= 3.10. Indices in all reported results start at 0.
This file computes with integer sets, independently of the Lean declarations.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Iterator

Vector = tuple[int, ...]


class Death(Exception):
    """The trial map is the identity at the given zero-based term index."""


def generate(c: Vector) -> Iterator[int]:
    """Yield the greedy sequence, checking all three exclusion rules."""
    if not c or not c[-1]:
        raise ValueError("A nonempty vector with nonzero last coefficient is required")
    d = len(c) - 1
    prior = set(range(1, d + 1))
    recent = deque(range(1, d + 1), maxlen=d)
    forbidden: set[int] = set()
    yield from range(1, d + 1)
    last = d
    prefix = c[:-1]
    while True:
        base = sum(u * v for u, v in zip(prefix, recent))
        if c[-1] == 1 and base == 0:
            raise Death(len(prior))
        x = last + 1
        while True:
            v = base + c[-1] * x
            if x not in forbidden and v != x and v not in prior:
                break
            x += 1
        if x - last > 2 * len(prior) + 2:
            raise AssertionError("finite search bound failed")
        recent.append(x)
        prior.add(x)
        forbidden.add(v)
        last = x
        yield x


@dataclass(frozen=True)
class Parameters:
    N: int
    G: int
    L: int
    height: int


def parameters(c: Vector) -> Parameters:
    if sum(c) < 2:
        raise ValueError("the effective gap theorem requires sum(c) >= 2")
    d, C = len(c) - 1, sum(map(abs, c))
    K = (C + 1) * d + 1

    def cutoff(b: int) -> int:
        D = d * (1 + (2 * C + 1) * d * b) + 1
        return 16 * C * D + 8

    N = (8 * d * K * K + 1) * d + K * (cutoff(4 * K) + 1) + 1
    L = cutoff(1) + 1
    return Parameters(N, 8 * N, L, (C + 1) * d * L)


def certify(c: Vector) -> dict[str, int | str]:
    """Check prefix_certificate first, or use the unconditional finite cutoff.

    The returned max_seen is only a statistic for the checked prefix.
    The returned bound is valid for the entire infinite run.
    """
    p = parameters(c)
    d = len(c) - 1
    recent = deque(maxlen=d + 1)
    last = largest = 0
    tag = " ".join(map(str, c))
    try:
        for i, x in enumerate(generate(c)):
            if i:
                largest = max(largest, x - last)
            last = x
            recent.append(x)
            if i >= d and recent[0] > p.height and largest <= p.L:
                return dict(c=tag, result="prefix", last_index=i, last_value=x,
                            max_seen=largest, N=p.N, bound=p.L)
            if i == 2 * p.N:
                return dict(c=tag, result="cutoff", last_index=i, last_value=x,
                            max_seen=largest, N=p.N, bound=p.G)
    except Death as err:
        return dict(c=tag, result="death", last_index=err.args[0] - 1, last_value=last,
                    max_seen=largest, N=p.N, bound="")
    raise AssertionError("unexpected end of generator")


def word(e: int) -> list[int]:
    """G_e in the order printed in Section 6.6, with no Lean recursion."""
    if e < 2:
        raise ValueError("e must be at least two")
    out = []
    for j in range(e - 1):
        ell = (1 << (e - j)) - 2
        q = 1 << j
        u = ([1] * ell + [2]) * (q - 1) + [1] * ell + [ell + 1]
        u.extend([1, ell + 1] * (q - 1))
        out.extend(u * (1 << (e - j - 1)))
    out.extend([2] * ((1 << (e - 1)) - 1))
    return out
