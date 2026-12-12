#!/usr/bin/env python3
"""Both V orders can be strictly suboptimal at N=1.
This exact check does not test the N→∞ conjecture.
n=3, α=3 log 2, center and observation are both (1,2,3).
"""
from fractions import Fraction
from itertools import permutations
from math import prod


def exact(o):
    # Compute exp(420 * ELBO) without real-number arithmetic.
    total = Fraction()
    out = Fraction(1)
    for s in permutations(o):
        normalizer = prod(
            sum(Fraction(1, 2**abs(i - s[j-1])) for j in o[k:])
            for k,i in enumerate(o)
        )
        q = Fraction(1, 2**sum(abs(i - s[i-1]) for i in o)) / normalizer
        total += q
        assert (420*q).denominator == 1
        out *= normalizer ** int(420*q)
    assert total == 1
    return out


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required.")
    for v in [(2,1,3),(2,3,1)]:
        ratio = exact((1,3,2)) / exact(v)
        assert ratio == Fraction(3**90 * 7**420, 2**1106 * 5**90) > 1
        print(f"(1,3,2) strictly beats {v}")
