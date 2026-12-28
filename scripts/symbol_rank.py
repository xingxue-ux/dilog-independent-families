"""Exact rational symbol ranks for the rational dilogarithm rank criterion.

This is a standalone mirror of the definitions in
siqiliu-tsinghua/Li2Transcendental (commit 9b1b8681):

  Li2Project/Arithmetic/Valuation.lean   vp
  Li2Project/Arithmetic/OddPrime.lean    commCoeff
  Li2Project/Arithmetic/Symbol.lean      liSymbol

Definitions (all exact, no floating point):

    vp(p, q)        p-adic valuation of q in Q  (vp(p, 0) = 0 by convention)
    commCoeff(r,p,q) = vp(r, q) * vp(p, 1-q) - vp(p, q) * vp(r, 1-q)
    liSymbol(q)(r,p) = commCoeff(r, p, q)

For a finite tuple of rationals q_1,...,q_n the number

    symbol_rank(q_1,...,q_n) = dim_Q span{ liSymbol(q_i) }

is, by Li2Transcendental's rank criterion, the transcendence degree over any
field F with logField <= F <= pairLogsField of the field obtained by adjoining
the chosen dilogarithm branches at the q_i, and the family

    {pi, G} U {log p : p prime} U { Li2^{(b_i)}(q_i) }

is algebraically independent over Qbar iff liSymbol(q_1),...,liSymbol(q_n) are
Q-linearly independent.
"""

from __future__ import annotations

from fractions import Fraction
from math import gcd
from typing import Iterable

from sympy import factorint


def vp(p: int, q) -> int:
    """Valuation v_p(q) for a rational q; v_p(0) is defined to be 0."""
    q = Fraction(q)
    if q == 0:
        return 0
    n = abs(q.numerator)
    d = q.denominator
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    while d % p == 0:
        d //= p
        e -= 1
    return e


def symbol_vec(q) -> dict[tuple[int, int], int]:
    """The finitely supported integer vector liSymbol(q) on pairs of primes."""
    q = Fraction(q)
    primes = set()
    for x in (q, 1 - q):
        if x == 0:
            continue
        primes |= set(factorint(abs(x.numerator)))
        primes |= set(factorint(x.denominator))
    vec: dict[tuple[int, int], int] = {}
    for r in primes:
        for p in primes:
            v = vp(r, q) * vp(p, 1 - q) - vp(p, q) * vp(r, 1 - q)
            if v:
                vec[(r, p)] = v
    return vec


def add_scaled(a: dict, b: dict, c) -> dict:
    """a + c*b for sparse dicts over Q (values are Fraction-compatible)."""
    out = {k: Fraction(v) for k, v in a.items()}
    for k, v in b.items():
        nv = out.get(k, Fraction(0)) + Fraction(c) * Fraction(v)
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def rank(vectors: Iterable[dict]) -> int:
    """Exact Q-rank of a list of sparse rational vectors."""
    basis: list[tuple[tuple[int, int], dict]] = []
    for v in vectors:
        w = {k: Fraction(x) for k, x in v.items() if x != 0}
        for piv, b in basis:
            if piv in w:
                c = w[piv] / b[piv]
                for k, x in b.items():
                    nv = w.get(k, Fraction(0)) - c * x
                    if nv == 0:
                        w.pop(k, None)
                    else:
                        w[k] = nv
        if w:
            piv = min(w)
            c = w[piv]
            w = {k: x / c for k, x in w.items()}
            basis.append((piv, w))
    return len(basis)


def symbol_rank(qs: Iterable) -> int:
    return rank(symbol_vec(q) for q in qs)


def is_reduced_fraction(a: int, b: int) -> bool:
    return 0 < a < b and gcd(a, b) == 1


if __name__ == "__main__":
    # Small self-test.  The zero-locus statement below is
    # Li2Project.Arithmetic.liSymbol_eq_zero_iff.
    zero_set = {Fraction(0), Fraction(1), Fraction(-1), Fraction(1, 2), Fraction(2)}
    for b in range(1, 25):
        for a in range(-2 * b, 2 * b + 1):
            q = Fraction(a, b)
            assert (symbol_vec(q) == {}) == (q in zero_set), q
    print("self-test passed: liSymbol(q) = 0 iff q in {0, 1, -1, 1/2, 2}")
    print("rank(1/3, -1/3) =", symbol_rank([Fraction(1, 3), Fraction(-1, 3)]))
    print("rank(1/5, -1/5) =", symbol_rank([Fraction(1, 5), Fraction(-1, 5)]))
