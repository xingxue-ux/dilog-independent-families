"""Verification and certificate generation for the dilog-independence note.

Runs:
  (1) exact checks of the symbol/rank machinery (mirrors the Lean definitions);
  (2) exact rank tables for rational families discussed in the paper;
  (3) high-precision numerical checks of the dilogarithm identities used;
  (4) PSLQ sanity checks on supposedly independent families.

Outputs (written next to this script, under ../results/):
  rank_table.json, rank_table.md, verify_log.txt
"""

from __future__ import annotations

import json
import platform
import sys
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path

import mpmath as mp
from sympy import primerange

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from symbol_rank import add_scaled, rank, symbol_rank, symbol_vec, vp  # noqa: E402

RESULTS = HERE.parent / "results"
RESULTS.mkdir(exist_ok=True)

LOG: list[str] = []


def log(msg: str = "") -> None:
    LOG.append(msg)
    print(msg)


def li2(x):
    """The `li2` branch of Li2Project/Analysis/Basic.lean (lower boundary on (1, oo))."""
    return mp.polylog(2, x)


def main() -> int:
    mp.mp.dps = 120
    log("dilog-independent-families verification")
    log(f"python {platform.python_version()}; mpmath {mp.__version__}")
    log()

    # ------------------------------------------------------------------ (1)
    log("== 1. exact symbol/rank machinery ==")
    zero_set = {Fraction(0), Fraction(1), Fraction(-1), Fraction(1, 2), Fraction(2)}
    checked = 0
    for b in range(1, 31):
        for a in range(-2 * b, 2 * b + 1):
            q = Fraction(a, b)
            assert (symbol_vec(q) == {}) == (q in zero_set), q
            checked += 1
    log(f"liSymbol zero-locus checked on {checked} rationals of height <= 60: OK "
        f"(matches Li2Project.Arithmetic.liSymbol_eq_zero_iff)")

    # antisymmetry and identities used in the proof of Theorem D
    for q in [Fraction(1, 3), Fraction(1, 5), Fraction(2, 7), Fraction(-3, 11)]:
        s1, s2 = symbol_vec(q), symbol_vec(-q)
        assert all(s1.get((r, p), 0) == -s1.get((p, r), 0) for r, p in set(s1) | {(p, r) for r, p in s1})
    log("antisymmetry s(q)(r,p) = -s(q)(p,r) checked on samples: OK")

    # ------------------------------------------------------------------ (2)
    log()
    log("== 2. signed-prime working hypothesis: multiplicative independence ==")
    primes8 = list(primerange(2, 30))
    # exhaustive check over small exponents (the paper gives the general proof)
    tuples = [t for t in product(range(-2, 3), repeat=len(primes8)) if any(t)]
    ok = True
    for t in tuples[:200000]:
        prod = Fraction(1)
        for p, e in zip(primes8, t):
            prod *= Fraction(p) ** e
        if prod == 1:
            ok = False
            break
    assert ok
    log(f"for primes {primes8}: no non-trivial product p^e with e in [-2,2] equals 1 "
        f"(exhaustive over first {min(len(tuples), 200000)} tuples): OK")
    log("signs are irrelevant for multiplicative independence of distinct primes (general proof in paper).")

    # ------------------------------------------------------------------ (3a)
    log()
    log("== 3a. ranks of {1/p, -1/p} for odd primes ==")
    rows_prime = []
    for p in primerange(3, 200):
        v1, v2 = symbol_vec(Fraction(1, p)), symbol_vec(Fraction(-1, p))
        r = rank([v1, v2])
        rows_prime.append({"p": p, "rank": r})
        if p <= 37 or r != 2:
            log(f"  p={p}: rank = {r}")
    bad = [row for row in rows_prime if not ((row["p"] == 3 and row["rank"] == 1) or (row["p"] > 3 and row["rank"] == 2))]
    assert not bad, bad
    log(f"checked all odd primes < 200: rank 1 only at p=3, rank 2 for every p>3: OK")

    assert symbol_vec(Fraction(-1, 3)) == add_scaled({}, symbol_vec(Fraction(1, 3)), 2) or \
        all(Fraction(symbol_vec(Fraction(-1, 3)).get(k, 0)) == 2 * Fraction(symbol_vec(Fraction(1, 3)).get(k, 0))
            for k in set(symbol_vec(Fraction(-1, 3))) | set(symbol_vec(Fraction(1, 3))))
    log("identity s(-1/3) = 2 s(1/3) verified exactly: OK")

    # ------------------------------------------------------------------ (3b)
    log()
    log("== 3b. rank-1 pairs {q, -q} among reduced 0 < q < 1 ==")
    for B in (14, 30, 60):
        rank1 = []
        for b in range(2, B + 1):
            for a in range(1, b):
                if gcd(a, b) == 1:
                    q = Fraction(a, b)
                    if rank([symbol_vec(q), symbol_vec(-q)]) == 1:
                        rank1.append(str(q))
        log(f"  denominators <= {B}: rank 1 exactly for {rank1}")
        assert rank1 == ["1/2", "1/3"] or set(rank1) == {"1/2", "1/3"}, rank1

    # ------------------------------------------------------------------ (3c)
    log()
    log("== 3c. showcase rational families ==")
    showcase = [
        ("{1/2}", [Fraction(1, 2)]),
        ("{1/2, 1/3}", [Fraction(1, 2), Fraction(1, 3)]),
        ("{1/3, 2/3}", [Fraction(1, 3), Fraction(2, 3)]),
        ("{1/3, -1/3}", [Fraction(1, 3), Fraction(-1, 3)]),
        ("{1/5, -1/5}", [Fraction(1, 5), Fraction(-1, 5)]),
        ("{1/3, 1/4}", [Fraction(1, 3), Fraction(1, 4)]),
        ("{1/3, 1/5, 1/7, 1/11, 1/13}", [Fraction(1, 3), Fraction(1, 5), Fraction(1, 7), Fraction(1, 11), Fraction(1, 13)]),
        ("{-1/3, -1/5, -1/7, -1/11}", [Fraction(-1, 3), Fraction(-1, 5), Fraction(-1, 7), Fraction(-1, 11)]),
        ("{-1/3, -1/5, 1/7, 1/11}", [Fraction(-1, 3), Fraction(-1, 5), Fraction(1, 7), Fraction(1, 11)]),
        ("{1/2, 1/3, 1/5, 1/7}", [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5), Fraction(1, 7)]),
    ]
    showcase_rows = []
    for label, qs in showcase:
        r = symbol_rank(qs)
        showcase_rows.append({"family": label, "qs": [str(q) for q in qs], "rank": r})
        log(f"  rank {label} = {r}")

    # ------------------------------------------------------------------ (3d)
    log()
    log("== 3d. full rank distribution for pairs {q, -q}, reduced q with denominator <= 14 ==")
    from collections import Counter

    dist = Counter()
    rank1_list = []
    rank2_list = []
    for b in range(2, 15):
        for a in range(1, b):
            if gcd(a, b) == 1:
                q = Fraction(a, b)
                r = rank([symbol_vec(q), symbol_vec(-q)])
                dist[r] += 1
                (rank1_list if r == 1 else rank2_list).append(str(q))
    log(f"  distribution: {dict(dist)}")
    log(f"  rank 1: {', '.join(rank1_list)}")
    log(f"  rank 2 count: {len(rank2_list)}")

    # ------------------------------------------------------------------ (4)
    log()
    log("== 4. numerical identities ==")
    L13 = li2(mp.mpf(1) / 3)
    Lm13 = li2(-mp.mpf(1) / 3)
    L12 = li2(mp.mpf(1) / 2)
    Lm12 = li2(-mp.mpf(1) / 2)
    L14 = li2(mp.mpf(1) / 4)
    lhs = 2 * L13 - Lm13
    rhs = mp.pi ** 2 / 6 - mp.log(3) ** 2 / 2
    log(f"  2 L(1/3) - L(-1/3) = {mp.nstr(lhs, 50)}")
    log(f"  pi^2/6 - (ln 3)^2/2 = {mp.nstr(rhs, 50)}")
    log(f"  |difference|        = {mp.nstr(abs(lhs - rhs), 10)}")
    assert abs(lhs - rhs) < mp.mpf(10) ** (-100)
    log("  => identity verified to > 100 digits: OK")

    # the three identities used in the elementary proof
    checks = [
        ("Landen x=1/2: L(-1/2)+L(1/3) = -1/2 ln^2(3/2)", Lm12 + L13, -mp.log(mp.mpf(3) / 2) ** 2 / 2),
        ("Landen x=1/3: L(-1/3)+L(1/4) = -1/2 ln^2(4/3)", Lm13 + L14, -mp.log(mp.mpf(4) / 3) ** 2 / 2),
        ("duplication: L(1/4) = 2(L(1/2)+L(-1/2))", L14, 2 * (L12 + Lm12)),
        ("L(1/2) = pi^2/12 - 1/2 ln^2 2", L12, mp.pi ** 2 / 12 - mp.log(2) ** 2 / 2),
    ]
    for name, a, b in checks:
        d = abs(a - b)
        log(f"  {name}: |diff| = {mp.nstr(d, 10)}")
        assert d < mp.mpf(10) ** (-100)
    log("  all identities used in the elementary proof verified to > 100 digits: OK")

    # branch convention check: mpmath's Li2(2) equals the Lean `li2 2`
    mp2 = li2(mp.mpf(2))
    lean_li2_2 = mp.pi ** 2 / 4 - 1j * mp.pi * mp.log(2)
    log(f"  polylog(2, 2) = {mp.nstr(mp2, 30)}")
    log(f"  Lean li2(2) = pi^2/4 - i pi ln 2 = {mp.nstr(lean_li2_2, 30)}; |diff| = {mp.nstr(abs(mp2 - lean_li2_2), 10)}")
    assert abs(mp2 - lean_li2_2) < mp.mpf(10) ** (-100)
    log("  branch convention matches Li2Project.Analysis.Basic.lean li2: OK")

    # ------------------------------------------------------------------ (5)
    log()
    log("== 5. PSLQ sanity checks (heuristic only; no relation is not a proof) ==")
    G = mp.catalan
    # mpmath.pslq needs real inputs; use real-valued dilogarithms (arguments <= 1)
    # and the imaginary parts of the cut values at 2, 3 (which are -pi log p).
    Lq = lambda a, b: li2(mp.mpf(a) / mp.mpf(b))
    fams = {
        "[1, pi, G, L(1/3), L(1/5), L(1/7)]": [mp.mpf(1), mp.pi, G, Lq(1, 3), Lq(1, 5), Lq(1, 7)],
        "[1, pi, G, L(-2), L(1/3), L(1/5)]": [mp.mpf(1), mp.pi, G, Lq(-2, 1), Lq(1, 3), Lq(1, 5)],
        "[1, pi, G, L(1/2), L(1/3), L(1/4)]": [mp.mpf(1), mp.pi, G, Lq(1, 2), Lq(1, 3), Lq(1, 4)],
        "[1, pi, G, L(-1/2), L(-1/3), L(-1/5)]": [mp.mpf(1), mp.pi, G, Lq(-1, 2), Lq(-1, 3), Lq(-1, 5)],
        "[1, pi, G, Im L(2), Im L(3), Im L(5)]": [mp.mpf(1), mp.pi, G,
                                                   li2(mp.mpf(2)).imag, li2(mp.mpf(3)).imag, li2(mp.mpf(5)).imag],
    }
    pslq_results = {}
    for name, vec in fams.items():
        rel = mp.pslq(vec, maxcoeff=10 ** 6, maxsteps=1000)
        pslq_results[name] = None if rel is None else [int(x) for x in rel]
        log(f"  PSLQ {name}: {'no relation found' if rel is None else rel}")

    # ------------------------------------------------------------------ outputs
    table = {
        "source_repo": "siqiliu-tsinghua/Li2Transcendental",
        "commit": "9b1b8681fc28c2817712f312f75ec0d5346491e8",
        "odd_prime_pair_ranks": rows_prime,
        "showcase": showcase_rows,
        "pair_distribution_denom_le_14": dict(dist),
        "rank1_pairs_denom_le_14": rank1_list,
        "pslq": pslq_results,
    }
    (RESULTS / "rank_table.json").write_text(json.dumps(table, indent=2, ensure_ascii=False), encoding="utf-8")

    md = []
    md.append("# 秩表证书（由 scripts/verify.py 生成）\n")
    md.append("记号：$s(q)=\\mathrm{liSymbol}(q)$；秩为 $\\mathbb{Q}$-线性秩；"
              "对 $F$ 满足 $\\mathrm{logField}\\le F\\le \\mathrm{pairLogsField}$，"
              "$\\mathrm{trdeg}_F F(\\mathrm{Li}_2(q_1),\\dots,\\mathrm{Li}_2(q_n))=\\mathrm{rank}\\,(s(q_1),\\dots,s(q_n))$。\n")
    md.append("## 1. 奇素数对 $\\{1/p,-1/p\\}$（$3\\le p<200$）\n")
    md.append("| $p$ | 秩 |\n|---|---|")
    for row in rows_prime:
        md.append(f"| {row['p']} | {row['rank']} |")
    md.append("\n结论：仅 $p=3$ 时秩为 1（且 $s(-1/3)=2s(1/3)$），其余奇素数全部为 2。\n")
    md.append("## 2. 例子族\n")
    md.append("| 族 | 秩 |\n|---|---|")
    for row in showcase_rows:
        md.append(f"| {row['family']} | {row['rank']} |")
    md.append("\n## 3. 对 $\\{q,-q\\}$（既约 $0<q<1$，分母 $\\le 14$）\n")
    md.append(f"- 秩分布：{dict(dist)}")
    md.append(f"- 秩 1 的 $q$：{', '.join(rank1_list)}")
    md.append(f"- 其余 {len(rank2_list)} 个 $q$ 全部秩 2。\n")
    md.append("## 4. PSLQ 抽查（dps=120, maxcoeff=$10^6$；仅作感性检查，不构成证明）\n")
    md.append("| 族 | 结果 |\n|---|---|")
    for name, rel in pslq_results.items():
        md.append(f"| `{name}` | {'未发现关系' if rel is None else rel} |")
    (RESULTS / "rank_table.md").write_text("\n".join(md) + "\n", encoding="utf-8")

    log("")
    log("ALL CHECKS PASSED")
    (RESULTS / "verify_log.txt").write_text("\n".join(LOG) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
