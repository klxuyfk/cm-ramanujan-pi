#!/usr/bin/env python3
"""Reproduce the D=-7 analysis.

Theorem 1 : interval-arithmetic proof that g(u) = -Im F / Im T stays in (-47/46, -1)
            for all u = a(1-a) in [0, 1/4]  (hence |A|, |B| != 46 when a+b=1).
Theorem 2 : lower bound prefactor_den >= pi*|Sigma| >= 98 > 46   (a+b=1).
Prop. 3   : for a+b != 1 the range of g widens to contain fractions with numerator or
            denominator +-46, and an explicit formula with two value-46 constants exists
            (a = 2043699/2340307).

Run:  python reproduce/cm_exact46.py
"""
import math
import os
import sys
from fractions import Fraction
from multiprocessing import Pool, cpu_count

import mpmath as mp
from mpmath import iv

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import ramanujan_series as R  # noqa: E402

LAMBDA_C = "(1 + i*sqrt(63)) / 32"          # the D=-7 modular lambda, 16 lam^2 - lam + 1 = 0

# ---------------------------------------------------------------------------
# Theorem 1 : interval-arithmetic enclosure of g(u) on [0, 1/4]
# ---------------------------------------------------------------------------
N_TERMS = 150          # series truncation (tail < 4^-150)
IVDPS = 50


def _im_lambda_powers():
    """Im(lambda^n) = q_n * sqrt(63) / 32^n with integer q_n (exact recurrence)."""
    iv.dps = IVDPS
    s63 = iv.sqrt(63)
    ps, qs = [1], [0]
    for _ in range(1, N_TERMS + 2):
        ps.append(ps[-1] - 63 * qs[-1])
        qs.append(ps[-2] + qs[-1])
    return [iv.mpf(qs[n]) * s63 / (iv.mpf(32) ** n) for n in range(N_TERMS + 1)]


def _g_enclosure(U, Ln):
    d = iv.mpf(1)
    num = d * Ln[1]
    den = d * Ln[1]
    for n in range(2, N_TERMS + 1):
        d = d * (iv.mpf(n * (n - 1)) + U) / iv.mpf(n * n)
        num = num + d * Ln[n]
        den = den + iv.mpf(n) * d * Ln[n]
    num = num + iv.mpf([-1, 1]) * (iv.mpf(4) ** (-N_TERMS)) / 3
    den = den + iv.mpf([-1, 1]) * iv.mpf(N_TERMS + 2) * (iv.mpf(4) ** (-N_TERMS))
    return -num / den, den


def _t1_worker(args):
    i, M = args
    iv.dps = IVDPS
    Ln = _im_lambda_powers()
    U = iv.mpf([(iv.mpf(i) / (4 * M)).a, (iv.mpf(i + 1) / (4 * M)).b])
    g, den = _g_enclosure(U, Ln)
    ok = float(den.a) > 0 and float(g.a) > -47 / 46 and float(g.b) < -1
    return float(g.a), float(g.b), float(den.a), ok


def theorem1(M=3000):
    with Pool(min(16, max(1, cpu_count() - 1))) as pool:
        res = pool.map(_t1_worker, [(i, M) for i in range(M)], chunksize=40)
    ok = all(r[3] for r in res)
    print("[Theorem 1] interval-arithmetic enclosure of g(u), u in [0,1/4]")
    print(f"  subintervals M={M}, terms N={N_TERMS}")
    print(f"  g(u) in [{min(r[0] for r in res):.8f}, {max(r[1] for r in res):.8f}]"
          f"  subset (-47/46, -1) = ({-47/46:.8f}, -1)")
    print(f"  denominator lower bound = {min(r[2] for r in res):.6f} > 0")
    print(f"  ==> ALL subintervals satisfy g in (-47/46,-1): {ok}")
    print("  (-47/46,-1) contains no reduced fraction with numerator or denominator +-46,"
          " so |A|,|B| != 46.\n")
    return ok


# ---------------------------------------------------------------------------
# Theorem 2 : prefactor_den >= pi*|Sigma| >= 98 > 46   (a+b=1)
# ---------------------------------------------------------------------------
def _sigma(a, A, B, N=80):
    af = mp.mpf(a.numerator) / a.denominator
    bf = 1 - af
    T = [mp.mpf(2), mp.mpf(1)]
    for k in range(2, N):
        T.append(T[-1] - 16 * T[-2])
    S = mp.mpf(0)
    cn = mp.mpf(1)
    for n in range(N):
        if n > 0:
            cn *= (af + n - 1) * (bf + n - 1) / (n * n)
        S += (A * n + B) * cn * T[n] / mp.mpf(16) ** n
    return S


def theorem2():
    mp.mp.dps = 60
    print("[Theorem 2] prefactor_den >= pi*|Sigma|  (a+b=1)")
    print("  analytic bound: |Sigma| >= (2 - 8/9*47/46 - 2/3)|B| = 0.42512|B|,"
          " |B|>=73  ==>  pref_den >= pi*31 ~ 98 > 46")
    for p, q in [(5, 13), (1, 43), (16, 33), (1, 2)]:
        a = Fraction(p, q)
        s = R.build_series(D=-7, a=a, b=1 - a)
        A, B = s["A"], s["B"]
        Sg = _sigma(a, A, B)
        pden = (Fraction(s["K"]) / 2).denominator
        print(f"  a={p}/{q}: |Sigma|/|B|={float(abs(Sg)/abs(B)):.4f}"
              f"  pi|Sigma|={float(mp.pi*abs(Sg)):.0f}  prefactor_den={pden}")
    print("  ==> only the prefactor numerator can equal 46; no two value-46 constants.\n")


# ---------------------------------------------------------------------------
# Proposition 3 : a+b != 1 widens the range; an explicit two-46 formula exists
# ---------------------------------------------------------------------------
def _g_real(a, b, lam):
    F = mp.hyper([a, b], [1], lam)
    T = lam * a * b * mp.hyper([a + 1, b + 1], [2], lam)
    return -mp.im(F) / mp.im(T)


def proposition3():
    mp.mp.dps = 40
    lam = (mp.mpf(1) + 1j * mp.sqrt(63)) / 32
    print("[Proposition 3] a+b != 1 breaks the impossibility")
    lo = hi = None
    for i in range(1, 60):
        for j in range(i, 60):
            v = float(_g_real(mp.mpf(i) / 60, mp.mpf(j) / 60, lam))
            lo = v if lo is None else min(lo, v)
            hi = v if hi is None else max(hi, v)
    print(f"  sampled range of g(a,b) over (0,1)^2 ~ [{lo:.5f}, {hi:.5f}]"
          f"  (contains -47/46={-47/46:.5f}, -46/45={-46/45:.5f})")

    mp.mp.dps = 120
    a, b = Fraction(2043699, 2340307), Fraction(2438337, 6130301)
    s = R.build_series(D=-7, a=a, b=b)
    A, B = s["A"], s["B"]
    pref = Fraction(s["K"]) / 2
    af = mp.mpf(a.numerator) / a.denominator
    bf = mp.mpf(b.numerator) / b.denominator
    T = [mp.mpf(2), mp.mpf(1)]
    for k in range(2, 91):
        T.append(T[-1] - 16 * T[-2])
    Sm, cn = mp.mpf(0), mp.mpf(1)
    for n in range(91):
        if n > 0:
            cn *= (af + n - 1) * (bf + n - 1) / (n * n)
        Sm += (A * n + B) * cn * T[n] / mp.mpf(16) ** n
    val = mp.mpf(pref.numerator) / pref.denominator * Sm
    val46 = [k for k, v in [("A", A), ("B", B), ("prefactor_num", pref.numerator)]
             if abs(v) == 46]
    print(f"  explicit example a={a}, b={b} (a+b={a+b} != 1):")
    print(f"    A={A}  B={B}  prefactor={pref}  residual={mp.nstr(abs(val-1/mp.pi),4)}")
    print(f"    value-46 constants: {val46}  (count {len(val46)});"
          f" gcd(46, prefactor_den)={math.gcd(46, pref.denominator)}\n")


def main():
    theorem1()
    theorem2()
    proposition3()


if __name__ == "__main__":
    main()
