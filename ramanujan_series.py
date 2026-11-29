# -*- coding: utf-8 -*-
"""
Ramanujan‑type 1/pi series generator
-----------------------------------
- 判別式 D (CM 点)
- 超幾何パラメータ (a,b) ただし a+b=1 (weight 2)

   1/π =  K  Σ_{n≥0} (A n + B) · c_n · λ(τ)^n

A,B,K は整数または有理数として出力
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from dataclasses import dataclass
from itertools import islice
import json
import math
import os
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 120  # set high precision


HEEGNER_J_INVARIANTS = {
    -3: 0,
    -4: 1728,
    -7: -3375,
    -8: 8000,
    -11: -32768,
    -19: -884736,
    -43: -884736000,
    -67: -147197952000,
    -163: -262537412640768000,
}

FALLBACK_SELECTED_LAMBDA_FACTORS = {
    -3: (1, -1, 1),
    -4: (2, -1),
    -7: (16, -1, 1),
    -8: (1, -6, 1),
}

DEFAULT_RAMANUJAN_SATO_PARAMS = (
    Fraction(1, 4),
    Fraction(1, 2),
    Fraction(3, 4),
)

# ------------------------------------------------------------
# 1. 基本的な数論ユーティリティ
# ------------------------------------------------------------

def pochhammer(x, n):
    p = mp.mpf(1)
    for k in range(n):
        p *= x + k
    return p


def mpf_to_fraction(x):
    """Convert an ``mpmath.mpf`` value to an exact :class:`Fraction`."""
    if not isinstance(x, mp.mpf):
        x = mp.mpf(x)
    sign, man, exp, _ = x._mpf_
    if man == 0:
        return Fraction(0, 1)
    num = -man if sign else man
    if exp >= 0:
        return Fraction(num * (1 << exp), 1)
    return Fraction(num, 1 << (-exp))


def factorint(n):
    """Return the prime factorization of a positive integer ``n``."""
    n = abs(int(n))
    factors = {}
    if n < 2:
        return factors

    while n % 2 == 0:
        factors[2] = factors.get(2, 0) + 1
        n //= 2

    p = 3
    while p * p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p += 2

    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


@dataclass(frozen=True)
class RadicalPrefactor:
    """Exact value ``coefficient * sqrt(radicand)``."""

    coefficient: Fraction
    radicand: int = 1

    def __post_init__(self):
        coeff = Fraction(self.coefficient)
        radicand = int(self.radicand)
        if radicand <= 0:
            raise ValueError("radicand must be positive")

        outside = 1
        inside = 1
        for p, exp in factorint(radicand).items():
            outside *= p ** (exp // 2)
            if exp % 2:
                inside *= p

        object.__setattr__(self, "coefficient", coeff * outside)
        object.__setattr__(self, "radicand", inside)

    def value(self):
        """Return a high-precision mpmath value."""
        coeff = mp.mpf(self.coefficient.numerator) / mp.mpf(self.coefficient.denominator)
        return coeff * mp.sqrt(self.radicand)

    def __str__(self):
        coeff = self.coefficient
        if coeff == 0:
            return "0"
        if self.radicand == 1:
            return str(coeff)

        sign = "-" if coeff < 0 else ""
        coeff = abs(coeff)
        num = coeff.numerator
        den = coeff.denominator
        radical = f"sqrt({self.radicand})"
        if num == 1:
            body = radical
        else:
            body = f"{num}*{radical}"
        if den != 1:
            body = f"{body}/{den}"
        return f"{sign}{body}"

    def to_record(self):
        """Return a JSON-friendly exact representation."""
        return {
            "coefficient": f"{self.coefficient.numerator}/{self.coefficient.denominator}",
            "radicand": self.radicand,
            "text": str(self),
        }


def _normalize_int_pair(a, b):
    """Normalize integer pair to gcd=1 and positive denominator."""
    a = int(a)
    b = int(b)
    if b == 0:
        raise ValueError("denominator must be non-zero")
    g = math.gcd(a, b)
    if g:
        a //= g
        b //= g
    if b < 0:
        a = -a
        b = -b
    return a, b


def _canonical_ab_pair(a, b):
    """Return a canonical ordered pair of reduced Fractions."""
    a = Fraction(a)
    b = Fraction(b)
    return (a, b) if a <= b else (b, a)


def _ratio_candidates_pslq(value, max_den, maxcoeff_multipliers=(1, 2, 5, 10)):
    """Generate rational approximations for ``value`` using PSLQ + fallback."""
    tol_values = (
        mp.mpf("1e-4"),
        mp.mpf("1e-5"),
        mp.mpf("1e-6"),
        mp.mpf("1e-7"),
        mp.mpf("1e-8"),
        mp.mpf("1e-9"),
    )

    candidates = []
    seen = set()

    for mult in maxcoeff_multipliers:
        maxcoeff = int(max_den * mult)
        for tol in tol_values:
            rel = mp.pslq([value, mp.mpf(1)], tol=tol, maxcoeff=maxcoeff, maxsteps=2000)
            if rel is None:
                continue
            u, v = int(rel[0]), int(rel[1])
            if u == 0:
                continue
            frac = Fraction(-v, u).limit_denominator(max_den)
            key = (frac.numerator, frac.denominator)
            if key not in seen:
                seen.add(key)
                candidates.append(frac)

    fallback = rational_approx(value, max_den=max_den)
    key = (fallback.numerator, fallback.denominator)
    if key not in seen:
        candidates.append(fallback)

    return candidates


def _minimal_base_from_denominators(denoms):
    """Construct minimal base ``B`` such that ``denoms[n] | B**n``."""
    required = {}
    for n, denom in enumerate(denoms):
        if n == 0 or denom <= 1:
            continue
        for p, exp in factorint(denom).items():
            need = (exp + n - 1) // n
            required[p] = max(required.get(p, 0), need)

    base = 1
    for p, exp in required.items():
        base *= p ** exp
    return max(base, 2)


def _base_clears_denominators(base, denoms):
    if base < 2:
        return False
    for n, denom in enumerate(denoms):
        if n == 0 or denom <= 1:
            continue
        if (base ** n) % denom != 0:
            return False
    return True


def coeff_ab(a, b, n):
    """Return c_n = (a)_n (b)_n / (n!)².

    When ``a`` and ``b`` are :class:`fractions.Fraction` this function
    computes the value exactly as a ``Fraction``.  Otherwise it falls
    back to a high precision floating point computation via mpmath.
    """
    if n == 0:
        return Fraction(1, 1) if isinstance(a, Fraction) and isinstance(b, Fraction) else mp.mpf(1)

    if isinstance(a, Fraction) and isinstance(b, Fraction):
        # compute exactly using the Fraction class
        num1 = Fraction(1, 1)
        num2 = Fraction(1, 1)
        for k in range(n):
            num1 *= a + k
            num2 *= b + k
        from math import factorial
        return num1 * num2 / Fraction(factorial(n) ** 2)

    return pochhammer(a, n) * pochhammer(b, n) / (mp.factorial(n) ** 2)


def coeff_balanced_hypergeom(params, n):
    """Return ``prod((a_i)_n) / (n!)**len(params)``.

    This covers the ``2F1`` coefficient used by :func:`coeff_ab` and the
    ``3F2`` Ramanujan-Sato coefficient
    ``(1/4)_n (1/2)_n (3/4)_n / (n!)^3``.
    """
    params = tuple(params)
    if n == 0:
        return Fraction(1, 1) if all(isinstance(a, Fraction) for a in params) else mp.mpf(1)

    if all(isinstance(a, Fraction) for a in params):
        num = Fraction(1, 1)
        for a in params:
            part = Fraction(1, 1)
            for k in range(n):
                part *= a + k
            num *= part
        return num / Fraction(math.factorial(n) ** len(params), 1)

    num = mp.mpf(1)
    for a in params:
        num *= pochhammer(a, n)
    return num / (mp.factorial(n) ** len(params))


def _all_n_hypergeom_base(params):
    """Return ``C`` with ``C**n * prod((a_i)_n) / (n!)**k`` integral for *all* n.

    For a prime ``p`` and a parameter with ``p | den(a_i)`` every factor
    ``a_i + j`` has valuation ``-v_p(den(a_i))``; for ``p ∤ den(a_i)`` the
    ratio ``(a_i)_n / n!`` is a binomial coefficient and therefore p-integral.
    Hence ``-v_p(c_n) <= n*s_p + m_p*v_p(n!) < n*(s_p + m_p/(p-1))`` where
    ``s_p`` sums the p-exponents of the denominators and ``m_p`` counts the
    parameters whose denominator is divisible by ``p``.  The exponent
    ``s_p + ceil(m_p/(p-1))`` is therefore always sufficient, and it is the
    minimal one when every parameter carries ``p`` (e.g. ``b = 1 - a``).
    Primes not dividing a denominator never occur.
    """
    data = {}
    for a in params:
        for p, e in factorint(Fraction(a).denominator).items():
            s, m = data.get(p, (0, 0))
            data[p] = (s + e, m + 1)
    base = 1
    for p, (s, m) in data.items():
        base *= p ** (s + -(-m // (p - 1)))
    return max(base, 2)


def int_base_params(params, n_max=8, search_max=4096):
    """Return a base clearing balanced hypergeometric denominators for all n.

    The returned base satisfies ``base**n * c_n in Z`` for every ``n >= 0``
    (not only ``n <= n_max``); see :func:`_all_n_hypergeom_base`.
    The previous implementation only inspected ``n <= n_max`` and returned
    e.g. ``169`` for ``(5/13, 8/13)`` although ``169**13 * c_13`` is not an
    integer (the correct base is ``13**3``).  ``n_max`` and ``search_max``
    are kept for API compatibility.
    """
    params = tuple(Fraction(p) for p in params)
    return _all_n_hypergeom_base(params)


def _int_base_params_empirical(params, n_max=8, search_max=4096):
    """Minimal base clearing denominators for ``0 <= n <= n_max`` only."""
    params = tuple(Fraction(p) for p in params)
    coeffs = [coeff_balanced_hypergeom(params, n) for n in range(n_max + 1)]
    denoms = [c.denominator for c in coeffs]

    candidate = _minimal_base_from_denominators(denoms)
    if _base_clears_denominators(candidate, denoms):
        return candidate

    for B in range(2, search_max):
        if _base_clears_denominators(B, denoms):
            return B
    return None


def integer_balanced_coeffs(params, base, n_show):
    """Return ``base**n * coeff_balanced_hypergeom(params, n)`` as integers."""
    params = tuple(Fraction(p) for p in params)
    coeffs = []
    for n in range(n_show + 1):
        c = coeff_balanced_hypergeom(params, n)
        value = (int(base) ** n) * c
        if value.denominator != 1:
            raise ValueError("base does not clear coefficient denominators")
        coeffs.append(int(value))
    return coeffs


def int_base(a, b, n_max=8, search_max=256):
    """Return the minimal integer ``base`` such that ``base**n * c_n`` is an
    integer for ``0 <= n <= n_max``.  ``c_n`` are the hypergeometric
    coefficients for ``(a, b)``.

    For rational (``Fraction``) ``a`` and ``b`` the returned base clears the
    denominators for *every* ``n`` (see :func:`_all_n_hypergeom_base`);
    inspecting only ``n <= n_max`` under-estimates it whenever a prime of the
    denominators exceeds ``n_max`` (e.g. ``a = 5/13``).
    """
    if isinstance(a, Fraction) and isinstance(b, Fraction):
        return _all_n_hypergeom_base((a, b))

    coeffs = [coeff_ab(a, b, n) for n in range(n_max + 1)]
    denoms = []
    for c in coeffs:
        if isinstance(c, Fraction):
            denoms.append(c.denominator)
        else:
            denoms.append(rational_approx(c, max_den=10 ** 9).denominator)

    candidate = _minimal_base_from_denominators(denoms)
    if _base_clears_denominators(candidate, denoms):
        return candidate

    # Fallback for any numerical-denominator edge cases.
    for B in range(2, search_max):
        if _base_clears_denominators(B, denoms):
            return B
    return None

# ------------------------------------------------------------
# 2. CM 点 → λ(τ)
# ------------------------------------------------------------

def tau_cm(D):
    if D >= 0 or D % 4 not in (0, 1):
        raise ValueError("D must be negative and fundamental")
    return (1 + 1j * mp.sqrt(-D)) / 2 if D % 4 else 0.5j * mp.sqrt(-D)


def lambda_tau(tau):
    """Return the modular lambda function ``λ(τ)`` using Jacobi theta
    functions.  ``q`` is taken as ``exp(π i τ)``.
    """
    q = mp.exp(mp.pi * 1j * tau)
    θ2, θ3 = mp.jtheta(2, 0, q), mp.jtheta(3, 0, q)
    return (θ2 / θ3) ** 4


def _strip_polynomial(coeffs):
    """Return polynomial coefficients with leading zeroes removed."""
    coeffs = [int(c) for c in coeffs]
    while len(coeffs) > 1 and coeffs[0] == 0:
        del coeffs[0]
    return tuple(coeffs)


def _primitive_polynomial(coeffs):
    """Normalize integer polynomial coefficients to primitive positive lead."""
    coeffs = _strip_polynomial(coeffs)
    g = 0
    for c in coeffs:
        g = math.gcd(g, abs(c))
    if g > 1:
        coeffs = tuple(c // g for c in coeffs)
    if coeffs and coeffs[0] < 0:
        coeffs = tuple(-c for c in coeffs)
    return coeffs


def _poly_eval(coeffs, z):
    """Evaluate a polynomial with high-to-low coefficients at ``z``."""
    total = mp.mpc(0)
    for c in coeffs:
        total = total * z + int(c)
    return total


def _integer_polynomial_factors(coeffs):
    """Return primitive integer factors when SymPy is available.

    Factorization is not on the numerical trust path: exact integer
    polynomials are factored over QQ, and numerical lambda values are used only
    to select the factor corresponding to the chosen CM embedding.
    """
    try:
        import sympy as sp
    except Exception:
        return []

    x = sp.symbols("x")
    degree = len(coeffs) - 1
    expr = sum(int(c) * x ** (degree - i) for i, c in enumerate(coeffs))
    poly = sp.Poly(expr, x, domain=sp.ZZ)
    _, factor_data = sp.factor_list(poly)

    factors = []
    for factor, exp in factor_data:
        f_coeffs = _primitive_polynomial(int(c) for c in sp.Poly(factor, x).all_coeffs())
        for _ in range(int(exp)):
            factors.append(f_coeffs)
    return factors


def lambda_orbit_polynomial_from_j(j_value):
    """Return the exact integer polynomial for the six lambda values over ``j``.

    The relation is

    ``j * λ²(1-λ)² = 256(1-λ+λ²)³``.

    The returned coefficients are high-to-low and primitive over the integers.
    """
    j_value = int(j_value)
    coeffs = [
        256,
        -768,
        1536 - j_value,
        -1792 + 2 * j_value,
        1536 - j_value,
        -768,
        256,
    ]
    return _primitive_polynomial(coeffs)


def exact_j_invariant(D):
    """Return a known exact singular ``j`` value for class-number-one ``D``."""
    try:
        return HEEGNER_J_INVARIANTS[int(D)]
    except KeyError as exc:
        raise ValueError(
            "exact j invariant is available only for class-number-one "
            "Heegner discriminants"
        ) from exc


def lambda_algebraic_data(D, dps=120):
    """Describe ``λ(τ)`` as an exact algebraic value when supported.

    For class-number-one CM points this builds the exact integer
    ``j-λ`` polynomial.  Numerical theta evaluation is used only to choose the
    factor/root belonging to the repository's ``tau_cm(D)`` embedding.
    """
    D = int(D)
    try:
        j_value = exact_j_invariant(D)
    except ValueError as exc:
        return {
            "available": False,
            "D": D,
            "reason": str(exc),
        }

    orbit_polynomial = lambda_orbit_polynomial_from_j(j_value)
    factors = _integer_polynomial_factors(orbit_polynomial)
    if not factors and D in FALLBACK_SELECTED_LAMBDA_FACTORS:
        factors = [FALLBACK_SELECTED_LAMBDA_FACTORS[D]]
    if not factors:
        factors = [orbit_polynomial]

    with mp.workdps(dps):
        lam = lambda_tau(tau_cm(D))
        best_factor = min(factors, key=lambda f: abs(_poly_eval(f, lam)))
        residual = abs(_poly_eval(best_factor, lam))

    return {
        "available": True,
        "D": D,
        "j": j_value,
        "orbit_polynomial": orbit_polynomial,
        "selected_polynomial": _primitive_polynomial(best_factor),
        "selected_degree": len(best_factor) - 1,
        "selected_residual": residual,
    }


def _quadratic_trace_sequence(poly, count):
    """Power traces for ``rho = a*lambda`` when ``a*x^2+b*x+c=0``."""
    a, b, c = [int(x) for x in poly]
    trace_sum = -b
    trace_product = a * c
    if count <= 0:
        return []
    values = [2]
    if count == 1:
        return values
    values.append(trace_sum)
    for _ in range(2, count):
        values.append(trace_sum * values[-1] - trace_product * values[-2])
    return values


def _fraction_divide_by_two(value):
    if isinstance(value, Fraction):
        return value / 2
    return rational_approx(value, max_den=10 ** 9) / 2


def clean_lambda_power_rewrite(series, algebraic_data=None):
    """Return a lambda-free integer recurrence rewrite when one is available.

    The main successful case is a complex quadratic selected lambda factor:
    if ``a λ² + b λ + c = 0`` and ``rho = a λ``, then
    ``rho`` is an algebraic integer with
    ``rho² + b rho + a c = 0``.  Since the built series is real, replacing
    ``λ^n`` by the conjugate trace gives an integer recurrence for the power
    part:

    ``T_0=2, T_1=-b, T_n=(-b)T_{n-1}-(a c)T_{n-2}``.
    """
    if algebraic_data is None:
        algebraic_data = lambda_algebraic_data(series["D"])
    if not algebraic_data.get("available"):
        return None

    coeff_base = series.get("base")
    if not coeff_base:
        return None
    coeffs = [int(c) for c in series.get("coeffs", [])]
    poly = tuple(int(c) for c in algebraic_data["selected_polynomial"])
    degree = len(poly) - 1

    if degree == 1:
        lead, constant = poly
        frac = Fraction(-constant, lead)
        if abs(frac) >= 1:
            return None
        term_denominator = int(coeff_base) * frac.denominator
        integer_terms = [
            int(c) * (frac.numerator ** n)
            for n, c in enumerate(coeffs)
        ]
        return {
            "kind": "rational_lambda",
            "lambda_minpoly": poly,
            "lambda_value": frac,
            "term_denominator": term_denominator,
            "prefactor": series["K"],
            "integer_terms": integer_terms,
        }

    if degree != 2:
        return None

    a, b, c = poly
    discriminant = b * b - 4 * a * c
    if discriminant >= 0:
        return None
    if "λ" in series and abs(series["λ"]) >= 1:
        return None
    root_modulus_squared = Fraction(c, a)
    if root_modulus_squared <= 0 or root_modulus_squared >= 1:
        return None

    traces = _quadratic_trace_sequence(poly, len(coeffs))
    term_denominator = int(coeff_base) * int(a)
    integer_terms = [int(cn) * int(tn) for cn, tn in zip(coeffs, traces)]
    trace_sum = -int(b)
    trace_product = int(a) * int(c)

    return {
        "kind": "quadratic_trace",
        "lambda_minpoly": poly,
        "lambda_scale": int(a),
        "scaled_lambda_minpoly": (1, int(b), trace_product),
        "term_denominator": term_denominator,
        "prefactor": _fraction_divide_by_two(series["K"]),
        "trace_initial": (2, trace_sum),
        "trace_recurrence": (trace_sum, -trace_product),
        "integer_terms": integer_terms,
    }


def attach_clean_formula(series):
    """Return a shallow copy enriched with exact algebraic lambda metadata."""
    enriched = dict(series)
    algebraic_data = lambda_algebraic_data(enriched["D"])
    enriched["lambda_algebraic"] = algebraic_data
    clean = clean_lambda_power_rewrite(enriched, algebraic_data=algebraic_data)
    if clean is not None:
        enriched["clean"] = clean
    return enriched

# ------------------------------------------------------------
# 3. _2F1 と導関数
# ------------------------------------------------------------

def F_and_T(a, b, z):
    """Return ``F = _2F1(a,b;1;z)`` and ``T = z * dF/dz``.

    The derivative is evaluated using
    ``d/dz _2F1(a,b;1;z) = a*b * _2F1(a+1,b+1;2;z)``
    for better numerical stability than finite differencing.
    """
    F = mp.hyper([a, b], [1], z)
    T = z * (a * b) * mp.hyper([a + 1, b + 1], [2], z)
    return F, T

# ------------------------------------------------------------
# 4. A,B を決める
# ------------------------------------------------------------

def rational_approx(x, max_den=10 ** 6):
    if isinstance(x, Fraction):
        return x.limit_denominator(max_den)
    if mp.isinf(x):
        return Fraction(0, 1)
    if mp.isnan(x):
        return Fraction(0, 1)
    frac = mpf_to_fraction(x)
    return frac.limit_denominator(max_den)


def choose_AB(F, T, max_den=10000):
    Fi, Ti = mp.im(F), mp.im(T)
    if abs(Ti) > mp.eps() or abs(Fi) > mp.eps():
        r = -Fi / Ti
        candidates = _ratio_candidates_pslq(r, max_den=max_den)
        best = None
        for frac in candidates:
            A, B = _normalize_int_pair(frac.numerator, frac.denominator)
            ratio = mp.mpf(A) / mp.mpf(B)
            err = abs(r - ratio)
            key = (err, max(abs(A), abs(B)))
            if best is None or key < best[0]:
                best = (key, A, B)
        if best is not None:
            _, A, B = best
            return A, B

    # For real-valued CM cases there is no imaginary part to cancel.  Search
    # small integer pairs directly and reject near-zero sums, otherwise K is
    # forced to absorb an amplified cancellation term.
    bound = min(50, max(8, int(mp.sqrt(max_den))))
    best = None
    for A in range(-bound, bound + 1):
        for B in range(-bound, bound + 1):
            if A == 0 and B == 0:
                continue
            if B == 0:
                continue
            if math.gcd(int(A), int(B)) != 1:
                continue
            S = A * T + B * F
            scale = abs(A * T) + abs(B * F)
            if abs(S.real) <= mp.eps():
                continue
            if scale and abs(S.real) < mp.mpf("1e-8") * scale:
                continue
            Kf = (1 / mp.pi) / S.real
            Kq = rational_approx(Kf, max_den=100000)
            score_A, score_B = A, B
            if Kq < 0:
                score_A, score_B = -A, -B
                Kq = -Kq
                Kf = -Kf
            err = abs(Kf - (mp.mpf(Kq.numerator) / mp.mpf(Kq.denominator)))
            key = (
                max(abs(score_A), abs(score_B), abs(Kq.numerator), abs(Kq.denominator)),
                err,
                max(abs(score_A), abs(score_B)),
            )
            if best is None or key < best[0]:
                best = (key, score_A, score_B)

    if best is not None:
        _, A, B = best
        return A, B

    # Last-resort fallback to preserve behavior in difficult numeric regions.
    A_target = -F.real / T.real
    candidates = _ratio_candidates_pslq(A_target, max_den=5000)
    best = None
    for frac in candidates:
        A, B = _normalize_int_pair(frac.numerator, frac.denominator)
        S = A * T + B * F
        if abs(S.real) <= mp.eps():
            continue
        Kf = (1 / mp.pi) / S.real
        Kq = rational_approx(Kf, max_den=100000)
        err = abs(Kf - (mp.mpf(Kq.numerator) / mp.mpf(Kq.denominator)))
        key = (err, max(abs(A), abs(B)))
        if best is None or key < best[0]:
            best = (key, A, B)

    if best is not None:
        _, A, B = best
        return A, B
    frac = rational_approx(A_target, max_den=5000)
    return _normalize_int_pair(frac.numerator, frac.denominator)

# ------------------------------------------------------------
# 5. メイン関数
# ------------------------------------------------------------

def _build_series_once(D, a, b, n_show=5):
    τ = tau_cm(D)
    lam = lambda_tau(τ)
    F, T = F_and_T(a, b, lam)
    A, B = choose_AB(F, T)
    S = A * T + B * F
    K = rational_approx((1 / mp.pi) / S.real, 1000000)
    base = int_base(a, b, n_max=n_show + 2)
    coeffs = []
    if base is not None:
        for n in range(n_show + 1):
            c = coeff_ab(a, b, n)
            if not isinstance(c, Fraction):
                c = rational_approx(c, max_den=10 ** 9)
            coeffs.append(int((base ** n) * c))
    return {
        "D": D,
        "λ": lam,
        "A": A,
        "B": B,
        "K": K,
        "base": base,
        "coeffs": coeffs,
    }


def _series_signature(series):
    """Return a hashable signature for stability checks across precisions."""
    return (
        series["A"],
        series["B"],
        series["K"],
        series["base"],
        tuple(series["coeffs"]),
    )


def build_series(
    D,
    a=Fraction(1, 2),
    b=Fraction(1, 2),
    n_show=5,
    dps_schedule=(80, 120, 180),
    stable_repeats=2,
):
    """Build a Ramanujan-type ``1/pi`` series candidate.

    The computation is repeated at increasing precision, and the first output
    that is stable for ``stable_repeats`` consecutive precision levels is
    returned.  If stability is not reached, the highest-precision result is
    returned.
    """
    if stable_repeats < 1:
        raise ValueError("stable_repeats must be >= 1")

    schedule = tuple(dps_schedule) if dps_schedule else (mp.mp.dps,)
    last = None
    prev_sig = None
    stable_count = 0

    for dps in schedule:
        with mp.workdps(dps):
            current = _build_series_once(D, a, b, n_show=n_show)
        sig = _series_signature(current)

        if sig == prev_sig:
            stable_count += 1
        else:
            stable_count = 1
            prev_sig = sig

        last = current
        if stable_count >= stable_repeats:
            return current

    return last


def build_clean_series(
    D,
    a=Fraction(1, 2),
    b=Fraction(1, 2),
    n_show=5,
    dps_schedule=(80, 120, 180),
    stable_repeats=2,
):
    """Build a series and attach exact algebraic/clean lambda data.

    The normal :func:`build_series` result is preserved, with ``a`` and ``b``
    added for downstream formatting.  When possible, the ``clean`` field
    rewrites the power part into integer data and no direct ``lambda_tau``
    evaluation is needed to state the formula.
    """
    series = build_series(
        D=D,
        a=a,
        b=b,
        n_show=n_show,
        dps_schedule=dps_schedule,
        stable_repeats=stable_repeats,
    )
    series = dict(series)
    series["a"] = Fraction(a)
    series["b"] = Fraction(b)
    return attach_clean_formula(series)


# ------------------------------------------------------------
# 5b. 3F2 Ramanujan-Sato 型の exact 探索
# ------------------------------------------------------------

def _fraction_tuple_to_str(params):
    return ",".join(str(Fraction(p)) for p in params)


def _squarefree_numbers(limit):
    """Return squarefree integers in ``[1, limit]``."""
    values = [1] if int(limit) >= 1 else []
    for n in range(2, int(limit) + 1):
        if all(exp == 1 for exp in factorint(n).values()):
            values.append(n)
    return tuple(values)


def _sato_sums_from_coeffs(coeffs, term_denominator):
    """Return ``S0=sum C_n/Q^n`` and ``S1=sum n*C_n/Q^n``."""
    Q = mp.mpf(int(term_denominator))
    S0 = mp.mpf("0")
    S1 = mp.mpf("0")
    for n, coeff in enumerate(coeffs):
        term = mp.mpf(int(coeff)) / (Q ** n)
        S0 += term
        S1 += n * term
    return S0, S1


def _sato_hyper_sums(params, coeff_base, term_denominator):
    """Return exact analytic ``S0`` and ``S1`` for a balanced kF(k-1) candidate.

    With integer-cleared coefficients ``C_n = coeff_base**n * c_n`` and
    ``z = coeff_base / Q``, the two sums used by the linear term are

    ``S0 = sum C_n / Q**n = kF(k-1)(params; 1, ..., 1; z)``
    ``S1 = sum n*C_n / Q**n = z*dS0/dz``.

    The lower-parameter slot is filled with ``k-1`` copies of ``1`` so the
    balanced shape matches the project's `coeff_balanced_hypergeom`.

    This is essential on slowly convergent boundary cases such as Bauer's
    ``z=-1`` formula, where finite partial sums are not accurate enough for
    PSLQ.
    """
    params = tuple(Fraction(p) for p in params)
    k = len(params)
    if k < 2:
        raise ValueError("Ramanujan-Sato hypergeometric sums require at least 2 numerator parameters")
    z = mp.mpf(int(coeff_base)) / mp.mpf(int(term_denominator))
    a = [mp.mpf(p.numerator) / mp.mpf(p.denominator) for p in params]
    prod_a = mp.mpf(1)
    for value in a:
        prod_a *= value
    lower_S0 = [1] * (k - 1)
    lower_S1 = [2] * (k - 1)
    S0 = mp.hyper(a, lower_S0, z)
    S1 = z * prod_a * mp.hyper([value + 1 for value in a], lower_S1, z)
    return S0, S1


def _normalize_sato_relation(relation, radicand):
    """Convert a PSLQ relation to ``A, B, RadicalPrefactor``."""
    u, v, w = [int(x) for x in relation]
    if w == 0:
        return None

    g = math.gcd(abs(u), abs(v))
    if g == 0:
        return None

    A = u // g
    B = v // g
    prefactor = RadicalPrefactor(Fraction(-g, w), radicand)
    if prefactor.coefficient < 0:
        A = -A
        B = -B
        prefactor = RadicalPrefactor(-prefactor.coefficient, prefactor.radicand)

    return A, B, prefactor


def ramanujan_sato_residual(series, terms=12, dps=100):
    """Evaluate the residual of a 3F2 Ramanujan-Sato candidate."""
    params = tuple(Fraction(p) for p in series["params"])
    coeff_base = int(series["coeff_base"])
    term_denominator = int(series["term_denominator"])
    prefactor = series["prefactor"]
    if not isinstance(prefactor, RadicalPrefactor):
        prefactor = RadicalPrefactor(
            Fraction(prefactor["coefficient"]),
            int(prefactor["radicand"]),
        )

    with mp.workdps(dps):
        S0, S1 = _sato_hyper_sums(params, coeff_base, term_denominator)
        total = int(series["A"]) * S1 + int(series["B"]) * S0
        return abs(prefactor.value() * total - (1 / mp.pi))


def _build_ramanujan_sato_candidate(
    params,
    coeff_base,
    root,
    root_power,
    denominator_sign,
    radicand,
    relation,
    n_show,
    validation_terms,
    dps,
):
    normalized = _normalize_sato_relation(relation, radicand)
    if normalized is None:
        return None
    A, B, prefactor = normalized

    term_denominator = int(denominator_sign) * (int(root) ** int(root_power))
    coeffs = integer_balanced_coeffs(params, coeff_base, n_show)
    series = {
        "type": "ramanujan_sato_3f2",
        "params": tuple(Fraction(p) for p in params),
        "params_text": _fraction_tuple_to_str(params),
        "A": int(A),
        "B": int(B),
        "prefactor": prefactor,
        "term_denominator": term_denominator,
        "root": int(root),
        "root_power": int(root_power),
        "denominator_sign": int(denominator_sign),
        "coeff_base": int(coeff_base),
        "coeffs": coeffs,
        "relation": tuple(int(x) for x in relation),
    }
    series["residual"] = ramanujan_sato_residual(
        series,
        terms=validation_terms,
        dps=dps,
    )
    return series


def search_ramanujan_sato_series(
    params=DEFAULT_RAMANUJAN_SATO_PARAMS,
    root_min=5,
    root_max=500,
    root_power=4,
    denominator_signs=(1,),
    radicands=None,
    terms=8,
    dps=100,
    maxcoeff=100000,
    n_show=5,
    validation_terms=12,
    residual_tol=mp.mpf("1e-50"),
    limit=None,
):
    """Search a small 3F2 Ramanujan-Sato space for exact radical formulas.

    Candidates have the form

    ``1/pi = (r*sqrt(d)) * sum((A*n+B) * C_n / Q**n)``,

    where ``C_n`` are exact integer-cleared balanced hypergeometric
    coefficients.  The sums are evaluated as ``3F2`` and ``z*d/dz 3F2``
    values before PSLQ, so boundary cases such as alternating ``z=-1`` series
    are not limited by slow finite partial sums.  PSLQ is used only to propose
    an integer relation for ``A``, ``B``, and the radical prefactor; returned
    candidates are then validated by high-precision hypergeometric evaluation.
    """
    params = tuple(Fraction(p) for p in params)
    if len(params) < 2:
        raise ValueError("search_ramanujan_sato_series requires at least 2 numerator parameters (kF(k-1) with k >= 2)")
    root_min = int(root_min)
    root_max = int(root_max)
    root_power = int(root_power)
    if root_min > root_max:
        raise ValueError("root_min must be <= root_max")
    if terms < 2:
        raise ValueError("terms must be >= 2")
    if root_power < 1:
        raise ValueError("root_power must be >= 1")

    denominator_signs = tuple(int(s) for s in denominator_signs)
    if not denominator_signs:
        raise ValueError("denominator_signs must not be empty")
    if any(s not in (-1, 1) for s in denominator_signs):
        raise ValueError("denominator signs must be -1 or 1")

    if radicands is None:
        radicands = _squarefree_numbers(15)
    radicands = tuple(int(r) for r in radicands)
    coeff_base = int_base_params(params, n_max=max(int(terms), int(n_show)) + 2)
    if coeff_base is None:
        raise ValueError("could not find an integer coefficient base")

    residual_tol = mp.mpf(residual_tol)
    pslq_tol = mp.mpf(10) ** (-(max(30, int(dps) // 2)))

    candidates = {}
    with mp.workdps(dps):
        for root in range(root_min, root_max + 1):
            unsigned_denominator = int(root) ** root_power
            if unsigned_denominator < coeff_base:
                continue
            for denominator_sign in denominator_signs:
                if unsigned_denominator == coeff_base and denominator_sign > 0:
                    continue
                term_denominator = int(denominator_sign) * unsigned_denominator
                S0, S1 = _sato_hyper_sums(params, coeff_base, term_denominator)
                for radicand in radicands:
                    vector = [
                        mp.pi * mp.sqrt(radicand) * S1,
                        mp.pi * mp.sqrt(radicand) * S0,
                        mp.mpf(1),
                    ]
                    relation = mp.pslq(
                        vector,
                        tol=pslq_tol,
                        maxcoeff=int(maxcoeff),
                        maxsteps=2000,
                    )
                    if relation is None:
                        continue

                    series = _build_ramanujan_sato_candidate(
                        params=params,
                        coeff_base=coeff_base,
                        root=root,
                        root_power=root_power,
                        denominator_sign=denominator_sign,
                        radicand=radicand,
                        relation=relation,
                        n_show=n_show,
                        validation_terms=validation_terms,
                        dps=dps,
                    )
                    if series is None or series["residual"] > residual_tol:
                        continue

                    key = (
                        series["params_text"],
                        series["root"],
                        series["root_power"],
                        series["denominator_sign"],
                        series["A"],
                        series["B"],
                        series["prefactor"],
                    )
                    candidates[key] = series

    ranked = sorted(
        candidates.values(),
        key=lambda s: (
            s["residual"],
            abs(s["root"]),
            max(abs(s["A"]), abs(s["B"]), abs(s["term_denominator"])),
        ),
    )
    if limit is not None:
        ranked = ranked[: max(0, int(limit))]
    return ranked

# ------------------------------------------------------------
# 6. D,a,b の大量探索
# ------------------------------------------------------------

def _ordered_unique_ab_pairs(max_den, ab_pairs=None):
    """Return canonical unique ``(a, b)`` pairs in deterministic order."""
    pair_map = {}
    if ab_pairs is None:
        for q in range(2, max_den + 1):
            for p in range(1, q):
                a = Fraction(p, q)
                b = Fraction(q - p, q)
                ca, cb = _canonical_ab_pair(a, b)
                pair_map[(ca.denominator, ca.numerator, cb.denominator, cb.numerator)] = (
                    ca,
                    cb,
                )
    else:
        for a, b in ab_pairs:
            ca, cb = _canonical_ab_pair(a, b)
            pair_map[(ca.denominator, ca.numerator, cb.denominator, cb.numerator)] = (
                ca,
                cb,
            )

    return [pair_map[key] for key in sorted(pair_map)]


def _parameter_grid(D_min, D_max, max_den, ab_pairs=None):
    """Yield valid ``(D, a, b)`` parameter triples for the search."""
    ordered_pairs = _ordered_unique_ab_pairs(max_den=max_den, ab_pairs=ab_pairs)

    for D in range(D_min, D_max + 1):
        if D >= 0 or D % 4 not in (0, 1):
            continue
        for a, b in ordered_pairs:
            yield D, a, b


def _series_complexity(series):
    """Return a small-is-better complexity proxy for a series."""
    K = series["K"]
    if isinstance(K, Fraction):
        k_num = abs(K.numerator)
        k_den = abs(K.denominator)
    else:
        q = rational_approx(K, max_den=10 ** 6)
        k_num = abs(q.numerator)
        k_den = abs(q.denominator)

    base = abs(int(series["base"])) if series.get("base") else 10 ** 12
    return max(abs(int(series["A"])), abs(int(series["B"])), k_num, k_den, base)


def _series_residual(series, a, b, terms=10):
    """Evaluate the truncation residual for ``1/pi`` using ``terms`` terms."""
    lam = series["λ"]
    A = mp.mpf(series["A"])
    B = mp.mpf(series["B"])
    K = series["K"]
    if isinstance(K, Fraction):
        K = mp.mpf(K.numerator) / mp.mpf(K.denominator)
    else:
        K = mp.mpf(K)

    total = mp.mpf("0")
    for n in range(max(1, terms)):
        cn = coeff_ab(a, b, n)
        if isinstance(cn, Fraction):
            cn_mpf = mp.mpf(cn.numerator) / mp.mpf(cn.denominator)
        else:
            cn_mpf = mp.mpf(cn)
        total += (A * n + B) * cn_mpf * (lam ** n)
    approx = K * total
    return abs(approx - (1 / mp.pi))


def _series_metrics(series, a, b, score_terms=10, include_residual=True):
    """Compute ranking metrics for a candidate series."""
    abs_lambda = abs(series["λ"])
    complexity = _series_complexity(series)
    residual = (
        _series_residual(series, a, b, terms=score_terms)
        if include_residual
        else mp.mpf("0")
    )
    return {
        "abs_lambda": abs_lambda,
        "residual": residual,
        "complexity": complexity,
    }


def _score_key(metrics):
    """Lexicographic score key (smaller is better)."""
    return (metrics["abs_lambda"], metrics["residual"], metrics["complexity"])


def _resolve_abs_limit(specific_limit, max_abs_all):
    """Resolve a concrete absolute-value limit for query filtering."""
    value = specific_limit if specific_limit is not None else max_abs_all
    if value is None:
        return None
    value = int(value)
    if value < 0:
        raise ValueError("absolute-value limits must be >= 0")
    return value


def _passes_query_filters(
    series,
    max_abs_A=None,
    max_abs_B=None,
    max_abs_K_num=None,
    max_abs_K_den=None,
    max_abs_base=None,
    exclude_trivial=False,
):
    """Return True if a series satisfies numeric query constraints."""
    A = abs(int(series["A"]))
    B = abs(int(series["B"]))
    base = series.get("base")

    K = series["K"]
    if isinstance(K, Fraction):
        k_num = abs(K.numerator)
        k_den = abs(K.denominator)
    else:
        q = rational_approx(K, max_den=10 ** 9)
        k_num = abs(q.numerator)
        k_den = abs(q.denominator)

    if max_abs_A is not None and A > max_abs_A:
        return False
    if max_abs_B is not None and B > max_abs_B:
        return False
    if max_abs_K_num is not None and k_num > max_abs_K_num:
        return False
    if max_abs_K_den is not None and k_den > max_abs_K_den:
        return False
    if max_abs_base is not None:
        if base is None:
            return False
        if abs(int(base)) > max_abs_base:
            return False
    if exclude_trivial and int(series["A"]) == -1 and int(series["B"]) == 1:
        return False
    return True


def _fraction_to_str(value):
    """Serialize a rational value to a stable text representation."""
    if isinstance(value, Fraction):
        return f"{value.numerator}/{value.denominator}"
    return str(value)


def _series_result_key(series, a, b):
    """Build a stable deduplication key for a discovered series."""
    K = series["K"]
    a, b = _canonical_ab_pair(a, b)
    return (
        int(series["D"]),
        _fraction_to_str(a),
        _fraction_to_str(b),
        int(series["A"]),
        int(series["B"]),
        _fraction_to_str(K),
    )


def _param_key(D, a, b):
    """Build a stable key for a search parameter triple."""
    a, b = _canonical_ab_pair(a, b)
    return int(D), _fraction_to_str(a), _fraction_to_str(b)


def _record_result_key(record):
    """Extract a result key from a JSONL record, if possible."""
    key_rec = record.get("result_key", record)
    try:
        a, b = _canonical_ab_pair(key_rec["a"], key_rec["b"])
        return (
            int(key_rec["D"]),
            _fraction_to_str(a),
            _fraction_to_str(b),
            int(key_rec["A"]),
            int(key_rec["B"]),
            str(key_rec["K"]),
        )
    except (KeyError, TypeError, ValueError):
        return None


def _load_jsonl_state(path):
    """Load seen result keys and parameter keys from an existing JSONL file."""
    seen_keys = set()
    seen_params = set()
    if not os.path.exists(path):
        return seen_keys, seen_params

    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue

            key = _record_result_key(rec)
            if key is not None:
                seen_keys.add(key)

            try:
                a, b = _canonical_ab_pair(rec["a"], rec["b"])
                seen_params.add((int(rec["D"]), _fraction_to_str(a), _fraction_to_str(b)))
            except (KeyError, TypeError, ValueError):
                continue

    return seen_keys, seen_params


def _mp_to_str(x, digits=50):
    """Serialize an mpmath real value to text."""
    return mp.nstr(mp.mpf(x), n=digits)


def _clean_to_jsonable(clean):
    """Convert clean formula data to JSON-compatible scalar/list values."""
    payload = {}
    for key, value in clean.items():
        if isinstance(value, Fraction):
            payload[key] = _fraction_to_str(value)
        elif isinstance(value, tuple):
            payload[key] = list(value)
        else:
            payload[key] = value
    return payload


def _series_to_json_record(
    series,
    a,
    b,
    metrics,
    two_stage,
    coarse_dps_schedule,
    coarse_stable_repeats,
    refine_dps_schedule,
    refine_stable_repeats,
    score_terms,
    workers,
):
    """Convert a candidate series to a JSONL-friendly record."""
    lam = series["λ"]
    result_key = _series_result_key(series, a, b)

    return {
        "D": int(series["D"]),
        "a": _fraction_to_str(a),
        "b": _fraction_to_str(b),
        "A": int(series["A"]),
        "B": int(series["B"]),
        "K": _fraction_to_str(series["K"]),
        "base": int(series["base"]) if series.get("base") else None,
        "coeffs": [int(c) for c in series.get("coeffs", [])],
        "lambda_re": _mp_to_str(mp.re(lam)),
        "lambda_im": _mp_to_str(mp.im(lam)),
        "score_abs_lambda": _mp_to_str(metrics["abs_lambda"]),
        "score_residual": _mp_to_str(metrics["residual"]),
        "score_complexity": int(metrics["complexity"]),
        "score_terms": int(score_terms),
        "search_two_stage": bool(two_stage),
        "search_workers": int(workers),
        "coarse_dps_schedule": list(coarse_dps_schedule) if two_stage else None,
        "coarse_stable_repeats": int(coarse_stable_repeats) if two_stage else None,
        "refine_dps_schedule": list(refine_dps_schedule),
        "refine_stable_repeats": int(refine_stable_repeats),
        "result_key": {
            "D": result_key[0],
            "a": result_key[1],
            "b": result_key[2],
            "A": result_key[3],
            "B": result_key[4],
            "K": result_key[5],
        },
    }


def _write_jsonl_records(path, records, mode):
    """Write records to JSONL using the given file mode."""
    with open(path, mode, encoding="utf-8") as f:
        for record in records:
            f.write(json.dumps(record, sort_keys=True))
            f.write("\n")


def _batched(iterable, size):
    """Yield fixed-size lists from an iterable."""
    iterator = iter(iterable)
    while True:
        batch = list(islice(iterator, size))
        if not batch:
            return
        yield batch


def _stage_task_iter(
    params,
    n_show,
    dps_schedule,
    stable_repeats,
    score_terms,
    include_residual,
):
    """Yield serialized task tuples for one search stage."""
    dps_schedule = tuple(dps_schedule)
    for D, a, b in params:
        yield (
            D,
            a,
            b,
            n_show,
            dps_schedule,
            stable_repeats,
            score_terms,
            include_residual,
        )


def _evaluate_search_candidate(task):
    """Evaluate one search parameter tuple; returns stage hit or ``None``."""
    D, a, b, n_show, dps_schedule, stable_repeats, score_terms, include_residual = task
    try:
        series = build_series(
            D,
            a,
            b,
            n_show=n_show,
            dps_schedule=dps_schedule,
            stable_repeats=stable_repeats,
        )
    except Exception:
        return None

    if not series.get("base"):
        return None

    # |lambda| >= 1 (e.g. D = -3, lambda = exp(i*pi/3)): the terms
    # (A n + B) c_n lambda^n do not tend to zero, so the "series" diverges and
    # K only matches the analytic continuation of 2F1.  Not a 1/pi series.
    if abs(series["λ"]) >= 1:
        return None

    metrics = _series_metrics(
        series,
        a,
        b,
        score_terms=score_terms,
        include_residual=include_residual,
    )
    return D, a, b, series, metrics


def _evaluate_search_candidate_batch(tasks):
    """Evaluate a batch of serialized search tasks."""
    hits = []
    for task in tasks:
        hit = _evaluate_search_candidate(task)
        if hit is not None:
            hits.append(hit)
    return hits


def _iter_search_stage_hits(
    params,
    n_show,
    dps_schedule,
    stable_repeats,
    score_terms,
    include_residual,
    workers=1,
):
    """Yield hits for one search stage without materializing all tasks."""
    task_iter = _stage_task_iter(
        params=params,
        n_show=n_show,
        dps_schedule=dps_schedule,
        stable_repeats=stable_repeats,
        score_terms=score_terms,
        include_residual=include_residual,
    )

    if workers is None:
        workers = os.cpu_count() or 1
    workers = int(workers)
    if workers <= 1:
        for task in task_iter:
            hit = _evaluate_search_candidate(task)
            if hit is not None:
                yield hit
        return

    try:
        executor = ProcessPoolExecutor(max_workers=workers)
    except Exception:
        for task in task_iter:
            hit = _evaluate_search_candidate(task)
            if hit is not None:
                yield hit
        return

    batch_size = max(64, workers * 32)
    pending_limit = max(2, workers * 2)

    with executor as ex:
        batch_iter = _batched(task_iter, batch_size)
        pending = set()
        exhausted = False

        while len(pending) < pending_limit:
            batch = next(batch_iter, None)
            if batch is None:
                exhausted = True
                break
            pending.add(ex.submit(_evaluate_search_candidate_batch, batch))

        while pending:
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for fut in done:
                for hit in fut.result():
                    yield hit

                if exhausted:
                    continue

                batch = next(batch_iter, None)
                if batch is None:
                    exhausted = True
                    continue
                pending.add(ex.submit(_evaluate_search_candidate_batch, batch))


def _coarse_stage_key(hit):
    """Return the ordering key used for coarse-stage shortlist ranking."""
    D, a, _, _, metrics = hit
    return (
        metrics["abs_lambda"],
        metrics["complexity"],
        D,
        a.denominator,
        a.numerator,
    )


def _collect_coarse_shortlist(coarse_hits, shortlist_size):
    """Collect the best coarse-stage parameters with bounded memory."""
    limit = max(0, int(shortlist_size))
    if limit == 0:
        return []

    keep = []
    spill_limit = max(limit, limit * 4)
    for hit in coarse_hits:
        keep.append((_coarse_stage_key(hit), hit[0], hit[1], hit[2]))
        if len(keep) > spill_limit:
            keep.sort(key=lambda item: item[0])
            del keep[limit:]

    keep.sort(key=lambda item: item[0])
    return [(D, a, b) for _, D, a, b in keep[:limit]]


def _iter_integer_series_hits_from_params(
    params,
    n_show=5,
    two_stage=True,
    coarse_dps_schedule=(50, 80),
    coarse_stable_repeats=1,
    shortlist_size=None,
    refine_dps_schedule=(80, 120, 180),
    refine_stable_repeats=2,
    score_terms=10,
    include_scores=False,
    workers=1,
    max_abs_A=None,
    max_abs_B=None,
    max_abs_K_num=None,
    max_abs_K_den=None,
    max_abs_base=None,
    exclude_trivial=False,
):
    """Yield filtered refined hits from a parameter iterator."""
    if two_stage:
        coarse_hits = _iter_search_stage_hits(
            params=params,
            n_show=n_show,
            dps_schedule=coarse_dps_schedule,
            stable_repeats=coarse_stable_repeats,
            score_terms=max(4, min(score_terms, 8)),
            include_residual=False,
            workers=workers,
        )
        if shortlist_size is None:
            refine_params = ((D, a, b) for D, a, b, _, _ in coarse_hits)
        else:
            refine_params = _collect_coarse_shortlist(coarse_hits, shortlist_size)
    else:
        refine_params = params

    for D, a, b, series, metrics in _iter_search_stage_hits(
        params=refine_params,
        n_show=n_show,
        dps_schedule=refine_dps_schedule,
        stable_repeats=refine_stable_repeats,
        score_terms=score_terms,
        include_residual=True,
        workers=workers,
    ):
        if not _passes_query_filters(
            series,
            max_abs_A=max_abs_A,
            max_abs_B=max_abs_B,
            max_abs_K_num=max_abs_K_num,
            max_abs_K_den=max_abs_K_den,
            max_abs_base=max_abs_base,
            exclude_trivial=exclude_trivial,
        ):
            continue

        series["a"] = a
        series["b"] = b
        if include_scores:
            series["score_abs_lambda"] = metrics["abs_lambda"]
            series["score_residual"] = metrics["residual"]
            series["score_complexity"] = metrics["complexity"]
        yield D, a, b, series, metrics


def iter_integer_series(
    D_min=-100,
    D_max=-1,
    max_den=10,
    ab_pairs=None,
    n_show=5,
    two_stage=True,
    coarse_dps_schedule=(50, 80),
    coarse_stable_repeats=1,
    shortlist_size=None,
    refine_dps_schedule=(80, 120, 180),
    refine_stable_repeats=2,
    score_terms=10,
    include_scores=False,
    workers=1,
    max_abs_all=None,
    max_abs_A=None,
    max_abs_B=None,
    max_abs_K_num=None,
    max_abs_K_den=None,
    max_abs_base=None,
    exclude_trivial=False,
):
    """Yield refined integer-series hits lazily.

    Unlike :func:`search_integer_series`, this iterator does not globally rank
    or deduplicate the full result set. It is intended for streaming consumers
    that can process candidates incrementally.
    """
    if workers is None:
        workers = os.cpu_count() or 1
    workers = int(workers)
    if workers < 1:
        raise ValueError("workers must be >= 1")

    max_abs_A = _resolve_abs_limit(max_abs_A, max_abs_all)
    max_abs_B = _resolve_abs_limit(max_abs_B, max_abs_all)
    max_abs_K_num = _resolve_abs_limit(max_abs_K_num, max_abs_all)
    max_abs_K_den = _resolve_abs_limit(max_abs_K_den, max_abs_all)
    max_abs_base = _resolve_abs_limit(max_abs_base, max_abs_all)

    params = _parameter_grid(D_min, D_max, max_den, ab_pairs=ab_pairs)
    for _, _, _, series, _ in _iter_integer_series_hits_from_params(
        params=params,
        n_show=n_show,
        two_stage=two_stage,
        coarse_dps_schedule=coarse_dps_schedule,
        coarse_stable_repeats=coarse_stable_repeats,
        shortlist_size=shortlist_size,
        refine_dps_schedule=refine_dps_schedule,
        refine_stable_repeats=refine_stable_repeats,
        score_terms=score_terms,
        include_scores=include_scores,
        workers=workers,
        max_abs_A=max_abs_A,
        max_abs_B=max_abs_B,
        max_abs_K_num=max_abs_K_num,
        max_abs_K_den=max_abs_K_den,
        max_abs_base=max_abs_base,
        exclude_trivial=exclude_trivial,
    ):
        yield series


def search_integer_series(
    D_min=-100,
    D_max=-1,
    max_den=10,
    ab_pairs=None,
    n_show=5,
    two_stage=True,
    coarse_dps_schedule=(50, 80),
    coarse_stable_repeats=1,
    shortlist_size=None,
    refine_dps_schedule=(80, 120, 180),
    refine_stable_repeats=2,
    score_terms=10,
    include_scores=False,
    output_path=None,
    resume=False,
    workers=1,
    max_abs_all=None,
    max_abs_A=None,
    max_abs_B=None,
    max_abs_K_num=None,
    max_abs_K_den=None,
    max_abs_base=None,
    exclude_trivial=False,
):
    """Search for many 1/π series with integer coefficients.

    The function scans negative discriminants ``D`` in the inclusive range
    ``[D_min, D_max]`` and rational parameters ``a`` with denominator up to
    ``max_den`` (with ``b = 1-a``). When ``two_stage=True``, candidates are
    first screened at lower precision and then re-evaluated at higher
    precision. Results are sorted by a quality score favoring faster
    convergence and smaller coefficients.

    Parameters
    ----------
    D_min, D_max : int
        Inclusive range of negative discriminants to test.
    max_den : int
        Maximum denominator to use when generating ``a`` (``1 ≤ p < q ≤ max_den``).
    ab_pairs : iterable[tuple[Fraction, Fraction]] | None
        Optional explicit ``(a, b)`` parameter pairs. When provided, these are
        canonicalized and deduplicated, and ``max_den`` is ignored for pair
        generation.
    n_show : int
        Number of coefficients to compute via :func:`build_series`.
    two_stage : bool
        If true, run coarse screening before high-precision refinement.
    coarse_dps_schedule, refine_dps_schedule : tuple[int, ...]
        Precision schedules passed to :func:`build_series`.
    coarse_stable_repeats, refine_stable_repeats : int
        Stability repetitions for each stage.
    shortlist_size : int | None
        Maximum number of coarse candidates to refine. ``None`` refines all.
    score_terms : int
        Number of terms used for residual-based scoring.
    include_scores : bool
        If true, each output dict includes score diagnostics.
    output_path : str | os.PathLike | None
        Optional JSONL path for persisting discovered candidates.
    resume : bool
        If true and ``output_path`` exists, skip already persisted parameter
        triples and avoid rewriting duplicate result keys.
    workers : int
        Number of worker processes used in each search stage. Use ``1`` for
        sequential execution.
    max_abs_all : int | None
        Convenience global upper bound for ``|A|``, ``|B|``, ``|K_num|``,
        ``|K_den|``, and ``|base|`` unless overridden by specific limits.
    max_abs_A, max_abs_B, max_abs_K_num, max_abs_K_den, max_abs_base : int | None
        Optional upper bounds for each quantity.
    exclude_trivial : bool
        If true, drop trivial-form hits with ``A=-1`` and ``B=1``.

    Returns
    -------
    list of dict
        A list of dictionaries in the same format as returned by
        :func:`build_series`, augmented with the parameters ``a`` and ``b``
        used to generate each series. If ``include_scores=True``, diagnostics
        ``score_abs_lambda``, ``score_residual``, ``score_complexity`` are
        also included.
    """
    if output_path is not None:
        output_path = os.fspath(output_path)

    if workers is None:
        workers = os.cpu_count() or 1
    workers = int(workers)
    if workers < 1:
        raise ValueError("workers must be >= 1")

    max_abs_A = _resolve_abs_limit(max_abs_A, max_abs_all)
    max_abs_B = _resolve_abs_limit(max_abs_B, max_abs_all)
    max_abs_K_num = _resolve_abs_limit(max_abs_K_num, max_abs_all)
    max_abs_K_den = _resolve_abs_limit(max_abs_K_den, max_abs_all)
    max_abs_base = _resolve_abs_limit(max_abs_base, max_abs_all)

    seen_keys = set()
    seen_params = set()
    if output_path and resume:
        seen_keys, seen_params = _load_jsonl_state(output_path)

    params = _parameter_grid(D_min, D_max, max_den, ab_pairs=ab_pairs)
    if seen_params:
        params = (p for p in params if _param_key(*p) not in seen_params)

    dedup = {}
    for D, a, b, series, metrics in _iter_integer_series_hits_from_params(
        params=params,
        n_show=n_show,
        two_stage=two_stage,
        coarse_dps_schedule=coarse_dps_schedule,
        coarse_stable_repeats=coarse_stable_repeats,
        shortlist_size=shortlist_size,
        refine_dps_schedule=refine_dps_schedule,
        refine_stable_repeats=refine_stable_repeats,
        score_terms=score_terms,
        include_scores=include_scores,
        workers=workers,
        max_abs_A=max_abs_A,
        max_abs_B=max_abs_B,
        max_abs_K_num=max_abs_K_num,
        max_abs_K_den=max_abs_K_den,
        max_abs_base=max_abs_base,
        exclude_trivial=exclude_trivial,
    ):
        key = _series_result_key(series, a, b)
        if key in seen_keys:
            continue

        key = (
            D,
            a,
            b,
            int(series["A"]),
            int(series["B"]),
            series["K"],
            int(series["base"]) if series.get("base") else None,
        )
        existing = dedup.get(key)
        if existing is None or _score_key(metrics) < _score_key(existing[4]):
            dedup[key] = (D, a, b, series, metrics)

    ranked = sorted(
        dedup.values(),
        key=lambda item: (
            item[4]["abs_lambda"],
            item[4]["residual"],
            item[4]["complexity"],
            item[0],
            item[1].denominator,
            item[1].numerator,
        ),
    )

    results = []
    jsonl_records = []
    for D, a, b, series, metrics in ranked:
        key = _series_result_key(series, a, b)
        results.append(series)

        if output_path:
            jsonl_records.append(
                _series_to_json_record(
                    series=series,
                    a=a,
                    b=b,
                    metrics=metrics,
                    two_stage=two_stage,
                    coarse_dps_schedule=coarse_dps_schedule,
                    coarse_stable_repeats=coarse_stable_repeats,
                    refine_dps_schedule=refine_dps_schedule,
                    refine_stable_repeats=refine_stable_repeats,
                    score_terms=score_terms,
                    workers=workers,
                )
            )
            seen_keys.add(key)

    if output_path:
        mode = "a" if resume else "w"
        _write_jsonl_records(output_path, jsonl_records, mode)

    return results


def search_clean_integer_series(*args, require_clean=True, **kwargs):
    """Search and enrich results with exact algebraic lambda descriptions.

    Parameters are forwarded to :func:`search_integer_series`.  When
    ``require_clean`` is true, only candidates with a lambda-free integer
    rewrite are returned.
    """
    results = search_integer_series(*args, **kwargs)
    enriched = []
    for series in results:
        item = attach_clean_formula(series)
        if require_clean and "clean" not in item:
            continue
        enriched.append(item)

    return sorted(
        enriched,
        key=lambda item: (
            item.get("clean", {}).get("term_denominator", 10 ** 100),
            _series_complexity(item),
            item["D"],
        ),
    )


def parse_fraction(text):
    """Parse a rational number for CLI arguments."""
    try:
        return Fraction(text)
    except Exception as exc:
        raise argparse.ArgumentTypeError(f"invalid rational value: {text}") from exc


def parse_dps_schedule(text):
    """Parse a comma-separated precision schedule, e.g. ``80,120,180``."""
    if isinstance(text, (tuple, list)):
        parts = [int(x) for x in text]
    else:
        items = [x.strip() for x in str(text).split(",") if x.strip()]
        if not items:
            raise argparse.ArgumentTypeError("dps schedule must not be empty")
        try:
            parts = [int(x) for x in items]
        except ValueError as exc:
            raise argparse.ArgumentTypeError(
                f"invalid dps schedule: {text}"
            ) from exc

    if any(p <= 0 for p in parts):
        raise argparse.ArgumentTypeError("dps values must be positive integers")
    return tuple(parts)


def parse_fraction_tuple(text):
    """Parse comma-separated fractions for hypergeometric parameters."""
    if isinstance(text, (tuple, list)):
        parts = [Fraction(x) for x in text]
    else:
        items = [x.strip() for x in str(text).split(",") if x.strip()]
        if not items:
            raise argparse.ArgumentTypeError("parameter list must not be empty")
        try:
            parts = [Fraction(x) for x in items]
        except Exception as exc:
            raise argparse.ArgumentTypeError(
                f"invalid parameter list: {text}"
            ) from exc
    return tuple(parts)


def parse_int_tuple(text):
    """Parse comma-separated integers."""
    if isinstance(text, (tuple, list)):
        parts = [int(x) for x in text]
    else:
        items = [x.strip() for x in str(text).split(",") if x.strip()]
        if not items:
            raise argparse.ArgumentTypeError("integer list must not be empty")
        try:
            parts = [int(x) for x in items]
        except ValueError as exc:
            raise argparse.ArgumentTypeError(
                f"invalid integer list: {text}"
            ) from exc
    if any(p <= 0 for p in parts):
        raise argparse.ArgumentTypeError("integer list values must be positive")
    return tuple(parts)


def _print_build_result(series):
    """Pretty-print a single build result."""
    for key in ("D", "λ", "A", "B", "K", "base", "coeffs"):
        if key in series:
            print(f"{key:8} : {series[key]}")
    if "lambda_algebraic" in series:
        algebraic = series["lambda_algebraic"]
        if algebraic.get("available"):
            print(f"{'j':8} : {algebraic['j']}")
            print(f"{'λ poly':8} : {algebraic['selected_polynomial']}")
        else:
            print(f"{'λ poly':8} : unavailable ({algebraic.get('reason')})")
    if "clean" in series:
        clean = series["clean"]
        print(f"{'clean':8} : {clean['kind']}")
        print(f"{'pref':8} : {clean['prefactor']}")
        print(f"{'denom':8} : {clean['term_denominator']}")
        if "trace_initial" in clean:
            print(f"{'trace':8} : init={clean['trace_initial']} recurrence={clean['trace_recurrence']}")
        print(f"{'terms':8} : {clean['integer_terms']}")


def _print_search_results(results, include_scores=False, limit=None, include_clean=False):
    """Pretty-print search results in ranking order."""
    if limit is None:
        limit = len(results)
    shown = results[: max(0, int(limit))]
    for res in shown:
        line = (
            f"D={res['D']:>3} a={res['a']} b={res['b']} "
            f"A={res['A']} B={res['B']} K={res['K']} base={res['base']}"
        )
        if include_scores:
            line += (
                f" | |lambda|={res['score_abs_lambda']}"
                f" residual={res['score_residual']}"
                f" complexity={res['score_complexity']}"
            )
        if include_clean:
            clean = res.get("clean")
            if clean:
                line += (
                    f" | clean={clean['kind']}"
                    f" pref={clean['prefactor']}"
                    f" denom={clean['term_denominator']}"
                )
            elif "lambda_algebraic" in res:
                algebraic = res["lambda_algebraic"]
                if algebraic.get("available"):
                    line += (
                        f" | lambda_degree={algebraic['selected_degree']}"
                        f" poly={algebraic['selected_polynomial']}"
                    )
        print(line)
    print(f"results={len(results)} shown={len(shown)}")


def _print_sato_results(results, limit=None):
    """Pretty-print 3F2 Ramanujan-Sato search results."""
    if limit is None:
        limit = len(results)
    shown = results[: max(0, int(limit))]
    for res in shown:
        line = (
            f"params={res['params_text']} root={res['root']} "
            f"Q={res['term_denominator']} A={res['A']} B={res['B']} "
            f"pref={res['prefactor']} residual={mp.nstr(res['residual'], 12)}"
        )
        print(line)
        print(f"  coeffs={res['coeffs']}")
    print(f"results={len(results)} shown={len(shown)}")


def _run_demo():
    """Run the original demo behavior when called without a subcommand."""
    series = build_series(D=-7, a=Fraction(1, 2), b=Fraction(1, 2))
    print("\n=== 1/pi series for D = -7 ===")
    _print_build_result(series)
    print("\n=== search example (D in [-12,-7], denominators <=2) ===")
    results = search_integer_series(D_min=-12, D_max=-7, max_den=2, n_show=2, shortlist_size=5)
    _print_search_results(results, include_scores=False, limit=5)


def build_cli_parser():
    """Construct the command-line parser."""
    parser = argparse.ArgumentParser(
        description="Ramanujan-type 1/pi series builder and search tool."
    )
    subparsers = parser.add_subparsers(dest="command")

    build_p = subparsers.add_parser("build", help="build a single series")
    build_p.add_argument("--D", type=int, default=-7, help="negative discriminant")
    build_p.add_argument("--a", type=parse_fraction, default=Fraction(1, 2), help="rational a (e.g. 1/2)")
    build_p.add_argument("--b", type=parse_fraction, default=Fraction(1, 2), help="rational b (e.g. 1/2)")
    build_p.add_argument("--n-show", type=int, default=5, help="number of displayed coefficients")
    build_p.add_argument(
        "--dps-schedule",
        type=parse_dps_schedule,
        default=(80, 120, 180),
        help="comma-separated precision schedule (e.g. 80,120,180)",
    )
    build_p.add_argument("--stable-repeats", type=int, default=2, help="required consecutive stable runs")
    build_p.add_argument(
        "--clean",
        action="store_true",
        help="attach exact algebraic lambda data and any lambda-free rewrite",
    )

    search_p = subparsers.add_parser("search", help="search for candidate integer series")
    search_p.add_argument("--D-min", type=int, default=-100, help="minimum D (inclusive)")
    search_p.add_argument("--D-max", type=int, default=-1, help="maximum D (inclusive)")
    search_p.add_argument("--max-den", type=int, default=10, help="maximum denominator for a,b")
    search_p.add_argument("--n-show", type=int, default=5, help="number of displayed coefficients")
    search_p.add_argument("--single-stage", action="store_true", help="disable coarse-to-refine two-stage search")
    search_p.add_argument(
        "--coarse-dps-schedule",
        type=parse_dps_schedule,
        default=(50, 80),
        help="comma-separated coarse precision schedule",
    )
    search_p.add_argument("--coarse-stable-repeats", type=int, default=1, help="coarse stage stability repeats")
    search_p.add_argument("--shortlist-size", type=int, default=None, help="max coarse candidates to refine")
    search_p.add_argument(
        "--refine-dps-schedule",
        type=parse_dps_schedule,
        default=(80, 120, 180),
        help="comma-separated refine precision schedule",
    )
    search_p.add_argument("--refine-stable-repeats", type=int, default=2, help="refine stage stability repeats")
    search_p.add_argument("--score-terms", type=int, default=10, help="terms used for residual scoring")
    search_p.add_argument(
        "--workers",
        type=int,
        default=1,
        help="number of worker processes for stage evaluation",
    )
    search_p.add_argument(
        "--max-abs-all",
        type=int,
        default=None,
        help="global upper bound for |A|, |B|, |K_num|, |K_den|, and |base|",
    )
    search_p.add_argument("--max-abs-A", type=int, default=None, help="upper bound for |A|")
    search_p.add_argument("--max-abs-B", type=int, default=None, help="upper bound for |B|")
    search_p.add_argument("--max-abs-k-num", type=int, default=None, help="upper bound for |K numerator|")
    search_p.add_argument("--max-abs-k-den", type=int, default=None, help="upper bound for |K denominator|")
    search_p.add_argument("--max-abs-base", type=int, default=None, help="upper bound for |base|")
    search_p.add_argument(
        "--exclude-trivial",
        action="store_true",
        help="drop trivial hits where A=-1 and B=1",
    )
    search_p.add_argument(
        "--clean",
        action="store_true",
        help="attach exact algebraic lambda data to printed results",
    )
    search_p.add_argument(
        "--require-clean",
        action="store_true",
        help="show only results with a lambda-free integer rewrite",
    )
    search_p.add_argument("--include-scores", action="store_true", help="include score diagnostics in output")
    search_p.add_argument("--output-path", type=str, default=None, help="optional JSONL output path")
    search_p.add_argument("--resume", action="store_true", help="resume from an existing JSONL file")
    search_p.add_argument("--limit", type=int, default=20, help="maximum number of printed results")

    sato_p = subparsers.add_parser(
        "sato-search",
        help="search 3F2 Ramanujan-Sato formulas with radical prefactors",
    )
    sato_p.add_argument(
        "--params",
        type=parse_fraction_tuple,
        default=DEFAULT_RAMANUJAN_SATO_PARAMS,
        help="comma-separated numerator parameters, e.g. 1/4,1/2,3/4",
    )
    sato_p.add_argument("--root-min", type=int, default=5, help="minimum root m for Q=m^power")
    sato_p.add_argument("--root-max", type=int, default=500, help="maximum root m for Q=m^power")
    sato_p.add_argument("--root-power", type=int, default=4, help="power in Q=m^power")
    sato_p.add_argument(
        "--denominator-sign",
        choices=("positive", "negative", "both"),
        default="positive",
        help="sign of Q in the term denominator",
    )
    sato_p.add_argument(
        "--radicands",
        type=parse_int_tuple,
        default=_squarefree_numbers(15),
        help="comma-separated radical squarefree candidates",
    )
    sato_p.add_argument("--terms", type=int, default=8, help="minimum coefficient depth used for setup")
    sato_p.add_argument("--validation-terms", type=int, default=12, help="terms used for residual validation")
    sato_p.add_argument("--dps", type=int, default=100, help="working precision")
    sato_p.add_argument("--maxcoeff", type=int, default=100000, help="PSLQ max coefficient")
    sato_p.add_argument("--n-show", type=int, default=5, help="number of displayed integer coefficients")
    sato_p.add_argument("--limit", type=int, default=20, help="maximum number of printed results")

    return parser


def main(argv=None):
    """CLI entrypoint."""
    parser = build_cli_parser()
    args = parser.parse_args(argv)

    if args.command is None:
        _run_demo()
        return 0

    if args.command == "build":
        builder = build_clean_series if args.clean else build_series
        series = builder(
            D=args.D,
            a=args.a,
            b=args.b,
            n_show=args.n_show,
            dps_schedule=args.dps_schedule,
            stable_repeats=args.stable_repeats,
        )
        _print_build_result(series)
        return 0

    if args.command == "search":
        results = search_integer_series(
            D_min=args.D_min,
            D_max=args.D_max,
            max_den=args.max_den,
            n_show=args.n_show,
            two_stage=not args.single_stage,
            coarse_dps_schedule=args.coarse_dps_schedule,
            coarse_stable_repeats=args.coarse_stable_repeats,
            shortlist_size=args.shortlist_size,
            refine_dps_schedule=args.refine_dps_schedule,
            refine_stable_repeats=args.refine_stable_repeats,
            score_terms=args.score_terms,
            workers=args.workers,
            max_abs_all=args.max_abs_all,
            max_abs_A=args.max_abs_A,
            max_abs_B=args.max_abs_B,
            max_abs_K_num=args.max_abs_k_num,
            max_abs_K_den=args.max_abs_k_den,
            max_abs_base=args.max_abs_base,
            exclude_trivial=args.exclude_trivial,
            include_scores=args.include_scores,
            output_path=args.output_path,
            resume=args.resume,
        )
        if args.clean or args.require_clean:
            results = [attach_clean_formula(res) for res in results]
            if args.require_clean:
                results = [res for res in results if "clean" in res]
        _print_search_results(
            results,
            include_scores=args.include_scores,
            limit=args.limit,
            include_clean=args.clean or args.require_clean,
        )
        return 0

    if args.command == "sato-search":
        denominator_signs = {
            "positive": (1,),
            "negative": (-1,),
            "both": (1, -1),
        }[args.denominator_sign]
        results = search_ramanujan_sato_series(
            params=args.params,
            root_min=args.root_min,
            root_max=args.root_max,
            root_power=args.root_power,
            denominator_signs=denominator_signs,
            radicands=args.radicands,
            terms=args.terms,
            dps=args.dps,
            maxcoeff=args.maxcoeff,
            n_show=args.n_show,
            validation_terms=args.validation_terms,
            limit=args.limit,
        )
        _print_sato_results(results, limit=args.limit)
        return 0

    parser.error(f"unsupported command: {args.command}")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
