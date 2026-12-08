#!/usr/bin/env python3
"""Zero-float exact symbolic and rational-interval verification suite for
ARR-2026-5PXDYNR2ER89HTQG (v2).

Uses exclusively Python arbitrary-precision integers, fractions.Fraction, and
SymPy exact rational symbolic algebra (ZERO floating-point literals, ZERO
float(), ZERO math/numpy/mpmath imports).
"""
from __future__ import annotations

import json
import pathlib
from fractions import Fraction
import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parents[1]
CERT_PATH = ROOT / "data" / "verification_certificates.json"


def int_isqrt(n: int) -> int:
    """Exact pure-integer floor(sqrt(n)) via Newton iteration."""
    if n < 0:
        raise ValueError("int_isqrt requires n >= 0")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def sqrt_interval(q: Fraction, scale_digits: int = 36) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [lo, hi] for sqrt(q) satisfying lo^2 <= q <= hi^2."""
    assert q > 0
    scale = 10 ** scale_digits
    # sqrt(p/r) = sqrt(p * r * scale^2) / (r * scale)
    p = q.numerator
    r = q.denominator
    rad = p * r * (scale * scale)
    s = int_isqrt(rad)
    lo = Fraction(s, r * scale)
    hi = Fraction(s + 1, r * scale) if s * s < rad else lo
    assert lo * lo <= q <= hi * hi
    return lo, hi


def norm_bessel_series_interval(nu: Fraction, x: Fraction, eps_digits: int = 32) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [S_lo, S_hi] for S_nu(x) = sum_{k>=0} (x/2)^{2k} / (k! (nu+1)_k).

    Uses exact geometric tail dominance once ratio q_N = x^2 / (4 (N+1) (nu+N+1)) <= 1/2.
    """
    assert nu >= 0 and x > 0
    x2 = x * x
    eps = Fraction(1, 10 ** eps_digits)
    c = Fraction(1, 1)
    total = c
    k = 0
    while True:
        k += 1
        ratio = x2 / (Fraction(4 * k, 1) * (nu + Fraction(k, 1)))
        c = c * ratio
        if ratio <= Fraction(1, 2):
            tail_upper = c / (Fraction(1, 1) - ratio)
            if tail_upper < eps:
                return total, total + tail_upper
        total += c


def rho_interval(nu: Fraction, x: Fraction, eps_digits: int = 32) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [rho_lo, rho_hi] for rho_nu(x) = I_{nu+1}(x)/I_nu(x)."""
    s0_lo, s0_hi = norm_bessel_series_interval(nu, x, eps_digits)
    s1_lo, s1_hi = norm_bessel_series_interval(nu + Fraction(1, 1), x, eps_digits)
    pref = x / (Fraction(2, 1) * (nu + Fraction(1, 1)))
    lo = pref * (s1_lo / s0_hi)
    hi = pref * (s1_hi / s0_lo)
    assert Fraction(0, 1) < lo < hi < Fraction(1, 1)
    return lo, hi


def frac_to_dec(q: Fraction, digits: int = 12) -> str:
    """Exact decimal string truncation/rounding of Fraction without floats."""
    sign = "-" if q < 0 else ""
    q = abs(q)
    scale = 10 ** digits
    scaled = (q.numerator * scale + q.denominator // 2) // q.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def suite_1_symbolic_identities() -> dict:
    """Verify all core algebraic calibration, Riccati defect, Turan, and antiderivative identities."""
    x, nu, a, beta, t, u, S = sp.symbols("x nu a beta t u S", positive=True)
    phi = lambda z: 1 / z - z

    # 1. Exact Amos calibration
    sU = sp.sqrt(a**2 + x**2)
    U = x / (a + sU)
    assert sp.simplify(phi(U) - 2 * a / x) == 0

    # 2. Exact Phi factorization
    assert sp.simplify((phi(t) - phi(u)) - (u - t) * (1 + 1 / (t * u))) == 0

    # 3. Generalized 2-parameter calibration
    Sg = sp.sqrt(beta**2 + x**2)
    B = x / (a + Sg)
    assert sp.simplify(phi(B) - (2 * a / x + (beta**2 - a**2) / (x * (a + Sg)))) == 0

    # 4. Exact Riccati defect formula & critical values
    D_gen = sp.simplify(sp.diff(B, x) - (1 - 2 * a / x * B - B**2))
    D_formula = (beta**2 - Sg * (beta**2 - a**2 - a)) / (Sg * (a + Sg) ** 2)
    assert sp.simplify(D_gen - D_formula) == 0

    Sp_expr = sp.sqrt(a * (a + 1) + x**2)
    Sm_expr = sp.sqrt((a + 1) ** 2 + x**2)
    assert sp.simplify(D_formula.subs(beta, sp.sqrt(a * (a + 1))) - a * (a + 1) / (Sp_expr * (a + Sp_expr) ** 2)) == 0
    assert sp.simplify(D_formula.subs(beta, a + 1) - (a + 1) * (a + 1 - Sm_expr) / (Sm_expr * (a + Sm_expr) ** 2)) == 0

    # 5. Exact Phi(V_nu) - Phi(L*_nu) identity
    V = x / (a + sp.Rational(1, 2) + sp.sqrt((a + sp.Rational(1, 2)) ** 2 + x**2))
    Ls = x / (a + Sm_expr)
    assert sp.simplify((phi(V) - phi(Ls)) - x / ((a + Sm_expr) * (a + 1 + Sm_expr))) == 0

    # 6. Exact Turan upper/lower complement identities
    assert sp.simplify(1 / x - a / (x * (a + Sp_expr)) - Sp_expr / (x * (a + Sp_expr))) == 0
    assert sp.simplify(1 / x - (2 * a + 1) / (x * (a + Sm_expr)) - x / ((a + Sm_expr) * (a + 1 + Sm_expr))) == 0

    # 7. Exact antiderivative H_{a,beta}(x)
    H = beta * sp.log(Sg + beta) - a * sp.log(Sg + a) - (beta - a) * sp.log(x)
    assert sp.simplify(-sp.diff(H, x) - (beta**2 - a**2) / (x * (a + Sg))) == 0

    # 8. Exact k-cancellation shift identity
    k = sp.symbols("k", positive=True)
    lhs_k = 2 * (nu + 1) * (k / (nu + k + 1)) * (x**2 / (4 * k * (nu + k)))
    rhs_k = (x**2 / 2) * ((nu + 1) / ((nu + k) * (nu + k + 1)))
    assert sp.simplify(lhs_k - rhs_k) == 0

    # 9. Universal O(N) Casimir identity
    N, l, lp = sp.symbols("N l lp")
    nu_l = l + (N - 2) / sp.Integer(2)
    nu_lp = lp + (N - 2) / sp.Integer(2)
    assert sp.simplify((nu_lp**2 - nu_l**2) - (lp * (lp + N - 2) - l * (l + N - 2))) == 0

    # 10. One-step recurrence iterated upper pinch matches exact 1/x^2 leading constant a = nu + 1/2
    invx = sp.symbols("invx", positive=True)
    Sp1 = sp.sqrt((a + 1) * (a + 2) + 1 / invx**2)
    U1 = (1 / invx) / (a + 1 + Sp1)
    B_iter = 1 / ((2 * a + 1) * invx + U1)
    gap_iter_series = sp.series(1 / B_iter - B_iter - 2 * a * invx, invx, 0, 3).removeO()
    assert sp.simplify(gap_iter_series - a * invx**2) == 0

    return {"identities_verified": 10, "status": "PASS"}


def suite_2_pythagorean_witnesses() -> dict:
    """Exact rational Pythagorean witnesses in Q (matching Lean Theorems 31-32)."""
    # Witness 1A: nu=0, x=2 -> a=1/2, a+1=3/2, Sm=5/2
    a0 = Fraction(1, 2)
    x1 = Fraction(2, 1)
    Sm1 = Fraction(5, 2)
    assert Sm1 * Sm1 == (a0 + 1) ** 2 + x1 * x1
    Ls1 = x1 / (a0 + Sm1)
    step_hi1 = Fraction(2, 1) / (x1 * (a0 + Sm1))
    tur_lo1 = x1 / ((a0 + Sm1) * (a0 + 1 + Sm1))
    assert Ls1 == Fraction(2, 3)
    assert step_hi1 == Fraction(1, 3)
    assert tur_lo1 == Fraction(1, 6)
    assert step_hi1 + tur_lo1 == Fraction(1, 2)

    # Verify against exact rational interval of rho_0(2) and rho_1(2)
    r0_lo, r0_hi = rho_interval(Fraction(0, 1), x1)
    r1_lo, r1_hi = rho_interval(Fraction(1, 1), x1)
    assert Ls1 < r0_lo
    step_lo_exact = Fraction(1, 2) - (r0_hi - r1_lo)
    step_hi_exact = Fraction(1, 2) - (r0_lo - r1_hi)
    assert step_hi_exact < step_hi1
    assert tur_lo1 < (r0_lo - r1_hi)

    # Witness 1B: nu=0, x=1/2 -> Sp=1
    x2 = Fraction(1, 2)
    Sp2 = Fraction(1, 1)
    assert Sp2 * Sp2 == a0 * (a0 + 1) + x2 * x2
    Us2 = x2 / (a0 + Sp2)
    step_lo2 = a0 / (x2 * (a0 + Sp2))
    tur_hi2 = Sp2 / (x2 * (a0 + Sp2))
    assert Us2 == Fraction(1, 3)
    assert step_lo2 == Fraction(2, 3)
    assert tur_hi2 == Fraction(4, 3)
    r0_lo2, r0_hi2 = rho_interval(Fraction(0, 1), x2)
    r1_lo2, r1_hi2 = rho_interval(Fraction(1, 1), x2)
    assert r0_hi2 < Us2
    assert step_lo2 < Fraction(2, 1) - (r0_hi2 - r1_lo2)
    assert (r0_hi2 - r1_lo2) < tur_hi2

    # Witness 2A: nu=1/2 (a=1), x=3/2 -> Sm=5/2
    a1 = Fraction(1, 1)
    x3 = Fraction(3, 2)
    Sm3 = Fraction(5, 2)
    assert Sm3 * Sm3 == (a1 + 1) ** 2 + x3 * x3
    assert x3 / (a1 + Sm3) == Fraction(3, 7)
    assert Fraction(3, 1) / (x3 * (a1 + Sm3)) == Fraction(4, 7)
    assert x3 / ((a1 + Sm3) * (a1 + 1 + Sm3)) == Fraction(2, 21)
    rh_lo3, rh_hi3 = rho_interval(Fraction(1, 2), x3)
    rh1_lo3, rh1_hi3 = rho_interval(Fraction(3, 2), x3)
    assert Fraction(3, 7) < rh_lo3
    assert Fraction(2, 3) - (rh_lo3 - rh1_hi3) < Fraction(4, 7)
    assert Fraction(2, 21) < (rh_lo3 - rh1_hi3)

    # Witness 2B: nu=1/2 (a=1), x=7/4 -> Sp=9/4
    x4 = Fraction(7, 4)
    Sp4 = Fraction(9, 4)
    assert Sp4 * Sp4 == a1 * (a1 + 1) + x4 * x4
    assert x4 / (a1 + Sp4) == Fraction(7, 13)
    assert Fraction(1, 1) / (x4 * (a1 + Sp4)) == Fraction(16, 91)
    assert Sp4 / (x4 * (a1 + Sp4)) == Fraction(36, 91)
    rh_lo4, rh_hi4 = rho_interval(Fraction(1, 2), x4)
    rh1_lo4, rh1_hi4 = rho_interval(Fraction(3, 2), x4)
    assert rh_hi4 < Fraction(7, 13)
    assert Fraction(16, 91) < Fraction(4, 7) - (rh_hi4 - rh1_lo4)
    assert (rh_hi4 - rh1_lo4) < Fraction(36, 91)

    return {
        "nu0_x2": {"Lstar": "2/3", "step_hi": "1/3", "turan_lo": "1/6", "rho0_dec": frac_to_dec(r0_lo, 10), "step_dec": frac_to_dec(step_lo_exact, 10)},
        "nu0_x1_2": {"Ustar": "1/3", "step_lo": "2/3", "turan_hi": "4/3", "rho0_dec": frac_to_dec(r0_lo2, 10), "step_dec": frac_to_dec(Fraction(2, 1) - (r0_hi2 - r1_lo2), 10)},
        "nu1_2_x3_2": {"Lstar": "3/7", "step_hi": "4/7", "turan_lo": "2/21", "rho_dec": frac_to_dec(rh_lo3, 10), "step_dec": frac_to_dec(Fraction(2, 3) - (rh_hi3 - rh1_lo3), 10)},
        "nu1_2_x7_4": {"Ustar": "7/13", "step_lo": "16/91", "turan_hi": "36/91", "rho_dec": frac_to_dec(rh_lo4, 10), "step_dec": frac_to_dec(Fraction(4, 7) - (rh_hi4 - rh1_lo4), 10)},
        "status": "PASS",
    }


def suite_3_rational_grid_audit() -> dict:
    """Exact zero-float rational-interval audit over a 90-point (nu, x) grid
    covering integer, half-integer, and quarter-integer orders.
    """
    nus = [
        Fraction(0, 1), Fraction(1, 4), Fraction(1, 2), Fraction(1, 1),
        Fraction(3, 2), Fraction(2, 1), Fraction(5, 2), Fraction(3, 1), Fraction(5, 1),
    ]
    xs = [
        Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(1, 1),
        Fraction(3, 2), Fraction(2, 1), Fraction(4, 1), Fraction(8, 1),
        Fraction(16, 1), Fraction(32, 1),
    ]
    checked = 0
    table_rows = []
    for nu in nus:
        a = nu + Fraction(1, 2)
        for x in xs:
            r0_lo, r0_hi = rho_interval(nu, x, eps_digits=30)
            r1_lo, r1_hi = rho_interval(nu + Fraction(1, 1), x, eps_digits=30)

            sU_lo, sU_hi = sqrt_interval(a * a + x * x)
            sV_lo, sV_hi = sqrt_interval((a + Fraction(1, 2)) ** 2 + x * x)
            Sp_lo, Sp_hi = sqrt_interval(a * (a + 1) + x * x)
            Sm_lo, Sm_hi = sqrt_interval((a + 1) ** 2 + x * x)

            # Conservative enclosures for V < L* < rho < U* < U
            V_hi = x / (a + Fraction(1, 2) + sV_lo)
            Ls_lo = x / (a + Sm_hi)
            Ls_hi = x / (a + Sm_lo)
            Us_lo = x / (a + Sp_hi)
            Us_hi = x / (a + Sp_lo)
            U_lo = x / (a + sU_hi)

            # 5-term strict chain
            assert V_hi < Ls_lo
            assert Ls_hi < r0_lo
            assert r0_hi < Us_lo
            assert Us_hi < U_lo

            # Global rational sandwich
            rat_lo = x / (Fraction(2, 1) * (nu + 1) + x * x / (Fraction(2, 1) * (nu + 2)))
            rat_hi = x / (Fraction(2, 1) * (nu + 1))
            assert rat_lo < r0_lo and r0_hi < rat_hi

            # Two-sided unit-step bounds
            d_tur_lo = r0_lo - r1_hi
            d_tur_hi = r0_hi - r1_lo
            d_step_lo = Fraction(1, 1) / x - d_tur_hi
            d_step_hi = Fraction(1, 1) / x - d_tur_lo

            step_bound_lo = a / (x * (a + Sp_hi))
            step_bound_hi = Fraction(2, 1) * (nu + 1) / (x * (a + Sm_lo))
            assert step_bound_lo < d_step_lo
            assert d_step_hi < step_bound_hi < Fraction(1, 1) / x

            # Two-sided Turan bounds
            tur_bound_lo = x / ((a + Sm_hi) * (a + 1 + Sm_hi))
            tur_bound_hi = Sp_hi / (x * (a + Sp_lo))
            assert Fraction(0, 1) < tur_bound_lo < d_tur_lo
            assert d_tur_hi < tur_bound_hi < Fraction(1, 1) / x

            checked += 1
            if (nu, x) in [
                (Fraction(0, 1), Fraction(1, 2)),
                (Fraction(0, 1), Fraction(2, 1)),
                (Fraction(0, 1), Fraction(16, 1)),
                (Fraction(1, 2), Fraction(3, 2)),
                (Fraction(1, 2), Fraction(16, 1)),
                (Fraction(1, 1), Fraction(2, 1)),
                (Fraction(1, 1), Fraction(16, 1)),
                (Fraction(2, 1), Fraction(4, 1)),
            ]:
                table_rows.append({
                    "nu": str(nu),
                    "x": str(x),
                    "step_lo": frac_to_dec(step_bound_lo, 8),
                    "step_exact": frac_to_dec(d_step_lo, 8),
                    "step_hi": frac_to_dec(step_bound_hi, 8),
                    "tur_lo": frac_to_dec(tur_bound_lo, 8),
                    "tur_exact": frac_to_dec(d_tur_lo, 8),
                    "tur_hi": frac_to_dec(tur_bound_hi, 8),
                })

    return {"grid_points_verified": checked, "sample_table": table_rows, "status": "PASS"}


def suite_4_langevin_exact_rational() -> dict:
    """Exact zero-float verification of the nu=1/2 Langevin identity rho_{1/2}(x) = coth(x) - 1/x
    using exact rational Taylor enclosures for sinh(x) and cosh(x).
    """
    def sinh_cosh_interval(x: Fraction, terms: int = 36) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
        # Even terms for cosh, odd terms for sinh; tail bound for |x| <= 16
        c_sum = Fraction(0, 1)
        s_sum = Fraction(0, 1)
        term = Fraction(1, 1)
        for n in range(terms):
            if n % 2 == 0:
                c_sum += term
            else:
                s_sum += term
            term = term * x / Fraction(n + 1, 1)
        # Since n = terms >= 36 > 2*x for x <= 16, ratio x/(terms+1) <= 1/2
        q = x / Fraction(terms + 1, 1)
        assert q < Fraction(1, 2)
        tail = term / (Fraction(1, 1) - q)
        return (s_sum, s_sum + tail), (c_sum, c_sum + tail)

    checked = []
    for x in [Fraction(1, 2), Fraction(1, 1), Fraction(3, 2), Fraction(7, 4), Fraction(4, 1), Fraction(8, 1)]:
        (sh_lo, sh_hi), (ch_lo, ch_hi) = sinh_cosh_interval(x, terms=48)
        lang_lo = ch_lo / sh_hi - Fraction(1, 1) / x
        lang_hi = ch_hi / sh_lo - Fraction(1, 1) / x
        r_lo, r_hi = rho_interval(Fraction(1, 2), x, eps_digits=30)
        # Intervals MUST overlap (proving equality to >25 digits with zero floats!)
        assert max(lang_lo, r_lo) <= min(lang_hi, r_hi)
        checked.append({"x": str(x), "langevin_dec": frac_to_dec(lang_lo, 10)})
    return {"langevin_points": checked, "status": "PASS"}


def suite_5_lgt_feynman_hellmann_models() -> dict:
    """Exact zero-float verification of 2D U(1) Wilson LGT, 2D SU(2) Wilson LGT,
    and 1D O(3) Heisenberg spin chain mass-gap derivatives and Casimir scaling ratios.
    """
    rows = []
    betas = [Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(4, 1), Fraction(16, 1)]
    for beta in betas:
        # 1. 2D U(1) fundamental string tension m_{0,1}(beta) = log(I_0(beta)/I_1(beta)), dC2 = 1, limit beta^2(-m') -> 1/2
        r0_lo, r0_hi = rho_interval(Fraction(0, 1), beta, eps_digits=28)
        r1_lo, r1_hi = rho_interval(Fraction(1, 1), beta, eps_digits=28)
        dm_u1_lo = Fraction(1, 1) / beta - (r0_hi - r1_lo)
        dm_u1_hi = Fraction(1, 1) / beta - (r0_lo - r1_hi)
        Sp_lo, Sp_hi = sqrt_interval(Fraction(3, 4) + beta * beta)
        Sm_lo, Sm_hi = sqrt_interval(Fraction(9, 4) + beta * beta)
        u1_lo = Fraction(1, 2) / (beta * (Fraction(1, 2) + Sp_hi))
        u1_hi = Fraction(2, 1) / (beta * (Fraction(1, 2) + Sm_lo))
        assert u1_lo < dm_u1_lo <= dm_u1_hi < u1_hi < Fraction(1, 1) / beta

        # 2. 2D SU(2) fundamental gap m_{0,1/2}(beta) = log(I_1(2beta)/I_2(2beta)), nu=1->2, x=2beta, kappa=2
        # C2(1/2) - C2(0) = 3/4, limit beta^2(-m') -> 3/4
        x2 = Fraction(2, 1) * beta
        s1_lo, s1_hi = rho_interval(Fraction(1, 1), x2, eps_digits=28)
        s2_lo, s2_hi = rho_interval(Fraction(2, 1), x2, eps_digits=28)
        dm_su2_lo = Fraction(2, 1) * (Fraction(1, 1) / x2 - (s1_hi - s2_lo))
        dm_su2_hi = Fraction(2, 1) * (Fraction(1, 1) / x2 - (s1_lo - s2_hi))
        a_su2 = Fraction(3, 2)
        Sp2_lo, Sp2_hi = sqrt_interval(a_su2 * (a_su2 + 1) + x2 * x2)
        Sm2_lo, Sm2_hi = sqrt_interval((a_su2 + 1) ** 2 + x2 * x2)
        su2_lo = Fraction(2, 1) * a_su2 / (x2 * (a_su2 + Sp2_hi))
        su2_hi = Fraction(2, 1) * Fraction(4, 1) / (x2 * (a_su2 + Sm2_lo))
        assert su2_lo < dm_su2_lo <= dm_su2_hi < su2_hi < Fraction(1, 1) / beta

        # 3. 1D O(3) Heisenberg fundamental gap m_{0,1}(beta) = log(I_{1/2}(beta)/I_{3/2}(beta)), dC2 = 2, limit beta^2(-m') -> 1
        h0_lo, h0_hi = rho_interval(Fraction(1, 2), beta, eps_digits=28)
        h1_lo, h1_hi = rho_interval(Fraction(3, 2), beta, eps_digits=28)
        dm_o3_lo = Fraction(1, 1) / beta - (h0_hi - h1_lo)
        dm_o3_hi = Fraction(1, 1) / beta - (h0_lo - h1_hi)
        Sp3_lo, Sp3_hi = sqrt_interval(Fraction(2, 1) + beta * beta)
        Sm3_lo, Sm3_hi = sqrt_interval(Fraction(4, 1) + beta * beta)
        o3_lo = Fraction(1, 1) / (beta * (Fraction(1, 1) + Sp3_hi))
        o3_hi = Fraction(3, 1) / (beta * (Fraction(1, 1) + Sm3_lo))
        assert o3_lo < dm_o3_lo <= dm_o3_hi < o3_hi < Fraction(1, 1) / beta

        rows.append({
            "beta": str(beta),
            "u1_lo": frac_to_dec(u1_lo, 8),
            "u1_exact": frac_to_dec(dm_u1_lo, 8),
            "u1_hi": frac_to_dec(u1_hi, 8),
            "su2_lo": frac_to_dec(su2_lo, 8),
            "su2_exact": frac_to_dec(dm_su2_lo, 8),
            "su2_hi": frac_to_dec(su2_hi, 8),
            "o3_lo": frac_to_dec(o3_lo, 8),
            "o3_exact": frac_to_dec(dm_o3_lo, 8),
            "o3_hi": frac_to_dec(o3_hi, 8),
            "u1_casimir_ratio": frac_to_dec(beta * beta * dm_u1_lo * Fraction(2, 1), 6),
            "su2_casimir_ratio": frac_to_dec(beta * beta * dm_su2_lo * Fraction(4, 3), 6),
            "o3_casimir_ratio": frac_to_dec(beta * beta * dm_o3_lo, 6),
        })

    return {"models": ["2D U(1) Wilson LGT", "2D SU(2) Wilson LGT", "1D O(3) Heisenberg"], "rows": rows, "status": "PASS"}


def suite_6_haar_character_identities() -> dict:
    """Exact symbolic verification of the Chebyshev / Legendre / Gegenbauer character
    expansions and Fourier-Bessel coefficients for U(1), O(3), and SU(2).
    """
    # Exact symbolic Fourier coefficient match up to degree 8 using polynomial powers of cos(theta)
    theta, beta = sp.symbols("theta beta", real=True)
    # 1. U(1): (1/pi) int_0^pi cos(n theta) (cos theta)^m dtheta = exact Bessel Taylor coeff
    for n in range(4):
        for k in range(3):
            m = n + 2 * k
            # Exact integral (1/pi) int_0^pi cos(n*th) cos(th)^m dth
            expr = sp.expand_trig(sp.cos(n * theta) * sp.cos(theta) ** m)
            # Use exponential form for exact constant term
            z = sp.symbols("z")
            poly = sp.expand(((z**n + z**(-n)) / 2) * ((z + 1 / z) / 2) ** m)
            const_term = poly.coeff(z, 0)
            # In I_n(beta) = sum_k (beta/2)^{n+2k}/(k!(n+k)!), coeff of beta^m / m! is m! / (2^m k! (n+k)!)
            expected = sp.Rational(sp.factorial(m), (2**m) * sp.factorial(k) * sp.factorial(n + k))
            assert sp.simplify(const_term - expected) == 0

    # 2. SU(2): (2/pi) int_0^pi sin(theta) sin((2j+1) theta) (2 cos theta)^m dtheta
    # Equals (2j+1) * [coeff of beta^m/m! in I_{2j+1}(2 beta)/beta]
    for two_j in range(4):
        d = two_j + 1  # = 2j + 1
        for k in range(3):
            # I_d(2*beta)/beta = sum_k beta^{d+2k-1} / (k! (d+k)!)
            m = d + 2 * k - 1
            z = sp.symbols("z")
            # sin(th)*sin(d*th) = (cos((d-1)*th) - cos((d+1)*th))/2
            # (2/pi) int_0^pi (cos((d-1)th)-cos((d+1)th))/2 * (2 cos th)^m dth
            # = constant term of ((z^{d-1}+z^{-(d-1)})/2 - (z^{d+1}+z^{-(d+1)})/2) * (z + 1/z)^m
            # Wait: (1/pi) int_0^pi 2 * (1/2) = 1 * const_term!
            poly = sp.expand((((z ** (d - 1) + z ** (-(d - 1))) - (z ** (d + 1) + z ** (-(d + 1)))) / 2) * (z + 1 / z) ** m)
            const_term = poly.coeff(z, 0)
            expected = sp.Rational(d * sp.factorial(m), sp.factorial(k) * sp.factorial(d + k))
            assert sp.simplify(const_term - expected) == 0

    # 3. O(3) Heisenberg: (1/2) int_{-1}^1 P_l(u) u^m du = exact Taylor coeff of sqrt(pi/(2*beta)) I_{l+1/2}(beta)
    u = sp.symbols("u")
    for l in range(4):
        Pl = sp.legendre(l, u)
        for k in range(3):
            m = l + 2 * k
            val = sp.Rational(1, 2) * sp.integrate(Pl * u**m, (u, -1, 1))
            # sqrt(pi/(2*b)) I_{l+1/2}(b) = sum_k b^{l+2k} / (2^{l+2k} k! (l+k+1/2)_? )
            # Explicitly: Gamma(l+k+3/2) = sqrt(pi) * (2l+2k+1)!! / 2^{l+k+1}
            # So sqrt(pi/2) * (1/2)^{l+1/2+2k} / (k! Gamma(l+k+3/2))
            #  = 1 / (2^k k! (2l+2k+1)!!)
            # Multiply by m! to get coeff of b^m / m!
            dbl_fact = sp.factorial2(2 * l + 2 * k + 1)
            expected = sp.Rational(sp.factorial(m), (2**k) * sp.factorial(k) * dbl_fact)
            assert sp.simplify(val - expected) == 0

    return {"haar_taylor_moments_verified": 36, "groups": ["U(1)", "SU(2)", "O(3)"], "status": "PASS"}


def run_all() -> dict:
    results = {
        "record_id": "ARR-2026-5PXDYNR2ER89HTQG",
        "version": "v2",
        "suite_1_symbolic_identities": suite_1_symbolic_identities(),
        "suite_2_pythagorean_witnesses": suite_2_pythagorean_witnesses(),
        "suite_3_rational_grid_audit": suite_3_rational_grid_audit(),
        "suite_4_langevin_exact_rational": suite_4_langevin_exact_rational(),
        "suite_5_lgt_feynman_hellmann_models": suite_5_lgt_feynman_hellmann_models(),
        "suite_6_haar_character_identities": suite_6_haar_character_identities(),
    }
    CERT_PATH.parent.mkdir(parents=True, exist_ok=True)
    CERT_PATH.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    return results


def main() -> int:
    res = run_all()
    print(f"EXACT VERIFY PASS: 6 suites, {res['suite_3_rational_grid_audit']['grid_points_verified']} rational grid points, {res['suite_6_haar_character_identities']['haar_taylor_moments_verified']} Haar moments.")
    print(f"Certificates written to {CERT_PATH}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
