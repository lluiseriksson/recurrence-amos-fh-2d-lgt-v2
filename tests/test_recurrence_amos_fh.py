"""Zero-float pytest suite verifying all quantitative claims, witnesses, and
symbolic identities of ARR-2026-5PXDYNR2ER89HTQG (v2).
"""
from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit  # noqa: E402
import exact_verify  # noqa: E402


def test_ast_zero_float_audit() -> None:
    assert ast_zero_float_audit.main() == 0


def test_symbolic_identities() -> None:
    out = exact_verify.suite_1_symbolic_identities()
    assert out["status"] == "PASS"
    assert out["identities_verified"] == 10


def test_pythagorean_witnesses() -> None:
    out = exact_verify.suite_2_pythagorean_witnesses()
    assert out["status"] == "PASS"
    assert out["nu0_x2"]["step_hi"] == "1/3"
    assert out["nu0_x2"]["turan_lo"] == "1/6"
    assert out["nu1_2_x3_2"]["step_hi"] == "4/7"
    assert out["nu1_2_x7_4"]["step_lo"] == "16/91"


def test_rational_grid_90_points() -> None:
    out = exact_verify.suite_3_rational_grid_audit()
    assert out["status"] == "PASS"
    assert out["grid_points_verified"] == 90


def test_langevin_half_integer_lock() -> None:
    out = exact_verify.suite_4_langevin_exact_rational()
    assert out["status"] == "PASS"
    assert len(out["langevin_points"]) == 6


def test_lgt_feynman_hellmann_models() -> None:
    out = exact_verify.suite_5_lgt_feynman_hellmann_models()
    assert out["status"] == "PASS"
    assert len(out["rows"]) == 5


def test_haar_character_moments() -> None:
    out = exact_verify.suite_6_haar_character_identities()
    assert out["status"] == "PASS"
    assert out["haar_taylor_moments_verified"] == 36


def test_riccati_intermediate_window_sign_change() -> None:
    """Explicit exact rational witness of sign change in a*(a+1) < beta^2 < (a+1)^2."""
    # Take a = 1 (nu = 1/2), so a*(a+1) = 2 and (a+1)^2 = 4.
    # Choose beta = 3/2 (beta^2 = 9/4 in (2, 4)), so beta^2 - a^2 - a = 1/4 > 0.
    # Threshold S_crit = beta^2 / (beta^2 - a^2 - a) = (9/4)/(1/4) = 9.
    # Small x1 = 2 -> S1 = sqrt(9/4 + 4) = 5/2 < 9 -> positive defect.
    # Large x2 = 12 -> S2 = sqrt(9/4 + 144) = sqrt(585)/2 > 9 -> negative defect.
    a = Fraction(1, 1)
    beta = Fraction(3, 2)
    x1 = Fraction(2, 1)
    S1 = Fraction(5, 2)
    assert S1 * S1 == beta * beta + x1 * x1
    num1 = beta * beta - S1 * (beta * beta - a * a - a)
    assert num1 == Fraction(13, 8) > 0

    x2 = Fraction(12, 1)
    S2_lo, _ = exact_verify.sqrt_interval(beta * beta + x2 * x2)
    num2_upper = beta * beta - S2_lo * (beta * beta - a * a - a)
    assert num2_upper < 0
