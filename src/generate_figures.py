#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-5PXDYNR2ER89HTQG (v2)."""
from __future__ import annotations

import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy import special

ROOT = pathlib.Path(__file__).resolve().parents[1]
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.6,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))

    # Panel A: Complete 1-parameter Riccati defect trichotomy at nu = 1/2 (a = 1)
    a = 1.0
    x = np.geomspace(0.08, 40.0, 400)
    curves = [
        (np.sqrt(a * (a + 1)), r"$\beta = \sqrt{a(a+1)} = \sqrt{2}$ (sharp upper barrier $U^*_{1/2}$)", "#0b5394", "-"),
        (a, r"$\beta = a = 1$ (classical Amos $U_{1/2}$)", "#3d85c6", "--"),
        (1.5, r"$\beta = 3/2 \in (\sqrt{2}, 2)$ (sign change at $x_{\mathrm{crit}} \approx 8.87$)", "#e69138", "-."),
        (a + 1, r"$\beta = a+1 = 2$ (sharp lower barrier $L^*_{1/2}$)", "#990000", "-"),
    ]
    for beta, label, color, ls in curves:
        S = np.sqrt(beta**2 + x**2)
        D = (beta**2 - S * (beta**2 - a**2 - a)) / (S * (a + S)**2)
        ax1.plot(x, D, label=label, color=color, linestyle=ls)
    ax1.axhline(0.0, color="#444444", linewidth=0.9, linestyle=":")
    ax1.set_xscale("log")
    ax1.set_ylim(-0.06, 0.54)
    ax1.set_xlabel(r"Argument $x$")
    ax1.set_ylabel(r"Riccati defect $D_{a,\beta}(x)$")
    ax1.set_title(r"(a) Riccati Barrier Trichotomy ($a = \nu + \frac{1}{2} = 1$)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94)
    ax1.grid(True, which="major", alpha=0.25)

    # Panel B: Two-sided quantitative unit-step increment x * (L_{nu+1} - L_nu) at nu = 0
    nu = 0.0
    a0 = nu + 0.5
    x2 = np.geomspace(0.05, 50.0, 400)
    r0 = special.iv(1, x2) / special.iv(0, x2)
    r1 = special.iv(2, x2) / special.iv(1, x2)
    x_step = 1.0 - x2 * (r0 - r1)
    Sp = np.sqrt(a0 * (a0 + 1) + x2**2)
    Sm = np.sqrt((a0 + 1)**2 + x2**2)
    x_step_lo = a0 / (a0 + Sp)
    x_step_hi = 2.0 * (nu + 1) / (a0 + Sm)

    ax2.fill_between(x2, x_step_lo, x_step_hi, color="#cfe2f3", alpha=0.55, label=r"Theorem 4.1 envelope $[\underline{\Delta}_{\mathrm{step}}, \overline{\Delta}_{\mathrm{step}}]\cdot x$")
    ax2.plot(x2, x_step_hi, color="#990000", linestyle="--", label=r"Upper bound $2(\nu+1)/(a + S_-)$")
    ax2.plot(x2, x_step, color="#111111", linewidth=2.0, label=r"Exact $x\,[(\log I_1)'(x) - (\log I_0)'(x)]$")
    ax2.plot(x2, x_step_lo, color="#0b5394", linestyle="-.", label=r"Lower bound $a/(a + S_+)$ (exact as $x\to\infty$)")
    ax2.axhline(1.0, color="#666666", linewidth=0.9, linestyle=":")
    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_ylim(5e-3, 1.35)
    ax2.set_xlabel(r"Argument $x$")
    ax2.set_ylabel(r"Normalized increment $x\,\Delta_{\mathrm{step}}(0, x)$")
    ax2.set_title(r"(b) Quantitative Unit-Step Envelope ($\nu = 0$)")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.94)
    ax2.grid(True, which="major", alpha=0.25)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(FIG_DIR / "fig1_riccati_trichotomy_and_sandwich.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))
    beta = np.geomspace(0.25, 30.0, 400)

    # Exact -m'(beta) and two-sided envelopes for:
    # 1. 2D U(1) fundamental m_{0,1}: nu=0, x=beta, kappa=1, dC2/2 = 1/2
    r0_u1 = special.iv(1, beta) / special.iv(0, beta)
    r1_u1 = special.iv(2, beta) / special.iv(1, beta)
    dm_u1 = 1.0 / beta - (r0_u1 - r1_u1)
    u1_lo = 0.5 / (beta * (0.5 + np.sqrt(0.75 + beta**2)))
    u1_hi = 2.0 / (beta * (0.5 + np.sqrt(2.25 + beta**2)))

    # 2. 2D SU(2) fundamental m_{0,1/2}: nu=1, x=2*beta, kappa=2, dC2 = 3/4
    x2 = 2.0 * beta
    r0_su2 = special.iv(2, x2) / special.iv(1, x2)
    r1_su2 = special.iv(3, x2) / special.iv(2, x2)
    dm_su2 = 2.0 * (1.0 / x2 - (r0_su2 - r1_su2))
    su2_lo = 2.0 * 1.5 / (x2 * (1.5 + np.sqrt(1.5 * 2.5 + x2**2)))
    su2_hi = 2.0 * 4.0 / (x2 * (1.5 + np.sqrt(2.5**2 + x2**2)))

    # 3. 1D O(3) Heisenberg m_{0,1}: nu=1/2, x=beta, kappa=1, dC2/2 = 1
    r0_o3 = special.iv(1.5, beta) / special.iv(0.5, beta)
    r1_o3 = special.iv(2.5, beta) / special.iv(1.5, beta)
    dm_o3 = 1.0 / beta - (r0_o3 - r1_o3)
    o3_lo = 1.0 / (beta * (1.0 + np.sqrt(2.0 + beta**2)))
    o3_hi = 3.0 / (beta * (1.0 + np.sqrt(4.0 + beta**2)))

    # Panel A: Two-sided decay-rate envelopes
    ax1.fill_between(beta, u1_lo, u1_hi, color="#9fc5e8", alpha=0.35)
    ax1.plot(beta, dm_u1, color="#0b5394", label=r"2D $U(1)$ string tension $-m'_{0,1}(\beta)$")
    ax1.fill_between(beta, su2_lo, su2_hi, color="#ea9999", alpha=0.32)
    ax1.plot(beta, dm_su2, color="#990000", linestyle="--", label=r"2D $SU(2)$ fundamental $-m'_{0,1/2}(\beta)$")
    ax1.fill_between(beta, o3_lo, o3_hi, color="#b6d7a8", alpha=0.38)
    ax1.plot(beta, dm_o3, color="#274e13", linestyle="-.", label=r"1D $O(3)$ Heisenberg $-m'_{0,1}(\beta)$ ($\nu=\frac{1}{2}$)")
    ax1.plot(beta, 1.0 / beta, color="#555555", linestyle=":", linewidth=1.1, label=r"Universal ceiling $1/\beta$")
    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_xlabel(r"Bare coupling $\beta$")
    ax1.set_ylabel(r"Gap decay rate $-m'_{r,r'}(\beta)$")
    ax1.set_title(r"(a) Feynman--Hellmann Coupling-Decay Envelopes")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.94)
    ax1.grid(True, which="major", alpha=0.25)

    # Panel B: Universal Casimir scaling convergence -> 1
    ax2.plot(beta, beta**2 * dm_u1 / 0.5, color="#0b5394", label=r"2D $U(1)$ ($n=0\to 1$, $\Delta C_2 = 1$)")
    ax2.plot(beta, beta**2 * dm_su2 / 0.75, color="#990000", linestyle="--", label=r"2D $SU(2)$ ($j=0\to \frac{1}{2}$, $\Delta C_2 = \frac{3}{4}$)")
    ax2.plot(beta, beta**2 * dm_o3 / 1.0, color="#274e13", linestyle="-.", label=r"1D $O(3)$ ($\ell=0\to 1$, $\Delta C_2 = 2$)")
    ax2.plot(beta, beta**2 * u1_lo / 0.5, color="#0b5394", linestyle=":", linewidth=1.1, alpha=0.85, label=r"Theorem 5.2 lower bound ($U(1)$)")
    ax2.axhline(1.0, color="#333333", linewidth=1.0, linestyle="-")
    ax2.set_xscale("log")
    ax2.set_ylim(0.15, 2.35)
    ax2.set_xlabel(r"Bare coupling $\beta$")
    ax2.set_ylabel(r"Normalized Casimir rate $\beta^2(-m'_{r,r'}) / c_{\mathrm{Cas}}$")
    ax2.set_title(r"(b) Weak-Coupling Universal Casimir Scaling")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94)
    ax2.grid(True, which="major", alpha=0.25)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(FIG_DIR / "fig2_lgt_feynman_hellmann_casimir.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("FIGURES GENERATED:", sorted(p.name for p in FIG_DIR.glob("*.pdf")))
