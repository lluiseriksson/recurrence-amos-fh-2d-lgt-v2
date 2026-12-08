# Exact Recurrence-Amos Calibration, Quantitative Unit-Step Order-Monotonicity of $(\log I_\nu)'$, and Two-Sided Feynman-Hellmann Coupling Bounds for Two-Dimensional Lattice Gauge Theories

**AIRR.SCIENCE Record:** [`ARR-2026-5PXDYNR2ER89HTQG`](https://airr.science/papers/ARR-2026-5PXDYNR2ER89HTQG/) (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden · `editor@airr.science`)  
**Companion Records:** [`ARR-2026-17K7KRR6NH9ZVAEJ`](https://airr.science/papers/ARR-2026-17K7KRR6NH9ZVAEJ/), [`ARR-2026-3AJ7W5BS3N9VR8KM`](https://airr.science/papers/ARR-2026-3AJ7W5BS3N9VR8KM/)

## Overview

This repository accompanies Version 2 of `ARR-2026-5PXDYNR2ER89HTQG` and provides:

1. **Standalone Zero-Mathlib Lean 4.36.0 Formalization** (`lean/RecurrenceAmosFH.lean`, `lean/AuditAxioms.lean`): 33 audited theorems covering exact calibration, generalized two-parameter calibration, the complete *iff* Riccati barrier trichotomy, zero-tail-estimate finite-partial-sum real-order initialization, the strict five-term chain $V_\nu < L_\nu^* < \rho_\nu < U_\nu^* < U_\nu$, quantitative two-sided unit-step and Turán envelopes, exact antiderivative identity, grid telescoping, universal $O(N)$ Casimir scaling, 2D $U(1)$/2D $SU(2)$/1D $O(N)$ Feynman-Hellmann coupling-decay bounds, the half-integer $\nu = 1/2$ Langevin lock, and exact rational Pythagorean witnesses. Compiled with `-DwarningAsError=true` (0 `sorry`, 0 warnings, 0 `native_decide`, axioms strictly `[propext, Classical.choice, Quot.sound]`).
2. **AST-Audited Zero-Float Exact Rational Python/SymPy Suite** (`src/ast_zero_float_audit.py`, `src/exact_verify.py`, `tests/test_recurrence_amos_fh.py`): 6 exact suites verifying 10 symbolic identities, 4 Pythagorean witnesses, 90 rational-interval $(\nu, x)$ grid points, 6 Langevin points, 5 couplings across 2D $U(1)$, 2D $SU(2)$, and 1D $O(3)$ Heisenberg, and 36 exact symbolic Haar/Gegenbauer Taylor moments (8/8 `pytest -W error`).
3. **Publication-Grade Manuscript & Vector Figures** (`paper.tex`, `references.bib`, `figures/`, stamped `paper.pdf`).

## Reproducing All Checks

```bash
# 1. Standalone Lean 4.36.0 build and axiom audit
cd lean
lean -DwarningAsError=true -o RecurrenceAmosFH.olean RecurrenceAmosFH.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. AST zero-float audit, exact verification, and pytest
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
