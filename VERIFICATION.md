# Verification Report — ARR-2026-5PXDYNR2ER89HTQG (Version 2)

- **Lean 4 Toolchain:** `leanprover/lean4:v4.36.0` (standalone zero-Mathlib, `Init.Grind.Ring` + `Init.Grind.Ordered` only)
- **Compiler Flags:** `lean -DwarningAsError=true`
- **Audited Theorems:** 33/33 in `lean/RecurrenceAmosFH.lean` verified via `lean/AuditAxioms.lean`
- **Axioms:** Strictly within `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`)
- **Zero-Float Python/SymPy Suite:** `src/ast_zero_float_audit.py` PASS (0 float/mpmath/numpy violations across `src/exact_verify.py` and `tests/test_recurrence_amos_fh.py`); 6 suites PASS (10 symbolic identities, 4 Pythagorean witnesses, 90 rational-interval grid points, 6 Langevin points, 5 couplings across 3 lattice models, 36 symbolic Haar moments); `pytest -W error` 8/8 PASS.
- **Presentation & Hygiene:** Bold vertical Page-1 `AIRR.SCIENCE` left-margin stamp verified by `check_pdf_presentation.py` (0 errors); 0 overfull hboxes; 0 undefined citations/references.
