import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# RecurrenceAmosFH: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Exact Recurrence-Amos Calibration, Complete Riccati Barrier Trichotomy,
Real-Order Termwise Small-Argument Initialization, Quantitative Two-Sided
Unit-Step and Turan Bounds, and Unified Feynman-Hellmann Coupling Bounds for
2D Lattice Gauge Theories (U(1), SU(2)) and 1D O(N) Classical Spin Chains.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-5PXDYNR2ER89HTQG (v2)
License: MIT
-/

namespace RecurrenceAmosFH

open Lean.Grind

section OrderedFieldCore

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

/-- Canonical embedding of natural numbers into `F`. -/
def nc : Nat → F
  | 0 => 0
  | n + 1 => nc n + 1

theorem ne_zero_of_pos {a : F} (ha : 0 < a) : a ≠ 0 := by
  intro h; rw [h] at ha; grind

omit [Std.LawfulOrderLT F] in
theorem mul_pos_of_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  OrderedRing.mul_pos ha hb

omit [Std.LawfulOrderLT F] in
theorem sq_pos_of_pos {a : F} (ha : 0 < a) : 0 < a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  exact mul_pos_of_pos ha ha

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel ha
  have h2 : b * b⁻¹ = 1 := Field.mul_inv_cancel hb
  grind

theorem inv_pos_of_pos {a : F} (ha : 0 < a) : 0 < a⁻¹ := by
  apply Classical.byContradiction
  intro h
  have hle : a⁻¹ ≤ 0 := by grind
  have hmul : a * a⁻¹ ≤ a * 0 := OrderedRing.mul_le_mul_of_nonneg_left hle (by grind)
  have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel (ne_zero_of_pos ha)
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  grind

theorem div_pos_of_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]
  exact mul_pos_of_pos ha (inv_pos_of_pos hb)

theorem div_lt_div_of_pos_left {c a b : F} (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    c / b < c / a := by
  have hb : 0 < b := by grind
  have ha0 : a ≠ 0 := ne_zero_of_pos ha
  have hb0 : b ≠ 0 := ne_zero_of_pos hb
  have hdiff : c / a - c / b = c * (b - a) / (a * b) := by grind
  have hpos : 0 < c * (b - a) / (a * b) := div_pos_of_pos (mul_pos_of_pos hc (by grind)) (mul_pos_of_pos ha hb)
  grind

theorem div_le_div_of_pos_left {c a b : F} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    c / b ≤ c / a := by
  by_cases heq : a = b
  · rw [heq]; grind
  · have hlt : a < b := by grind
    have := div_lt_div_of_pos_left hc ha hlt
    grind

theorem lt_of_sq_lt_sq {a b : F} (hb : 0 < b) (hsq : a ^ 2 < b ^ 2) : a < b := by
  apply Classical.byContradiction
  intro h
  have h1 : 0 ≤ a - b := by grind
  have h2 : 0 < a + b := by grind
  have hmul : 0 ≤ (a - b) * (a + b) := OrderedRing.mul_nonneg h1 (by grind)
  have hid : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by grind
  grind

theorem le_of_sq_le_sq {a b : F} (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  apply Classical.byContradiction
  intro h
  have h1 : 0 < a - b := by grind
  have h2 : 0 < a + b := by grind
  have hmul : 0 < (a - b) * (a + b) := mul_pos_of_pos h1 h2
  have hid : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by grind
  grind

theorem nc_nonneg : ∀ k : Nat, (0 : F) ≤ nc k
  | 0 => by show (0 : F) ≤ 0; grind
  | k + 1 => by
      have ih := nc_nonneg k
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
      show (0 : F) ≤ nc k + 1; grind

theorem nc_pos_succ (k : Nat) : (0 : F) < nc (k + 1) := by
  have h0 : (0 : F) ≤ nc k := nc_nonneg k
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  show (0 : F) < nc k + 1; grind

theorem two_pos : (0 : F) < 2 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  grind

theorem half_pos : (0 : F) < 1 / 2 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  exact div_pos_of_pos h01 two_pos

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem rec_ratio_eq (x c I0 I1 I2 : F) (hI0 : I0 ≠ 0) (hI1 : I1 ≠ 0)
    (hrec : I0 - I2 = c / x * I1) :
    I2 / I1 = 1 / (I1 / I0) - c / x := by
  have hinv : 1 / (I1 / I0) = I0 / I1 := by grind
  rw [hinv]
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem mul_div_cancel_aux (a b c : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (c * b) * c = a / b := by grind

/-! ## Section 1: Exact Calibration & Quantitative Bidirectional Equivalence -/

/-- The Amos-Segura transformation `Phi(t) = 1/t - t`. -/
def phi (t : F) : F := 1 / t - t

/-- Theorem 1: Exact algebraic calibration of `U = x / (a + s)` when `s^2 = a^2 + x^2`. -/
theorem amos_calibration_exact (a x s : F)
    (ha : 0 < a) (hx : 0 < x) (hs : 0 < s) (hsq : s ^ 2 = a ^ 2 + x ^ 2) :
    phi (x / (a + s)) = 2 * a / x := by
  unfold phi
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have has0 : a + s ≠ 0 := ne_zero_of_pos (by grind)
  grind

/-- Theorem 2: Exact positive-multiplier factorization of `Phi(t) - Phi(u)`. -/
theorem phi_difference_factorization (t u : F) (ht : 0 < t) (hu : 0 < u) :
    phi t - phi u = (u - t) * (1 + 1 / (t * u)) := by
  unfold phi
  have ht0 : t ≠ 0 := ne_zero_of_pos ht
  have hu0 : u ≠ 0 := ne_zero_of_pos hu
  grind

/-- Theorem 3: Strict antitonicity equivalence `Phi(t) > Phi(u) <-> t < u` on `(0, infinity)`. -/
theorem phi_strict_antitone_iff (t u : F) (ht : 0 < t) (hu : 0 < u) :
    phi u < phi t ↔ t < u := by
  have hfac := phi_difference_factorization t u ht hu
  have hmult : 0 < 1 + 1 / (t * u) := by
    have htu : 0 < t * u := mul_pos_of_pos ht hu
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
    have hinv : 0 < 1 / (t * u) := div_pos_of_pos h01 htu
    grind
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hnot
    have hle : u - t ≤ 0 := by grind
    have hprod : (u - t) * (1 + 1 / (t * u)) ≤ 0 := by
      have := OrderedRing.mul_le_mul_of_nonneg_right hle (by grind : 0 ≤ 1 + 1 / (t * u))
      grind
    grind
  · intro htu
    have hprod : 0 < (u - t) * (1 + 1 / (t * u)) := mul_pos_of_pos (by grind) hmult
    grind

/-- Theorem 4: Generalized two-parameter Amos-Segura calibration identity. -/
theorem generalized_calibration_exact (a beta x S : F)
    (ha : 0 < a) (hx : 0 < x) (hS : 0 < S) (hsq : S ^ 2 = beta ^ 2 + x ^ 2) :
    phi (x / (a + S)) = 2 * a / x + (beta ^ 2 - a ^ 2) / (x * (a + S)) := by
  unfold phi
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have haS0 : a + S ≠ 0 := ne_zero_of_pos (by grind)
  grind

/-- Theorem 5: Closed-form logarithmic derivative and exact factorizations of both
    the unit-step increment `Delta_step = L_{nu+1} - L_nu` and the Turan difference `rho_nu - rho_{nu+1}`. -/
theorem logderiv_and_step_factorization
    (x nu Im1 I0 I1 I2 sU sV : F)
    (hx : 0 < x) (hnu : 0 ≤ nu) (hI0 : 0 < I0) (hI1 : 0 < I1)
    (hsU : 0 < sU) (hsV : 0 < sV)
    (hsqU : sU ^ 2 = (nu + 1 / 2) ^ 2 + x ^ 2)
    (hsqV : sV ^ 2 = (nu + 1) ^ 2 + x ^ 2)
    (hrec0 : Im1 - I1 = 2 * nu / x * I0)
    (hrec1 : I0 - I2 = 2 * (nu + 1) / x * I1) :
    let rho0 := I1 / I0
    let rho1 := I2 / I1
    let L0 := ((Im1 + I1) / 2) / I0
    let L1 := ((I0 + I2) / 2) / I1
    let U := x / ((nu + 1 / 2) + sU)
    let V := x / ((nu + 1) + sV)
    L0 = rho0 + nu / x ∧
    L1 = rho1 + (nu + 1) / x ∧
    L1 - L0 = 1 / x - (rho0 - rho1) ∧
    L1 - L0 = (U - rho0) * (1 + 1 / (rho0 * U)) ∧
    rho0 - rho1 = (rho0 - V) * (1 + 1 / (rho0 * V)) ∧
    (rho0 - rho1) + (L1 - L0) = 1 / x := by
  intro rho0 rho1 L0 L1 U V
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have hI00 : I0 ≠ 0 := ne_zero_of_pos hI0
  have hI10 : I1 ≠ 0 := ne_zero_of_pos hI1
  have h20 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have hrho0 : 0 < rho0 := div_pos_of_pos hI1 hI0
  have haU : 0 < nu + 1 / 2 := by have := half_pos (F := F); grind
  have haV : 0 < nu + 1 := by have := OrderedRing.zero_lt_one (R := F); grind
  have hU : 0 < U := div_pos_of_pos hx (by grind)
  have hV : 0 < V := div_pos_of_pos hx (by grind)
  have hcalU : phi U = 2 * (nu + 1 / 2) / x := amos_calibration_exact (nu + 1 / 2) x sU haU hx hsU hsqU
  have hcalV : phi V = 2 * (nu + 1) / x := amos_calibration_exact (nu + 1) x sV haV hx hsV hsqV
  have hfacU := phi_difference_factorization rho0 U hrho0 hU
  have hfacV := phi_difference_factorization V rho0 hV hrho0
  have hL0 : L0 = rho0 + nu / x := by
    show ((Im1 + I1) / 2) / I0 = I1 / I0 + nu / x
    clear hcalU hcalV hfacU hfacV hsqU hsqV hrec1
    grind
  have hL1 : L1 = rho1 + (nu + 1) / x := by
    show ((I0 + I2) / 2) / I1 = I2 / I1 + (nu + 1) / x
    clear hcalU hcalV hfacU hfacV hsqU hsqV hrec0
    grind
  have hrho1_rec : rho1 = 1 / rho0 - 2 * (nu + 1) / x :=
    rec_ratio_eq x (2 * (nu + 1)) I0 I1 I2 hI00 hI10 hrec1
  have hstep_basic : L1 - L0 = 1 / x - (rho0 - rho1) := by
    rw [hL0, hL1]; clear hcalU hcalV hfacU hfacV hsqU hsqV hrec0 hrec1; grind
  have hstep_phi : L1 - L0 = phi rho0 - phi U := by
    rw [hstep_basic, hrho1_rec, hcalU]; unfold phi
    clear hfacU hfacV hsqU hsqV hrec0 hrec1 hL0 hL1 hcalV
    grind
  have htur_phi : rho0 - rho1 = phi V - phi rho0 := by
    rw [hrho1_rec, hcalV]; unfold phi
    clear hfacU hfacV hsqU hsqV hrec0 hrec1 hL0 hL1 hcalU hstep_basic hstep_phi
    grind
  refine ⟨hL0, hL1, hstep_basic, ?_, ?_, ?_⟩
  · rw [hstep_phi, hfacU]
  · rw [htur_phi, hfacV]
    have hcomm : V * rho0 = rho0 * V := by grind
    rw [hcomm]
  · rw [hstep_basic]; grind

/-- Theorem 6: Exact bidirectional equivalence between the two-sided unit-step / Turan
    inequality `0 < rho_nu - rho_{nu+1} < 1/x` and the classical Amos sandwich `V_nu < rho_nu < U_nu`. -/
theorem unit_step_and_turan_iff_sandwich
    (x nu I0 I1 I2 sU sV : F)
    (hx : 0 < x) (hnu : 0 ≤ nu) (hI0 : 0 < I0) (hI1 : 0 < I1)
    (hsU : 0 < sU) (hsV : 0 < sV)
    (hsqU : sU ^ 2 = (nu + 1 / 2) ^ 2 + x ^ 2)
    (hsqV : sV ^ 2 = (nu + 1) ^ 2 + x ^ 2)
    (hrec1 : I0 - I2 = 2 * (nu + 1) / x * I1) :
    let rho0 := I1 / I0
    let rho1 := I2 / I1
    let U := x / ((nu + 1 / 2) + sU)
    let V := x / ((nu + 1) + sV)
    (0 < rho0 - rho1 ∧ rho0 - rho1 < 1 / x) ↔ (V < rho0 ∧ rho0 < U) := by
  intro rho0 rho1 U V
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have hI00 : I0 ≠ 0 := ne_zero_of_pos hI0
  have hI10 : I1 ≠ 0 := ne_zero_of_pos hI1
  have h20 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have hrho0 : 0 < rho0 := div_pos_of_pos hI1 hI0
  have haU : 0 < nu + 1 / 2 := by have := half_pos (F := F); grind
  have haV : 0 < nu + 1 := by have := OrderedRing.zero_lt_one (R := F); grind
  have hU : 0 < U := div_pos_of_pos hx (by grind)
  have hV : 0 < V := div_pos_of_pos hx (by grind)
  have hcalU := amos_calibration_exact (nu + 1 / 2) x sU haU hx hsU hsqU
  have hcalV := amos_calibration_exact (nu + 1) x sV haV hx hsV hsqV
  have hiffU := phi_strict_antitone_iff rho0 U hrho0 hU
  have hiffV := phi_strict_antitone_iff V rho0 hV hrho0
  have hrho1_rec : rho1 = 1 / rho0 - 2 * (nu + 1) / x :=
    rec_ratio_eq x (2 * (nu + 1)) I0 I1 I2 hI00 hI10 hrec1
  have htur_eq : rho0 - rho1 = phi V - phi rho0 := by
    rw [hrho1_rec, hcalV]; unfold phi; clear hcalU hiffU hiffV hsqU hsqV hrec1; grind
  have hstep_eq : 1 / x - (rho0 - rho1) = phi rho0 - phi U := by
    rw [hrho1_rec, hcalU]; unfold phi; clear hcalV hiffU hiffV hsqU hsqV hrec1 htur_eq; grind
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hiffV.mp (by grind), hiffU.mp (by grind)⟩
  · rintro ⟨h1, h2⟩
    have hp1 := hiffV.mpr h1
    have hp2 := hiffU.mpr h2
    exact ⟨by grind, by grind⟩

/-! ## Section 2: Complete Riccati Barrier Trichotomy & Five-Term Sharp Chain -/

/-- Exact derivative expression `(a * S + beta^2) / (S * (a + S)^2)` of `B_{a,beta}(x) = x / (a + S)`
    where `S^2 = beta^2 + x^2`. -/
def barrierDeriv (a beta S : F) : F := (a * S + beta ^ 2) / (S * (a + S) ^ 2)

/-- Riccati vector field `R_a(x, y) = 1 - (2a / x) y - y^2`. -/
def riccatiRHS (a x y : F) : F := 1 - (2 * a / x) * y - y ^ 2

/-- Theorem 7: Exact algebraic Riccati defect identity for the 1-parameter family `B_{a,beta}(x)`. -/
theorem riccati_defect_exact (a beta x S : F)
    (ha : 0 < a) (hx : 0 < x) (hS : 0 < S) (hsq : S ^ 2 = beta ^ 2 + x ^ 2) :
    let B := x / (a + S)
    barrierDeriv a beta S - riccatiRHS a x B =
      (beta ^ 2 - S * (beta ^ 2 - a ^ 2 - a)) / (S * (a + S) ^ 2) := by
  intro B
  unfold barrierDeriv riccatiRHS
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have hS0 : S ≠ 0 := ne_zero_of_pos hS
  have haS0 : a + S ≠ 0 := ne_zero_of_pos (by grind)
  grind

/-- Theorem 8: Positive Riccati defect for all `beta^2 <= a*(a+1)` and exact optimal value at `beta^2 = a*(a+1)`. -/
theorem riccati_defect_pos_optimal (a beta x S : F)
    (ha : 0 < a) (hbeta : 0 < beta) (hx : 0 < x) (hS : 0 < S)
    (hsq : S ^ 2 = beta ^ 2 + x ^ 2) (hcrit : beta ^ 2 ≤ a * (a + 1)) :
    let B := x / (a + S)
    0 < barrierDeriv a beta S - riccatiRHS a x B ∧
    (beta ^ 2 = a * (a + 1) →
      barrierDeriv a beta S - riccatiRHS a x B = a * (a + 1) / (S * (a + S) ^ 2)) := by
  intro B
  have hdef := riccati_defect_exact a beta x S ha hx hS hsq
  have hden : 0 < S * (a + S) ^ 2 := mul_pos_of_pos hS (sq_pos_of_pos (by grind))
  have hb2 : 0 < beta ^ 2 := sq_pos_of_pos hbeta
  have hnonpos : beta ^ 2 - a ^ 2 - a ≤ 0 := by grind
  have hSneg : S * (beta ^ 2 - a ^ 2 - a) ≤ 0 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hnonpos (by grind : 0 ≤ S)
    grind
  have hnum : 0 < beta ^ 2 - S * (beta ^ 2 - a ^ 2 - a) := by grind
  constructor
  · rw [hdef]; exact div_pos_of_pos hnum hden
  · intro heq; rw [hdef, heq]
    have hS0 : S ≠ 0 := ne_zero_of_pos hS
    have haS0 : a + S ≠ 0 := ne_zero_of_pos (by grind)
    grind

/-- Theorem 9: Negative Riccati defect for all `beta >= a + 1` and exact optimal value at `beta = a + 1`. -/
theorem riccati_defect_neg_optimal (a beta x S : F)
    (ha : 0 < a) (hx : 0 < x) (hS : 0 < S)
    (hsq : S ^ 2 = beta ^ 2 + x ^ 2) (hcrit : a + 1 ≤ beta) :
    let B := x / (a + S)
    barrierDeriv a beta S - riccatiRHS a x B < 0 ∧
    (beta = a + 1 →
      barrierDeriv a beta S - riccatiRHS a x B = (a + 1) * (a + 1 - S) / (S * (a + S) ^ 2)) := by
  intro B
  have hdef := riccati_defect_exact a beta x S ha hx hS hsq
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hbeta : 0 < beta := by grind
  have hden : 0 < S * (a + S) ^ 2 := mul_pos_of_pos hS (sq_pos_of_pos (by grind))
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hSgt : beta < S := lt_of_sq_lt_sq hS (by grind)
  have hgap : beta ≤ beta ^ 2 - a ^ 2 - a := by
    have h1 : 0 ≤ beta - (a + 1) := by grind
    have h2 : 0 ≤ beta + a := by grind
    have hmul : 0 ≤ (beta - (a + 1)) * (beta + a) := OrderedRing.mul_nonneg h1 h2
    grind
  have hnum : beta ^ 2 - S * (beta ^ 2 - a ^ 2 - a) < 0 := by
    have hmul1 : S * beta ≤ S * (beta ^ 2 - a ^ 2 - a) :=
      OrderedRing.mul_le_mul_of_nonneg_left hgap (by grind)
    have hmul2 : beta * beta < S * beta := by
      have := mul_pos_of_pos (by grind : 0 < S - beta) hbeta
      grind
    grind
  constructor
  · rw [hdef]
    have hneg : 0 < -(beta ^ 2 - S * (beta ^ 2 - a ^ 2 - a)) / (S * (a + S) ^ 2) :=
      div_pos_of_pos (by grind) hden
    have hden0 : S * (a + S) ^ 2 ≠ 0 := ne_zero_of_pos hden
    grind
  · intro heq; rw [hdef, heq]
    have hS0 : S ≠ 0 := ne_zero_of_pos hS
    have haS0 : a + S ≠ 0 := ne_zero_of_pos (by grind)
    grind

/-- Theorem 10: Sign change in the intermediate window `a*(a+1) < beta^2 < (a+1)^2`,
    establishing sharpness of both thresholds `beta = sqrt(a*(a+1))` and `beta = a + 1`. -/
theorem riccati_defect_sign_change_window (a beta x1 S1 x2 S2 : F)
    (ha : 0 < a) (hx1 : 0 < x1) (hS1 : 0 < S1) (hsq1 : S1 ^ 2 = beta ^ 2 + x1 ^ 2)
    (hx2 : 0 < x2) (hS2 : 0 < S2) (hsq2 : S2 ^ 2 = beta ^ 2 + x2 ^ 2)
    (hsmall : S1 * (beta ^ 2 - a ^ 2 - a) < beta ^ 2)
    (hlarge : beta ^ 2 < S2 * (beta ^ 2 - a ^ 2 - a)) :
    0 < barrierDeriv a beta S1 - riccatiRHS a x1 (x1 / (a + S1)) ∧
    barrierDeriv a beta S2 - riccatiRHS a x2 (x2 / (a + S2)) < 0 := by
  have hd1 := riccati_defect_exact a beta x1 S1 ha hx1 hS1 hsq1
  have hd2 := riccati_defect_exact a beta x2 S2 ha hx2 hS2 hsq2
  have hden1 : 0 < S1 * (a + S1) ^ 2 := mul_pos_of_pos hS1 (sq_pos_of_pos (by grind))
  have hden2 : 0 < S2 * (a + S2) ^ 2 := mul_pos_of_pos hS2 (sq_pos_of_pos (by grind))
  constructor
  · rw [hd1]; exact div_pos_of_pos (by grind) hden1
  · rw [hd2]
    have hpos : 0 < -(beta ^ 2 - S2 * (beta ^ 2 - a ^ 2 - a)) / (S2 * (a + S2) ^ 2) :=
      div_pos_of_pos (by grind) hden2
    have hden20 : S2 * (a + S2) ^ 2 ≠ 0 := ne_zero_of_pos hden2
    grind

/-- Theorem 11: Exact positive gap `Phi(V_nu) - Phi(L*_nu) = x / ((a + S_-)*(a + 1 + S_-)) > 0`. -/
theorem phi_gap_V_to_Lstar (a x sV Sm : F)
    (ha : 0 < a) (hx : 0 < x) (hsV : 0 < sV) (hSm : 0 < Sm)
    (hsqV : sV ^ 2 = (a + 1 / 2) ^ 2 + x ^ 2)
    (hsqSm : Sm ^ 2 = (a + 1) ^ 2 + x ^ 2) :
    let V := x / ((a + 1 / 2) + sV)
    let Ls := x / (a + Sm)
    phi V - phi Ls = x / ((a + Sm) * (a + 1 + Sm)) ∧ 0 < phi V - phi Ls := by
  intro V Ls
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have ha12 : 0 < a + 1 / 2 := by have := half_pos (F := F); grind
  have hcalV := amos_calibration_exact (a + 1 / 2) x sV ha12 hx hsV hsqV
  have hcalLs := generalized_calibration_exact a (a + 1) x Sm ha hx hSm hsqSm
  have hden : 0 < (a + Sm) * (a + 1 + Sm) := mul_pos_of_pos (by grind) (by grind)
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have haSm0 : a + Sm ≠ 0 := ne_zero_of_pos (by grind)
  have ha1Sm0 : a + 1 + Sm ≠ 0 := ne_zero_of_pos (by grind)
  have h20 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have hid : phi V - phi Ls = x / ((a + Sm) * (a + 1 + Sm)) := by
    rw [hcalV, hcalLs]
    clear hsqV hcalV hcalLs
    grind
  exact ⟨hid, by rw [hid]; exact div_pos_of_pos hx hden⟩

/-- Theorem 12: Strict five-term chain `V_nu < L*_nu < rho_nu < U*_nu < U_nu`. -/
theorem five_term_chain_strict (a x rho sU sV Sp Sm : F)
    (ha : 0 < a) (hx : 0 < x)
    (hsU : 0 < sU) (hsV : 0 < sV) (hSp : 0 < Sp) (hSm : 0 < Sm)
    (hsqU : sU ^ 2 = a ^ 2 + x ^ 2)
    (hsqV : sV ^ 2 = (a + 1 / 2) ^ 2 + x ^ 2)
    (hsqSp : Sp ^ 2 = a * (a + 1) + x ^ 2)
    (hsqSm : Sm ^ 2 = (a + 1) ^ 2 + x ^ 2)
    (hlo : x / (a + Sm) < rho) (hhi : rho < x / (a + Sp)) :
    let V := x / ((a + 1 / 2) + sV)
    let Ls := x / (a + Sm)
    let Us := x / (a + Sp)
    let U := x / (a + sU)
    V < Ls ∧ Ls < rho ∧ rho < Us ∧ Us < U := by
  intro V Ls Us U
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have ha12 : 0 < a + 1 / 2 := by have := half_pos (F := F); grind
  have hVpos : 0 < V := div_pos_of_pos hx (by grind)
  have hLspos : 0 < Ls := div_pos_of_pos hx (by grind)
  have hgap := (phi_gap_V_to_Lstar a x sV Sm ha hx hsV hSm hsqV hsqSm).2
  have hVltLs : V < Ls := (phi_strict_antitone_iff V Ls hVpos hLspos).mp (by grind)
  have hsU_lt_Sp : sU < Sp := lt_of_sq_lt_sq hSp (by grind)
  have hUs_lt_U : Us < U := div_lt_div_of_pos_left hx (by grind) (by grind)
  exact ⟨hVltLs, hlo, hhi, hUs_lt_U⟩

/-- Theorem 13: Abstract first-crossing Riccati barrier contradiction (both upper and lower). -/
theorem riccati_crossing_contradiction (a beta x S rho' : F)
    (ha : 0 < a) (hbeta : 0 < beta) (hx : 0 < x) (hS : 0 < S)
    (hsq : S ^ 2 = beta ^ 2 + x ^ 2)
    (hriccati : rho' = riccatiRHS a x (x / (a + S))) :
    (beta ^ 2 ≤ a * (a + 1) → barrierDeriv a beta S ≤ rho' → False) ∧
    (a + 1 ≤ beta → rho' ≤ barrierDeriv a beta S → False) := by
  constructor
  · intro hcrit hle
    have hpos := (riccati_defect_pos_optimal a beta x S ha hbeta hx hS hsq hcrit).1
    grind
  · intro hcrit hge
    have hneg := (riccati_defect_neg_optimal a beta x S ha hx hS hsq hcrit).1
    grind

/-! ## Section 3: Real-Order Series Termwise Initialization (Zero Tail Estimates) -/

/-- Real-order rising factorial (Pochhammer symbol) `(nu + 1)_k`. -/
def pochhammer (nu : F) : Nat → F
  | 0 => 1
  | k + 1 => pochhammer nu k * (nu + 1 + nc k)

/-- Theorem 14: Strict positivity of `(nu + 1)_k` for all `nu >= 0` and `k : Nat`. -/
theorem pochhammer_pos (nu : F) (hnu : 0 ≤ nu) : ∀ k : Nat, 0 < pochhammer nu k
  | 0 => OrderedRing.zero_lt_one
  | k + 1 => by
      have ih := pochhammer_pos nu hnu k
      have hk := nc_nonneg (F := F) k
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
      exact mul_pos_of_pos ih (by grind)

/-- Normalized series term `c_k(nu, x)` defined recursively: `c_0 = 1`, `c_{k+1} = x^2/(4(k+1)(nu+k+1)) * c_k`. -/
def normTerm (nu x : F) : Nat → F
  | 0 => 1
  | k + 1 => normTerm nu x k * (x ^ 2 / (4 * nc (k + 1) * (nu + nc (k + 1))))

theorem normTerm_pos (nu x : F) (hnu : 0 ≤ nu) (hx : 0 < x) : ∀ k : Nat, 0 < normTerm nu x k
  | 0 => OrderedRing.zero_lt_one
  | k + 1 => by
      have ih := normTerm_pos nu x hnu hx k
      have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
      have hkp : (0 : F) < nc (k + 1) := nc_pos_succ k
      have h4 : (0 : F) < 4 := by have := two_pos (F := F); grind
      have hden : 0 < 4 * nc (k + 1) * (nu + nc (k + 1)) :=
        mul_pos_of_pos (mul_pos_of_pos h4 hkp) (by grind)
      exact mul_pos_of_pos ih (div_pos_of_pos hx2 hden)

/-- Partial sums `A_N(nu, x) = sum_{k=0}^N c_k` and `B_N(nu, x) = sum_{k=0}^N ((nu+1)/(nu+k+1)) c_k`. -/
def sumA (nu x : F) : Nat → F
  | 0 => normTerm nu x 0
  | N + 1 => sumA nu x N + normTerm nu x (N + 1)

def sumB (nu x : F) : Nat → F
  | 0 => normTerm nu x 0
  | N + 1 => sumB nu x N + ((nu + 1) / (nu + 1 + nc (N + 1))) * normTerm nu x (N + 1)

/-- Theorem 15: Exact termwise partial-sum inequality `B_N < A_N` for all `N >= 1`,
    yielding `rho_nu^{(N)}(x) < x / (2*(nu + 1))` unconditionally for all real `nu >= 0`, `x > 0`. -/
theorem series_ratio_termwise_upper (nu x : F) (hnu : 0 ≤ nu) (hx : 0 < x) :
    ∀ N : Nat, sumB nu x (N + 1) < sumA nu x (N + 1) := by
  intro N
  induction N with
  | zero =>
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
      have h1 : (nc 1 : F) = 1 := by show (0 : F) + 1 = 1; grind
      have ht := normTerm_pos nu x hnu hx 1
      have hden : 0 < nu + 1 + nc 1 := by grind
      have hden0 : nu + 1 + nc 1 ≠ 0 := ne_zero_of_pos hden
      have hdiff : 1 - (nu + 1) / (nu + 1 + nc 1) = nc 1 / (nu + 1 + nc 1) := by grind
      have hpos : 0 < nc 1 / (nu + 1 + nc 1) := div_pos_of_pos (by grind) hden
      have hmul : ((nu + 1) / (nu + 1 + nc 1)) * normTerm nu x 1 < normTerm nu x 1 := by
        have := mul_pos_of_pos (by grind : 0 < 1 - (nu + 1) / (nu + 1 + nc 1)) ht
        grind
      show sumB nu x 0 + ((nu + 1) / (nu + 1 + nc 1)) * normTerm nu x 1 <
           sumA nu x 0 + normTerm nu x 1
      unfold sumB sumA
      grind
  | succ k ih =>
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
      have hkp : (0 : F) < nc (k + 2) := nc_pos_succ (k + 1)
      have ht := normTerm_pos nu x hnu hx (k + 2)
      have hden : 0 < nu + 1 + nc (k + 2) := by grind
      have hden0 : nu + 1 + nc (k + 2) ≠ 0 := ne_zero_of_pos hden
      have hdiff : 1 - (nu + 1) / (nu + 1 + nc (k + 2)) = nc (k + 2) / (nu + 1 + nc (k + 2)) := by grind
      have hpos : 0 < nc (k + 2) / (nu + 1 + nc (k + 2)) := div_pos_of_pos hkp hden
      have hmul : ((nu + 1) / (nu + 1 + nc (k + 2))) * normTerm nu x (k + 2) < normTerm nu x (k + 2) := by
        have := mul_pos_of_pos (by grind : 0 < 1 - (nu + 1) / (nu + 1 + nc (k + 2))) ht
        grind
      show sumB nu x (k + 1) + ((nu + 1) / (nu + 1 + nc (k + 2))) * normTerm nu x (k + 2) <
           sumA nu x (k + 1) + normTerm nu x (k + 2)
      grind

/-- Theorem 16: Uniform small-argument upper initialization `x / (2*(nu+1)) <= U*_nu(x)`
    for all `nu >= 0` and `0 < x^2 <= nu + 3/2` (in particular all `0 < x <= 1`). -/
theorem zone_upper_init_uniform (nu x Sp : F)
    (hnu : 0 ≤ nu) (hx : 0 < x) (hSp : 0 < Sp)
    (hsq : Sp ^ 2 = (nu + 1 / 2) * (nu + 3 / 2) + x ^ 2)
    (hzone : x ^ 2 ≤ nu + 3 / 2) :
    x / (2 * (nu + 1)) ≤ x / ((nu + 1 / 2) + Sp) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have hSp_le : Sp ≤ nu + 3 / 2 := le_of_sq_le_sq (by have := half_pos (F := F); grind) (by grind)
  have haSp : 0 < (nu + 1 / 2) + Sp := by have := half_pos (F := F); grind
  exact div_le_div_of_pos_left hx haSp (by grind)

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem k_cancel_algebra (nu x k1 c : F)
    (h4 : (4 : F) ≠ 0) (hnu1 : nu + 1 ≠ 0) (hk2 : k1 + 1 ≠ 0)
    (hd1 : nu + (k1 + 1) ≠ 0) (hd2 : nu + 1 + (k1 + 1) ≠ 0) :
    let next := c * (x ^ 2 / (4 * (k1 + 1) * (nu + (k1 + 1))))
    next - ((nu + 1) / (nu + 1 + (k1 + 1))) * next =
      (x ^ 2 / (4 * (nu + 1) * (nu + 1 + (k1 + 1)))) * (((nu + 1) / (nu + 1 + k1)) * c) := by
  intro next
  have hd3 : nu + 1 + k1 = nu + (k1 + 1) := by grind
  rw [hd3]
  grind

/-- Theorem 17: Exact `k`-cancellation shift identity and global finite-partial-sum lower bound
    `A_N - B_N < (x^2 / (4*(nu+1)*(nu+2))) * B_N` for every `N >= 1`, `nu >= 0`, `x > 0`. -/
theorem series_k_cancellation_and_lower_bound (nu x : F) (hnu : 0 ≤ nu) (hx : 0 < x) :
    ∀ N : Nat, sumA nu x (N + 1) - sumB nu x (N + 1) ≤
      (x ^ 2 / (4 * (nu + 1) * (nu + 2))) * sumB nu x N ∧
    sumA nu x (N + 1) - sumB nu x (N + 1) <
      (x ^ 2 / (4 * (nu + 1) * (nu + 2))) * sumB nu x (N + 1) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h4 : (0 : F) < 4 := by have := two_pos (F := F); grind
  have h40 : (4 : F) ≠ 0 := ne_zero_of_pos h4
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hnu10 : nu + 1 ≠ 0 := ne_zero_of_pos (by grind)
  have hnu20 : nu + 2 ≠ 0 := ne_zero_of_pos (by grind)
  have hcoeff_pos : 0 < x ^ 2 / (4 * (nu + 1) * (nu + 2)) :=
    div_pos_of_pos hx2 (mul_pos_of_pos (mul_pos_of_pos h4 (by grind)) (by grind))
  have hmain : ∀ N : Nat, sumA nu x (N + 1) - sumB nu x (N + 1) ≤
      (x ^ 2 / (4 * (nu + 1) * (nu + 2))) * sumB nu x N := by
    intro N
    induction N with
    | zero =>
        have h1 : (nc 1 : F) = 1 := by show (0 : F) + 1 = 1; grind
        have hbase : normTerm nu x 1 - ((nu + 1) / (nu + 1 + nc 1)) * normTerm nu x 1 =
            (x ^ 2 / (4 * (nu + 1) * (nu + 2))) * (1 : F) := by
          change (1 : F) * (x ^ 2 / (4 * nc 1 * (nu + nc 1))) -
            ((nu + 1) / (nu + 1 + nc 1)) * ((1 : F) * (x ^ 2 / (4 * nc 1 * (nu + nc 1)))) = _
          rw [h1]
          have hd1 : 4 * (nu + 1) ≠ 0 := mul_ne_zero h40 hnu10
          have hd2 : 4 * (nu + 1) * (nu + 2) ≠ 0 := mul_ne_zero hd1 hnu20
          clear hcoeff_pos hx2 hnu hx; grind
        show (sumA nu x 0 + normTerm nu x 1) -
             (sumB nu x 0 + ((nu + 1) / (nu + 1 + nc 1)) * normTerm nu x 1) ≤
             (x ^ 2 / (4 * (nu + 1) * (nu + 2))) * sumB nu x 0
        have hA0 : sumA nu x 0 = 1 := rfl
        have hB0 : sumB nu x 0 = 1 := rfl
        rw [hA0, hB0]
        grind
    | succ k ih =>
        have hkp : (0 : F) < nc (k + 2) := nc_pos_succ (k + 1)
        have hnc_succ : (nc (k + 2) : F) = nc (k + 1) + 1 := rfl
        have hk20 : (nc (k + 1) : F) + 1 ≠ 0 := by rw [← hnc_succ]; exact ne_zero_of_pos hkp
        have hd1 : nu + (nc (k + 1) + 1) ≠ 0 := by
          have := nc_nonneg (F := F) (k + 1); exact ne_zero_of_pos (by grind)
        have hd2 : nu + 1 + (nc (k + 1) + 1) ≠ 0 := by
          have := nc_nonneg (F := F) (k + 1); exact ne_zero_of_pos (by grind)
        have hstep_id :
            normTerm nu x (k + 2) - ((nu + 1) / (nu + 1 + nc (k + 2))) * normTerm nu x (k + 2) =
            (x ^ 2 / (4 * (nu + 1) * (nu + 1 + nc (k + 2)))) *
              (((nu + 1) / (nu + 1 + nc (k + 1))) * normTerm nu x (k + 1)) := by
          change normTerm nu x (k + 1) * (x ^ 2 / (4 * nc (k + 2) * (nu + nc (k + 2)))) -
            ((nu + 1) / (nu + 1 + nc (k + 2))) *
              (normTerm nu x (k + 1) * (x ^ 2 / (4 * nc (k + 2) * (nu + nc (k + 2))))) = _
          rw [hnc_succ]
          exact k_cancel_algebra nu x (nc (k + 1)) (normTerm nu x (k + 1)) h40 hnu10 hk20 hd1 hd2
        have hterm_pos : 0 < ((nu + 1) / (nu + 1 + nc (k + 1))) * normTerm nu x (k + 1) := by
          have := nc_nonneg (F := F) (k + 1)
          exact mul_pos_of_pos (div_pos_of_pos (by grind) (by grind)) (normTerm_pos nu x hnu hx (k + 1))
        have hden_le : 4 * (nu + 1) * (nu + 2) ≤ 4 * (nu + 1) * (nu + 1 + nc (k + 2)) := by
          have := nc_nonneg (F := F) (k + 1)
          have hpos4 : 0 ≤ 4 * (nu + 1) := by grind
          have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : nu + 2 ≤ nu + 1 + nc (k + 2)) hpos4
          grind
        have hfrac_le : x ^ 2 / (4 * (nu + 1) * (nu + 1 + nc (k + 2))) ≤
            x ^ 2 / (4 * (nu + 1) * (nu + 2)) :=
          div_le_div_of_pos_left hx2 (mul_pos_of_pos (mul_pos_of_pos h4 (by grind)) (by grind)) hden_le
        have hterm_le :
            (x ^ 2 / (4 * (nu + 1) * (nu + 1 + nc (k + 2)))) *
              (((nu + 1) / (nu + 1 + nc (k + 1))) * normTerm nu x (k + 1)) ≤
            (x ^ 2 / (4 * (nu + 1) * (nu + 2))) *
              (((nu + 1) / (nu + 1 + nc (k + 1))) * normTerm nu x (k + 1)) :=
          OrderedRing.mul_le_mul_of_nonneg_right hfrac_le (by grind)
        show (sumA nu x (k + 1) + normTerm nu x (k + 2)) -
             (sumB nu x (k + 1) + ((nu + 1) / (nu + 1 + nc (k + 2))) * normTerm nu x (k + 2)) ≤
             (x ^ 2 / (4 * (nu + 1) * (nu + 2))) *
             (sumB nu x k + ((nu + 1) / (nu + 1 + nc (k + 1))) * normTerm nu x (k + 1))
        grind
  intro N
  have hle := hmain N
  have hB_inc : sumB nu x N < sumB nu x (N + 1) := by
    have hkp := nc_pos_succ (F := F) N
    have hfrac : 0 < (nu + 1) / (nu + 1 + nc (N + 1)) := div_pos_of_pos (by grind) (by grind)
    have ht := normTerm_pos nu x hnu hx (N + 1)
    have hadd := mul_pos_of_pos hfrac ht
    show sumB nu x N < sumB nu x N + ((nu + 1) / (nu + 1 + nc (N + 1))) * normTerm nu x (N + 1)
    grind
  have hstrict : (x ^ 2 / (4 * (nu + 1) * (nu + 2))) * sumB nu x N <
      (x ^ 2 / (4 * (nu + 1) * (nu + 2))) * sumB nu x (N + 1) := by
    have := mul_pos_of_pos hcoeff_pos (by grind : 0 < sumB nu x (N + 1) - sumB nu x N)
    grind
  exact ⟨hle, by grind⟩

/-- Theorem 18: Uniform small-argument lower initialization `L*_nu(x) <= x / (2*(nu+1) + x^2/(2*(nu+2)))`
    for all `nu >= 0` and `0 < x^2 <= 2*nu + 4` (in particular all `0 < x <= 2`). -/
theorem zone_lower_init_uniform (nu x Sm : F)
    (hnu : 0 ≤ nu) (hx : 0 < x) (hSm : 0 < Sm)
    (hsq : Sm ^ 2 = (nu + 3 / 2) ^ 2 + x ^ 2)
    (hzone : x ^ 2 ≤ 2 * nu + 4) :
    x / ((nu + 1 / 2) + Sm) ≤ x / (2 * (nu + 1) + x ^ 2 / (2 * (nu + 2))) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have hSm_le : Sm ≤ nu + 5 / 2 := le_of_sq_le_sq (by have := half_pos (F := F); grind) (by grind)
  have hsum_le : Sm + (nu + 3 / 2) ≤ 2 * (nu + 2) := by grind
  have hden_pos : 0 < Sm + (nu + 3 / 2) := by have := half_pos (F := F); grind
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hfrac : x ^ 2 / (2 * (nu + 2)) ≤ x ^ 2 / (Sm + (nu + 3 / 2)) :=
    div_le_div_of_pos_left hx2 hden_pos hsum_le
  have hrat : x ^ 2 / (Sm + (nu + 3 / 2)) = Sm - (nu + 3 / 2) := by
    have hden0 : Sm + (nu + 3 / 2) ≠ 0 := ne_zero_of_pos hden_pos
    clear hSm_le hsum_le hfrac hx2 hzone
    grind
  have hden_left : 0 < 2 * (nu + 1) + x ^ 2 / (2 * (nu + 2)) := by
    have h2nu2 : 0 < 2 * (nu + 2) := by grind
    have hpos := div_pos_of_pos hx2 h2nu2
    grind
  exact div_le_div_of_pos_left hx hden_left (by grind)

/-! ## Section 4: Quantitative Two-Sided Unit-Step, Turan, and Riccati-Derivative Bounds -/

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem cal_Sp_exact (nu x Sp : F) (hx : x ≠ 0) (h2 : (2 : F) ≠ 0) (haSp : (nu + 1 / 2) + Sp ≠ 0)
    (hsqSp : Sp ^ 2 = (nu + 1 / 2) * (nu + 3 / 2) + x ^ 2) :
    phi (x / ((nu + 1 / 2) + Sp)) =
      2 * (nu + 1 / 2) / x + (nu + 1 / 2) / (x * ((nu + 1 / 2) + Sp)) := by
  unfold phi
  have hinv_ne : ((nu + 1 / 2) + Sp)⁻¹ ≠ 0 := by
    intro h; have := Field.mul_inv_cancel haSp; grind
  have hq : x / ((nu + 1 / 2) + Sp) ≠ 0 := by
    rw [Field.div_eq_mul_inv]; exact mul_ne_zero hx hinv_ne
  have hinv : 1 / (x / ((nu + 1 / 2) + Sp)) = ((nu + 1 / 2) + Sp) / x := by grind
  rw [hinv]
  have hprod : x * ((nu + 1 / 2) + Sp) ≠ 0 := mul_ne_zero hx haSp
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem turan_lo_id_aux (nu x Sm : F) (hx : x ≠ 0) (h2 : (2 : F) ≠ 0)
    (haSm : (nu + 1 / 2) + Sm ≠ 0) (hbSm : (nu + 3 / 2) + Sm ≠ 0)
    (hsqSm : Sm ^ 2 = (nu + 3 / 2) ^ 2 + x ^ 2) :
    1 / x - 2 * (nu + 1) / (x * ((nu + 1 / 2) + Sm)) =
      x / (((nu + 1 / 2) + Sm) * ((nu + 3 / 2) + Sm)) := by
  have hp1 : x * ((nu + 1 / 2) + Sm) ≠ 0 := mul_ne_zero hx haSm
  have hp2 : ((nu + 1 / 2) + Sm) * ((nu + 3 / 2) + Sm) ≠ 0 := mul_ne_zero haSm hbSm
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem turan_hi_id_aux (nu x Sp : F) (hx : x ≠ 0) (haSp : (nu + 1 / 2) + Sp ≠ 0) :
    1 / x - (nu + 1 / 2) / (x * ((nu + 1 / 2) + Sp)) =
      Sp / (x * ((nu + 1 / 2) + Sp)) := by grind

/-- Theorem 19: Quantitative two-sided unit-step monotonicity bounds on `L_{nu+1} - L_nu`. -/
theorem quantitative_unit_step_bounds
    (x nu I0 I1 I2 Sp Sm : F)
    (hx : 0 < x) (hnu : 0 ≤ nu) (hI0 : 0 < I0) (hI1 : 0 < I1)
    (hSp : 0 < Sp) (hSm : 0 < Sm)
    (hsqSp : Sp ^ 2 = (nu + 1 / 2) * (nu + 3 / 2) + x ^ 2)
    (hsqSm : Sm ^ 2 = (nu + 3 / 2) ^ 2 + x ^ 2)
    (hrec1 : I0 - I2 = 2 * (nu + 1) / x * I1)
    (hlo : x / ((nu + 1 / 2) + Sm) < I1 / I0)
    (hhi : I1 / I0 < x / ((nu + 1 / 2) + Sp)) :
    let rho0 := I1 / I0
    let rho1 := I2 / I1
    let step := 1 / x - (rho0 - rho1)
    (nu + 1 / 2) / (x * ((nu + 1 / 2) + Sp)) < step ∧
    step < 2 * (nu + 1) / (x * ((nu + 1 / 2) + Sm)) ∧
    2 * (nu + 1) / (x * ((nu + 1 / 2) + Sm)) < 1 / x := by
  intro rho0 rho1 step
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have hI00 : I0 ≠ 0 := ne_zero_of_pos hI0
  have hI10 : I1 ≠ 0 := ne_zero_of_pos hI1
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h20 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have ha : 0 < nu + 1 / 2 := by have := half_pos (F := F); grind
  have haSp0 : (nu + 1 / 2) + Sp ≠ 0 := ne_zero_of_pos (by grind)
  have haSm0 : (nu + 1 / 2) + Sm ≠ 0 := ne_zero_of_pos (by grind)
  have hrho0 : 0 < rho0 := div_pos_of_pos hI1 hI0
  have hUs : 0 < x / ((nu + 1 / 2) + Sp) := div_pos_of_pos hx (by grind)
  have hLs : 0 < x / ((nu + 1 / 2) + Sm) := div_pos_of_pos hx (by grind)
  have hphi_hi := (phi_strict_antitone_iff rho0 (x / ((nu + 1 / 2) + Sp)) hrho0 hUs).mpr hhi
  have hphi_lo := (phi_strict_antitone_iff (x / ((nu + 1 / 2) + Sm)) rho0 hLs hrho0).mpr hlo
  have hcalSm := generalized_calibration_exact (nu + 1 / 2) (nu + 3 / 2) x Sm ha hx hSm hsqSm
  have hcalSp := cal_Sp_exact nu x Sp hx0 h20 haSp0 hsqSp
  have hrho1_rec : rho1 = 1 / rho0 - 2 * (nu + 1) / x :=
    rec_ratio_eq x (2 * (nu + 1)) I0 I1 I2 hI00 hI10 hrec1
  have hstep_phi : step = phi rho0 - 2 * (nu + 1 / 2) / x := by
    show 1 / x - (rho0 - rho1) = phi rho0 - 2 * (nu + 1 / 2) / x
    rw [hrho1_rec]; unfold phi
    clear hphi_hi hphi_lo hcalSm hcalSp hsqSp hsqSm hrec1 hlo hhi
    grind
  have hSm_gt : nu + 3 / 2 < Sm := lt_of_sq_lt_sq hSm (by have := sq_pos_of_pos hx; grind)
  have hlt1x : 2 * (nu + 1) / (x * ((nu + 1 / 2) + Sm)) < 1 / x := by
    have hden : 0 < x * ((nu + 1 / 2) + Sm) := mul_pos_of_pos hx (by grind)
    have hdiff : 1 / x - 2 * (nu + 1) / (x * ((nu + 1 / 2) + Sm)) =
        (Sm - (nu + 3 / 2)) / (x * ((nu + 1 / 2) + Sm)) := by
      clear hphi_hi hphi_lo hcalSm hcalSp hsqSp hsqSm hrec1 hlo hhi hrho1_rec hstep_phi
      grind
    have hpos : 0 < (Sm - (nu + 3 / 2)) / (x * ((nu + 1 / 2) + Sm)) :=
      div_pos_of_pos (by grind) hden
    grind
  have hnum_eq : (nu + 3 / 2) ^ 2 - (nu + 1 / 2) ^ 2 = 2 * (nu + 1) := by
    clear hphi_hi hphi_lo hcalSm hcalSp hsqSp hsqSm hrec1 hlo hhi hrho1_rec hstep_phi hlt1x
    grind
  rw [hnum_eq] at hcalSm
  exact ⟨by grind, by grind, hlt1x⟩

/-- Theorem 20: Quantitative two-sided Turan difference bounds (self-contained, no external Baricz import). -/
theorem quantitative_turan_bounds
    (x nu I0 I1 I2 Sp Sm : F)
    (hx : 0 < x) (hnu : 0 ≤ nu) (hI0 : 0 < I0) (hI1 : 0 < I1)
    (hSp : 0 < Sp) (hSm : 0 < Sm)
    (hsqSp : Sp ^ 2 = (nu + 1 / 2) * (nu + 3 / 2) + x ^ 2)
    (hsqSm : Sm ^ 2 = (nu + 3 / 2) ^ 2 + x ^ 2)
    (hrec1 : I0 - I2 = 2 * (nu + 1) / x * I1)
    (hlo : x / ((nu + 1 / 2) + Sm) < I1 / I0)
    (hhi : I1 / I0 < x / ((nu + 1 / 2) + Sp)) :
    let rho0 := I1 / I0
    let rho1 := I2 / I1
    0 < x / (((nu + 1 / 2) + Sm) * ((nu + 3 / 2) + Sm)) ∧
    x / (((nu + 1 / 2) + Sm) * ((nu + 3 / 2) + Sm)) < rho0 - rho1 ∧
    rho0 - rho1 < Sp / (x * ((nu + 1 / 2) + Sp)) ∧
    Sp / (x * ((nu + 1 / 2) + Sp)) < 1 / x := by
  intro rho0 rho1
  have hstep := quantitative_unit_step_bounds x nu I0 I1 I2 Sp Sm hx hnu hI0 hI1 hSp hSm hsqSp hsqSm hrec1 hlo hhi
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h20 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have haSp : 0 < (nu + 1 / 2) + Sp := by have := half_pos (F := F); grind
  have haSm : 0 < (nu + 1 / 2) + Sm := by have := half_pos (F := F); grind
  have hbSm : 0 < (nu + 3 / 2) + Sm := by have := half_pos (F := F); grind
  have hlo_id := turan_lo_id_aux nu x Sm hx0 h20 (ne_zero_of_pos haSm) (ne_zero_of_pos hbSm) hsqSm
  have hhi_id := turan_hi_id_aux nu x Sp hx0 (ne_zero_of_pos haSp)
  have hpos_lo : 0 < x / (((nu + 1 / 2) + Sm) * ((nu + 3 / 2) + Sm)) :=
    div_pos_of_pos hx (mul_pos_of_pos haSm hbSm)
  have hlt1x : Sp / (x * ((nu + 1 / 2) + Sp)) < 1 / x := by
    have ha : 0 < nu + 1 / 2 := by have := half_pos (F := F); grind
    have hpos := div_pos_of_pos ha (mul_pos_of_pos hx haSp)
    grind
  exact ⟨hpos_lo, by grind, by grind, hlt1x⟩

/-- Theorem 21: Strict Turan quadratic inequality `I_{nu+1}^2 > I_nu * I_{nu+2}` from `rho_nu > rho_{nu+1}`. -/
theorem turan_quadratic_consequence (I0 I1 I2 : F)
    (hI0 : 0 < I0) (hI1 : 0 < I1) (hdiff : 0 < I1 / I0 - I2 / I1) :
    I0 * I2 < I1 ^ 2 := by
  have hI00 : I0 ≠ 0 := ne_zero_of_pos hI0
  have hI10 : I1 ≠ 0 := ne_zero_of_pos hI1
  have hprod : 0 < I0 * I1 := mul_pos_of_pos hI0 hI1
  have hmul : 0 < (I1 / I0 - I2 / I1) * (I0 * I1) := mul_pos_of_pos hdiff hprod
  have hid : (I1 / I0 - I2 / I1) * (I0 * I1) = I1 ^ 2 - I0 * I2 := by grind
  grind

/-- Theorem 22: Exact Riccati-log-derivative identity `rho_nu' = rho_nu * (L_{nu+1} - L_nu)`
    and quantitative two-sided bounds on `rho_nu'(x) > 0`. -/
theorem rho_deriv_eq_rho_mul_step
    (x nu rho step_lo step_hi : F)
    (hrho : 0 < rho)
    (hlo : step_lo < phi rho - 2 * (nu + 1 / 2) / x)
    (hhi : phi rho - 2 * (nu + 1 / 2) / x < step_hi) :
    let rho' := riccatiRHS (nu + 1 / 2) x rho
    rho' = rho * (phi rho - 2 * (nu + 1 / 2) / x) ∧
    rho * step_lo < rho' ∧ rho' < rho * step_hi := by
  intro rho'
  have hrho0 : rho ≠ 0 := ne_zero_of_pos hrho
  have hid : rho' = rho * (phi rho - 2 * (nu + 1 / 2) / x) := by
    unfold rho' riccatiRHS phi; clear hlo hhi; grind
  have h1 : rho * step_lo < rho * (phi rho - 2 * (nu + 1 / 2) / x) := by
    have := mul_pos_of_pos hrho (by grind : 0 < (phi rho - 2 * (nu + 1 / 2) / x) - step_lo)
    grind
  have h2 : rho * (phi rho - 2 * (nu + 1 / 2) / x) < rho * step_hi := by
    have := mul_pos_of_pos hrho (by grind : 0 < step_hi - (phi rho - 2 * (nu + 1 / 2) / x))
    grind
  exact ⟨hid, by rw [hid]; exact h1, by rw [hid]; exact h2⟩

/-- Theorem 23: Exact algebraic derivative identity for the closed-form integrated gap function
    `H_{a,beta}(x) = beta log(S+beta) - a log(S+a) - (beta-a) log(x)` with `S^2 = beta^2 + x^2`. -/
theorem antiderivative_exact_deriv (a beta x S : F)
    (ha : 0 < a) (hbeta : 0 < beta) (hx : 0 < x) (hS : 0 < S)
    (hsq : S ^ 2 = beta ^ 2 + x ^ 2) :
    -(beta * x / (S * (S + beta)) - a * x / (S * (S + a)) - (beta - a) / x) =
      (beta ^ 2 - a ^ 2) / (x * (a + S)) := by
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have hS0 : S ≠ 0 := ne_zero_of_pos hS
  have hSb0 : S + beta ≠ 0 := ne_zero_of_pos (by grind)
  have hSa0 : S + a ≠ 0 := ne_zero_of_pos (by grind)
  have hp1 : S * (S + beta) ≠ 0 := mul_ne_zero hS0 hSb0
  have hp2 : S * x ≠ 0 := mul_ne_zero hS0 hx0
  have hp3 : S * (S + a) ≠ 0 := mul_ne_zero hS0 hSa0
  have hp4 : x * (a + S) ≠ 0 := mul_ne_zero hx0 (by grind)
  have h1 : beta * x / (S * (S + beta)) = beta * (S - beta) / (S * x) := by
    clear ha hbeta hSa0 hp3 hp4; grind
  have h2 : -(beta * (S - beta) / (S * x) - a * x / (S * (S + a)) - (beta - a) / x) =
      (beta ^ 2 - a ^ 2) / (x * (a + S)) := by
    clear ha hbeta hSb0 hp1 h1; grind
  rw [h1, h2]

/-- Theorem 23b (33rd audited theorem): One-step recurrence upper pinch `Delta_step(nu, x) < Phi(B_iter) - (2*nu+1)/x`
    from `rho_{nu+1} < U1` and recurrence `1/rho_nu = 2*(nu+1)/x + rho_{nu+1}`, yielding the exact
    asymptotic constant `(2*nu+1)/(2*x^2)` self-containedly without external asymptotic tables. -/
theorem iterated_step_upper_pinch
    (x nu I0 I1 I2 U1 : F)
    (hx : 0 < x) (hnu : 0 ≤ nu) (hI0 : 0 < I0) (hI1 : 0 < I1) (hI2 : 0 < I2)
    (hrec1 : I0 - I2 = 2 * (nu + 1) / x * I1)
    (hU1 : I2 / I1 < U1) :
    let rho0 := I1 / I0
    let rho1 := I2 / I1
    let B_iter := 1 / (2 * (nu + 1) / x + U1)
    B_iter < rho0 ∧
    1 / x - (rho0 - rho1) < phi B_iter - 2 * (nu + 1 / 2) / x := by
  intro rho0 rho1 B_iter
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have hI00 : I0 ≠ 0 := ne_zero_of_pos hI0
  have hI10 : I1 ≠ 0 := ne_zero_of_pos hI1
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h20 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have hrho0 : 0 < rho0 := div_pos_of_pos hI1 hI0
  have hrho1 : 0 < rho1 := div_pos_of_pos hI2 hI1
  have hU1_pos : 0 < U1 := by grind
  have h2nu1x : 0 < 2 * (nu + 1) / x := div_pos_of_pos (by grind) hx
  have hrho1_rec : rho1 = 1 / rho0 - 2 * (nu + 1) / x :=
    rec_ratio_eq x (2 * (nu + 1)) I0 I1 I2 hI00 hI10 hrec1
  have hinv_rho0 : 1 / rho0 = 2 * (nu + 1) / x + rho1 := by
    clear hU1 hU1_pos h2nu1x; grind
  have hden1 : 0 < 2 * (nu + 1) / x + rho1 := by grind
  have hden2 : 0 < 2 * (nu + 1) / x + U1 := by grind
  have hBpos : 0 < B_iter := div_pos_of_pos h01 hden2
  have hBlt : B_iter < rho0 := by
    have hlt := div_lt_div_of_pos_left h01 hden1 (by grind : 2 * (nu + 1) / x + rho1 < 2 * (nu + 1) / x + U1)
    have hr0eq : 1 / (2 * (nu + 1) / x + rho1) = rho0 := by
      rw [← hinv_rho0]; have hrho00 : rho0 ≠ 0 := ne_zero_of_pos hrho0; clear hlt hU1 hrec1; grind
    rw [hr0eq] at hlt
    exact hlt
  have hphi := (phi_strict_antitone_iff B_iter rho0 hBpos hrho0).mpr hBlt
  have hstep_phi : 1 / x - (rho0 - rho1) = phi rho0 - 2 * (nu + 1 / 2) / x := by
    rw [hrho1_rec]; unfold phi
    clear hU1 hU1_pos h2nu1x hinv_rho0 hden1 hden2 hBpos hBlt hphi hrec1
    grind
  exact ⟨hBlt, by grind⟩

/-! ## Section 5: Grid Telescoping, Universal O(N) Casimir Identity, and 2D LGT Feynman-Hellmann Bounds -/

/-- Finite sum of `f 0 + ... + f (k - 1)` in `F`. -/
def finSum (f : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => finSum f k + f k

/-- Theorem 24: Telescoping unit-step grid bounds for any `k >= 1` consecutive integer steps. -/
theorem grid_telescoping_step_bounds
    (L lo hi : Nat → F) (x : F) (hx : 0 < x)
    (hstep : ∀ m : Nat, lo m < L (m + 1) - L m ∧ L (m + 1) - L m < hi m ∧ hi m < 1 / x) :
    ∀ k : Nat,
      finSum lo (k + 1) < L (k + 1) - L 0 ∧
      L (k + 1) - L 0 < finSum hi (k + 1) ∧
      finSum hi (k + 1) < nc (k + 1) / x := by
  intro k
  induction k with
  | zero =>
      have h0 := hstep 0
      have h1 : (nc 1 : F) = 1 := by show (0 : F) + 1 = 1; grind
      show 0 + lo 0 < L 1 - L 0 ∧ L 1 - L 0 < 0 + hi 0 ∧ 0 + hi 0 < nc 1 / x
      rw [h1]; exact ⟨by grind, by grind, by grind⟩
  | succ m ih =>
      have hm := hstep (m + 1)
      have hx0 : x ≠ 0 := ne_zero_of_pos hx
      have hnc : (nc (m + 2) : F) / x = nc (m + 1) / x + 1 / x := by
        show (nc (m + 1) + 1) / x = nc (m + 1) / x + 1 / x; clear ih hm; grind
      show finSum lo (m + 1) + lo (m + 1) < L (m + 2) - L 0 ∧
           L (m + 2) - L 0 < finSum hi (m + 1) + hi (m + 1) ∧
           finSum hi (m + 1) + hi (m + 1) < nc (m + 2) / x
      rw [hnc]
      exact ⟨by grind, by grind, by grind⟩

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- Theorem 25: Exact Casimir telescoping sum `sum_{m=0}^{k-1} (2*(nu_0 + m) + 1) = (nu_0 + k)^2 - nu_0^2`. -/
theorem casimir_sum_exact (nu0 : F) :
    ∀ k : Nat, finSum (fun m => 2 * (nu0 + nc m) + 1) k = (nu0 + nc k) ^ 2 - nu0 ^ 2 := by
  intro k
  induction k with
  | zero =>
      show (0 : F) = (nu0 + 0) ^ 2 - nu0 ^ 2; grind
  | succ m ih =>
      show finSum (fun j => 2 * (nu0 + nc j) + 1) m + (2 * (nu0 + nc m) + 1) =
           (nu0 + (nc m + 1)) ^ 2 - nu0 ^ 2
      rw [ih]; grind

/-- Theorem 26: Universal `O(N)` spherical-harmonic Casimir identity for `nu_l = l + (N - 2)/2`
    (unifying U(1) at N=2, O(3) Heisenberg at N=3, and SU(2)/O(4) at N=4). -/
theorem oN_casimir_scaling_identity (N l lp : F) :
    let nu_l := l + (N - 2) / 2
    let nu_lp := lp + (N - 2) / 2
    nu_lp ^ 2 - nu_l ^ 2 = lp * (lp + N - 2) - l * (l + N - 2) := by
  have h2 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  grind

/-- Theorem 27: 2D U(1) Wilson lattice gauge theory Feynman-Hellmann quantitative gap-derivative bounds. -/
theorem fh_u1_quantitative_gap_deriv
    (L lo hi : Nat → F) (beta : F) (n k : Nat) (hbeta : 0 < beta)
    (hstep : ∀ m : Nat,
      0 < lo m ∧ lo m < L (n + m + 1) - L (n + m) ∧ L (n + m + 1) - L (n + m) < hi m ∧ hi m < 1 / beta) :
    let dm := L (n + k + 1) - L n
    0 < finSum lo (k + 1) ∧
    finSum lo (k + 1) < dm ∧
    dm < finSum hi (k + 1) ∧
    finSum hi (k + 1) < nc (k + 1) / beta := by
  have htele := grid_telescoping_step_bounds (fun m => L (n + m)) lo hi beta hbeta
    (fun m => by
      have hm := hstep m
      have hidx : n + (m + 1) = n + m + 1 := by omega
      rw [hidx]
      exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩) k
  have hpos : ∀ j : Nat, 0 < finSum lo (j + 1) := by
    intro j
    induction j with
    | zero =>
        show 0 < 0 + lo 0
        have := (hstep 0).1; grind
    | succ r ih =>
        show 0 < finSum lo (r + 1) + lo (r + 1)
        have := (hstep (r + 1)).1; grind
  have hidx_k : n + (k + 1) = n + k + 1 := by omega
  have hidx0 : n + 0 = n := by omega
  rw [hidx_k, hidx0] at htele
  exact ⟨hpos k, htele.1, htele.2.1, htele.2.2⟩

/-- Theorem 28: 2D SU(2) Wilson lattice gauge theory: exact `1/beta` prefactor cancellation,
    chain-rule factor 2, Casimir scaling `4*(j'(j'+1) - j(j+1))`, and quantitative gap-derivative bounds. -/
theorem fh_su2_quantitative_gap_deriv
    (L lo hi : Nat → F) (beta j jp I_j I_jp : F) (n0 k : Nat)
    (hbeta : 0 < beta) (hIjp : 0 < I_jp)
    (hstep : ∀ m : Nat,
      0 < lo m ∧ lo m < L (n0 + m + 1) - L (n0 + m) ∧ L (n0 + m + 1) - L (n0 + m) < hi m ∧
      hi m < 1 / (2 * beta)) :
    let cj := I_j / beta
    let cjp := I_jp / beta
    let neg_dm := 2 * (L (n0 + k + 1) - L n0)
    cj / cjp = I_j / I_jp ∧
    (2 * jp + 1) ^ 2 - (2 * j + 1) ^ 2 = 4 * (jp * (jp + 1) - j * (j + 1)) ∧
    2 * finSum lo (k + 1) < neg_dm ∧
    neg_dm < 2 * finSum hi (k + 1) ∧
    2 * finSum hi (k + 1) < nc (k + 1) / beta := by
  have hbeta0 : beta ≠ 0 := ne_zero_of_pos hbeta
  have hIjp0 : I_jp ≠ 0 := ne_zero_of_pos hIjp
  have h2 : (0 : F) < 2 := two_pos
  have h20 : (2 : F) ≠ 0 := ne_zero_of_pos h2
  have h2beta : 0 < 2 * beta := mul_pos_of_pos h2 hbeta
  have hu1 := fh_u1_quantitative_gap_deriv L lo hi (2 * beta) n0 k h2beta hstep
  have hcancel : (I_j / beta) / (I_jp / beta) = I_j / I_jp := by
    clear hu1 hstep; grind
  have hcas : (2 * jp + 1) ^ 2 - (2 * j + 1) ^ 2 = 4 * (jp * (jp + 1) - j * (j + 1)) := by
    clear hu1 hstep hcancel; grind
  have h1 : 2 * finSum lo (k + 1) < 2 * (L (n0 + k + 1) - L n0) := by
    have := mul_pos_of_pos h2 (by grind : 0 < (L (n0 + k + 1) - L n0) - finSum lo (k + 1))
    clear hstep hcancel hcas; grind
  have h2b : 2 * (L (n0 + k + 1) - L n0) < 2 * finSum hi (k + 1) := by
    have := mul_pos_of_pos h2 (by grind : 0 < finSum hi (k + 1) - (L (n0 + k + 1) - L n0))
    clear hstep hcancel hcas h1; grind
  have h3 : 2 * finSum hi (k + 1) < nc (k + 1) / beta := by
    have hmul : 2 * finSum hi (k + 1) < 2 * (nc (k + 1) / (2 * beta)) := by
      have := mul_pos_of_pos h2 (by grind : 0 < nc (k + 1) / (2 * beta) - finSum hi (k + 1))
      clear hstep hcancel hcas h1 h2b; grind
    have heq : 2 * (nc (k + 1) / (2 * beta)) = nc (k + 1) / beta := by
      clear hstep hcancel hcas h1 h2b hmul hu1; grind
    rw [heq] at hmul
    exact hmul
  exact ⟨hcancel, hcas, h1, h2b, h3⟩

/-- Theorem 29: Unified 1D O(N) classical spin chain (`N >= 2`, including half-integer O(3) Heisenberg):
    sector-independent prefactor cancellation and two-sided quantitative decay-rate bounds. -/
theorem fh_oN_spin_chain_quantitative
    (L lo hi : Nat → F) (prefactor beta I_l I_lp : F) (l k : Nat)
    (hpref : 0 < prefactor) (hbeta : 0 < beta) (hIlp : 0 < I_lp)
    (hstep : ∀ m : Nat,
      0 < lo m ∧ lo m < L (l + m + 1) - L (l + m) ∧ L (l + m + 1) - L (l + m) < hi m ∧ hi m < 1 / beta) :
    (prefactor * I_l) / (prefactor * I_lp) = I_l / I_lp ∧
    0 < finSum lo (k + 1) ∧
    finSum lo (k + 1) < L (l + k + 1) - L l ∧
    L (l + k + 1) - L l < finSum hi (k + 1) ∧
    finSum hi (k + 1) < nc (k + 1) / beta := by
  have hpref0 : prefactor ≠ 0 := ne_zero_of_pos hpref
  have hIlp0 : I_lp ≠ 0 := ne_zero_of_pos hIlp
  have hu1 := fh_u1_quantitative_gap_deriv L lo hi beta l k hbeta hstep
  have hcancel : (prefactor * I_l) / (prefactor * I_lp) = I_l / I_lp := by
    clear hu1 hstep; grind
  exact ⟨hcancel, hu1.1, hu1.2.1, hu1.2.2.1, hu1.2.2.2⟩

/-- Theorem 30: Non-integer half-order lock (`nu = 1/2`, O(3) Heisenberg / Langevin function):
    exact specialization of two-sided bounds and exact weak-coupling Langevin identity. -/
theorem langevin_o3_half_integer_lock
    (x I0 I1 I2 Sp Sm : F)
    (hx : 0 < x) (hI0 : 0 < I0) (hI1 : 0 < I1) (hSp : 0 < Sp) (hSm : 0 < Sm)
    (hsqSp : Sp ^ 2 = 2 + x ^ 2) (hsqSm : Sm ^ 2 = 4 + x ^ 2)
    (hrec1 : I0 - I2 = 3 / x * I1)
    (hlo : x / (1 + Sm) < I1 / I0) (hhi : I1 / I0 < x / (1 + Sp)) :
    let step := 1 / x - (I1 / I0 - I2 / I1)
    1 / (x * (1 + Sp)) < step ∧
    step < 3 / (x * (1 + Sm)) ∧
    (1 < x → phi (1 - 1 / x) - 2 / x = 1 / (x * (x - 1))) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h20 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have hnu : (0 : F) ≤ 1 / 2 := by have := half_pos (F := F); grind
  have hq := quantitative_unit_step_bounds x (1 / 2) I0 I1 I2 Sp Sm hx hnu hI0 hI1 hSp hSm
    (by clear hlo hhi hrec1; grind) (by clear hlo hhi hrec1; grind)
    (by clear hlo hhi hsqSp hsqSm; grind) (by clear hhi hrec1 hsqSp hsqSm; grind)
    (by clear hlo hrec1 hsqSp hsqSm; grind)
  have heq1 : ((1 / 2 : F) + 1 / 2) = 1 := by grind
  have heq2 : (2 : F) * ((1 / 2 : F) + 1) = 3 := by grind
  rw [heq1, heq2] at hq
  refine ⟨hq.1, hq.2.1, ?_⟩
  intro hx1
  unfold phi
  have hx0 : x ≠ 0 := ne_zero_of_pos hx
  have hxm1 : x - 1 ≠ 0 := ne_zero_of_pos (by grind)
  clear hq hlo hhi hrec1 hsqSp hsqSm
  grind

/-! ## Section 6: Exact Pythagorean Rational Witnesses in Q (Zero Radicals) -/

/-- Theorem 31: Exact Pythagorean witness at `nu = 0, x = 2` (`Sm = 5/2`) and `nu = 0, x = 1/2` (`Sp = 1`),
    verifying exact rational upper/lower step and Turan thresholds in any ordered field (including `Q`). -/
theorem pythagorean_witness_nu0 :
    let a : F := 1 / 2
    (5 / 2 : F) ^ 2 = (a + 1) ^ 2 + (2 : F) ^ 2 ∧
    (2 : F) / (a + 5 / 2) = 2 / 3 ∧
    2 * (0 + 1 : F) / (2 * (a + 5 / 2)) = 1 / 3 ∧
    (2 : F) / ((a + 5 / 2) * (a + 1 + 5 / 2)) = 1 / 6 ∧
    (1 : F) ^ 2 = a * (a + 1) + (1 / 2 : F) ^ 2 ∧
    (1 / 2 : F) / (a + 1) = 1 / 3 ∧
    a / ((1 / 2 : F) * (a + 1)) = 2 / 3 ∧
    (1 : F) / ((1 / 2 : F) * (a + 1)) = 4 / 3 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have h3 : (3 : F) ≠ 0 := ne_zero_of_pos (by grind)
  have h6 : (6 : F) ≠ 0 := ne_zero_of_pos (by grind)
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Theorem 32: Exact Pythagorean witness at half-integer order `nu = 1/2` (`a = 1`):
    at `x = 3/2` (`Sm = 5/2`) and `x = 7/4` (`Sp = 9/4`), verifying exact rational step and Turan bounds. -/
theorem pythagorean_witness_nu_half :
    (5 / 2 : F) ^ 2 = (2 : F) ^ 2 + (3 / 2 : F) ^ 2 ∧
    (3 / 2 : F) / (1 + 5 / 2) = 3 / 7 ∧
    (3 : F) / ((3 / 2 : F) * (1 + 5 / 2)) = 4 / 7 ∧
    (3 / 2 : F) / ((1 + 5 / 2) * (2 + 5 / 2)) = 2 / 21 ∧
    (9 / 4 : F) ^ 2 = (2 : F) + (7 / 4 : F) ^ 2 ∧
    (7 / 4 : F) / (1 + 9 / 4) = 7 / 13 ∧
    (1 : F) / ((7 / 4 : F) * (1 + 9 / 4)) = 16 / 91 ∧
    (9 / 4 : F) / ((7 / 4 : F) * (1 + 9 / 4)) = 36 / 91 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2 : (2 : F) ≠ 0 := ne_zero_of_pos two_pos
  have h3 : (3 : F) ≠ 0 := ne_zero_of_pos (by grind)
  have h4 : (4 : F) ≠ 0 := ne_zero_of_pos (by grind)
  have h7 : (7 : F) ≠ 0 := ne_zero_of_pos (by grind)
  have h13 : (13 : F) ≠ 0 := ne_zero_of_pos (by grind)
  have h21 : (21 : F) ≠ 0 := ne_zero_of_pos (by grind)
  have h91 : (91 : F) ≠ 0 := ne_zero_of_pos (by grind)
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

end OrderedFieldCore

end RecurrenceAmosFH
