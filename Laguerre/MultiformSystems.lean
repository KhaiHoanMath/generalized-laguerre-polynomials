import Laguerre.MultiformSquareCase

/-!
# Positive rational logarithmic systems

This module packages the exact data used in the simultaneous rank induction:
positive rational bases, independent real logarithms, independent integer
form rows, and explicit height and coefficient bounds. The elementary square
case is proved unconditionally. The general estimate is only defined here;
its nonsquare instances require the subsequent rank-reduction argument.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Height
open scoped Classical

/-- Exact data for an integral system of forms in independent logarithms
of positive rational numbers. -/
structure RationalLogSystem (r t : ℕ) where
  bases : Fin r → ℚ
  bases_pos : ∀ j,0<bases j
  logs_independent : LinearIndependent ℚ (fun j => Real.log (bases j : ℝ))
  coeff : Fin t → Fin r → ℤ
  rows_independent : LinearIndependent ℚ (fun i j => (coeff i j : ℚ))
  heights : Fin r → ℝ
  coeffBound : ℝ
  heights_ge_two : ∀ j,2≤heights j
  coeffBound_ge_four : 4≤coeffBound
  height_bound : ∀ j,logHeight₁ (bases j)≤heights j
  coeff_bound : ∀ i j,|(coeff i j : ℝ)|≤coeffBound

namespace RationalLogSystem

def heightProduct {r t : ℕ} (S : RationalLogSystem r t) : ℝ := ∏ j,S.heights j

def logParameter {r t : ℕ} (S : RationalLogSystem r t) : ℝ :=
  Real.log (S.coeffBound*S.heightProduct)

def geometricHeight {r t : ℕ} (S : RationalLogSystem r t) : ℝ :=
  S.heightProduct^(1/(t : ℝ))

def form {r t : ℕ} (S : RationalLogSystem r t) (i : Fin t) : ℝ :=
  ∑ j,(S.coeff i j : ℝ)*Real.log (S.bases j : ℝ)

theorem heightProduct_ge_one {r t : ℕ} (S : RationalLogSystem r t) :
    1≤S.heightProduct := Finset.one_le_prod (fun j _ => by linarith [S.heights_ge_two j])

theorem heightProduct_pos {r t : ℕ} (S : RationalLogSystem r t) :
    0<S.heightProduct := lt_of_lt_of_le zero_lt_one S.heightProduct_ge_one

theorem logParameter_ge_one {r t : ℕ} (S : RationalLogSystem r t) :
    1≤S.logParameter := by
  unfold logParameter
  apply (Real.le_log_iff_exp_le (mul_pos (by linarith [S.coeffBound_ge_four]) S.heightProduct_pos)).mpr
  have hh := le_mul_of_one_le_right (show 0≤S.coeffBound by linarith [S.coeffBound_ge_four])
    S.heightProduct_ge_one
  exact Real.exp_one_lt_three.le.trans (by linarith [S.coeffBound_ge_four])

theorem geometricHeight_ge_one {r t : ℕ} (S : RationalLogSystem r t) :
    1≤S.geometricHeight :=
  Real.one_le_rpow S.heightProduct_ge_one (by positivity)

theorem coeffBound_le_exp_logParameter {r t : ℕ} (S : RationalLogSystem r t) :
    S.coeffBound≤Real.exp S.logParameter := by
  rw [logParameter,Real.exp_log (mul_pos (by linarith [S.coeffBound_ge_four]) S.heightProduct_pos)]
  exact le_mul_of_one_le_right (by linarith [S.coeffBound_ge_four]) S.heightProduct_ge_one

theorem heightProduct_le_exp_logParameter {r t : ℕ} (S : RationalLogSystem r t) :
    S.heightProduct≤Real.exp S.logParameter := by
  rw [logParameter,Real.exp_log (mul_pos (by linarith [S.coeffBound_ge_four]) S.heightProduct_pos)]
  exact le_mul_of_one_le_left S.heightProduct_pos.le (by linarith [S.coeffBound_ge_four])

end RationalLogSystem

/-- The weak simultaneous estimate used by the rank induction. This is a
target proposition; an instance must be supplied by a proved theorem. -/
def RationalMultiformEstimate (r t : ℕ) (C : ℝ) (E : ℕ) : Prop :=
  ∀ S : RationalLogSystem r t, ∃ i : Fin t,
    Real.exp (-(C*S.geometricHeight*S.logParameter^E)) < |S.form i|

theorem RationalMultiformEstimate.mono_constant {r t : ℕ} {C C' : ℝ} {E : ℕ}
    (h : RationalMultiformEstimate r t C E) (hCC' : C≤C') :
    RationalMultiformEstimate r t C' E := by
  intro S
  obtain ⟨i,hi⟩ := h S
  refine ⟨i,lt_of_le_of_lt ?_ hi⟩
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCC' (by linarith [S.geometricHeight_ge_one]))
    (pow_nonneg (by linarith [S.logParameter_ge_one]) _)

theorem RationalMultiformEstimate.mono_exponent {r t : ℕ} {C : ℝ} {E E' : ℕ}
    (h : RationalMultiformEstimate r t C E) (hC : 0≤C) (hEE' : E≤E') :
    RationalMultiformEstimate r t C E' := by
  intro S
  obtain ⟨i,hi⟩ := h S
  refine ⟨i,lt_of_le_of_lt ?_ hi⟩
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ S.logParameter_ge_one hEE')
    (mul_nonneg hC (by linarith [S.geometricHeight_ge_one]))

/-- Every square system is covered by the elementary rational base case. -/
theorem square_rationalMultiformEstimate {r : ℕ} (hr : 1≤r) :
    RationalMultiformEstimate r r ((r : ℝ)*(r.factorial : ℝ)+r+2) 1 := by
  intro S
  simpa only [RationalLogSystem.form,RationalLogSystem.geometricHeight,
    RationalLogSystem.logParameter,RationalLogSystem.heightProduct,pow_one] using
    square_rational_logarithm_estimate hr S.bases S.bases_pos S.logs_independent
      S.coeff S.rows_independent S.heights S.coeffBound S.heights_ge_two S.coeffBound_ge_four
      S.height_bound S.coeff_bound

end Laguerre.Multiform
