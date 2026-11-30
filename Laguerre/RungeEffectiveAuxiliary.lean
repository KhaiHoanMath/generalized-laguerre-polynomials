import Laguerre.RungeEffectiveJets
import Laguerre.RungeEffectiveCauchy
import Laguerre.AnalyticTaylorSeries

/-!
# The constructed Runge auxiliary as an actual analytic function

The polynomial rectangle and the finite Laurent-jet matrix describe the
same function. This file proves that identity, transfers the cancelled
formal coefficients to actual derivatives, and bounds the normalized
auxiliary by its integral coefficient mass and a bound for the local
generator. These are the algebraic and analytic bridges required before
applying the explicit Cauchy/resultant height theorem.
-/

namespace Laguerre.RungeEffective

open Polynomial Module
open scoped Polynomial PowerSeries

section Values

variable {K : Type*} [Field K]

/-- The normalized value of the polynomial rectangle at one local point. -/
def normalizedAuxiliaryValue (e k M d : ℕ) (z : Fin ((M + 1) * d) → ℤ)
    (v w : K) : K :=
  ∑ col, let ij := finProdFinEquiv.symm col
    (z col : K) * v ^ (e * M + k * (d - 1) - (e * ij.1.val + k * ij.2.val)) *
      w ^ ij.2.val

theorem rectanglePolynomial_eval₂ (M d : ℕ) (z : Fin ((M + 1) * d) → ℤ)
    (T Y : K) :
    (rectanglePolynomial M d z).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) T) Y =
      ∑ i : Fin (M + 1), ∑ j : Fin d,
        ((z (finProdFinEquiv (i, j)) : K) * T ^ i.val) * Y ^ j.val := by
  simp [rectanglePolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]

/-- Multiplying by the common pole-clearing power gives precisely the
normalized polynomial used by the finite jet equations. -/
theorem normalizedAuxiliaryValue_eq (e k M d : ℕ)
    (z : Fin ((M + 1) * d) → ℤ) (v w : K) (hv : v ≠ 0) :
    normalizedAuxiliaryValue e k M d z v w =
      v ^ (e * M + k * (d - 1)) *
        (rectanglePolynomial M d z).eval₂
          (Polynomial.eval₂RingHom (Int.castRingHom K) ((v⁻¹) ^ e))
          ((v⁻¹) ^ k * w) := by
  rw [rectanglePolynomial_eval₂]
  unfold normalizedAuxiliaryValue
  rw [← (finProdFinEquiv : Fin (M + 1) × Fin d ≃ Fin ((M + 1) * d)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hw := monomial_pole_order_le e k M d i j
  rw [pow_sub₀ v hv hw]
  simp only [mul_pow, ← pow_mul, inv_pow, pow_add, mul_inv_rev]
  ring

end Values

section Analytic

noncomputable section

/-- The pole-cleared auxiliary, formed in the ring of actual analytic
functions at the origin. -/
def analyticAuxiliary (f : analyticAtZero) (e k M d : ℕ)
    (z : Fin ((M + 1) * d) → ℤ) : analyticAtZero :=
  ∑ col, let ij := finProdFinEquiv.symm col
    AnalyticTaylor.constant (z col : ℂ) *
      AnalyticTaylor.identity ^ (e * M + k * (d - 1) - (e * ij.1.val + k * ij.2.val)) *
      f ^ ij.2.val

theorem analyticAuxiliary_apply (f : analyticAtZero) (e k M d : ℕ)
    (z : Fin ((M + 1) * d) → ℤ) (v : ℂ) :
    (analyticAuxiliary f e k M d z).val v =
      normalizedAuxiliaryValue e k M d z v (f.val v) := by
  simp [analyticAuxiliary, normalizedAuxiliaryValue, AnalyticTaylor.constant,
    AnalyticTaylor.identity, Finset.sum_apply]

theorem seriesHom_analyticAuxiliary (f : analyticAtZero) (e k M d : ℕ)
    (z : Fin ((M + 1) * d) → ℤ) :
    AnalyticTaylor.seriesHom (analyticAuxiliary f e k M d z) =
      jetCombination (normalizedMonomialSeries (AnalyticTaylor.seriesHom f) e k M d) z := by
  simp [analyticAuxiliary, jetCombination, normalizedMonomialSeries,
    Algebra.smul_def, mul_assoc]

/-- Exact coefficient descent and the finite cancellation equations imply
vanishing derivatives of the actual analytic auxiliary. -/
theorem analyticAuxiliary_zero_jet {K : Type*} [Field K] [Algebra ℚ K]
    (ι : K →+* ℂ) (f : analyticAtZero) (g : K⟦X⟧)
    (hseries : AnalyticTaylor.seriesHom f = PowerSeries.map ι g)
    (e k M d N : ℕ) (z : Fin ((M + 1) * d) → ℤ)
    (hjet : ∀ ν ≤ N, PowerSeries.coeff ν
      (jetCombination (normalizedMonomialSeries g e k M d) z) = 0) :
    ∀ ν ≤ N, iteratedDeriv ν (analyticAuxiliary f e k M d z).val 0 = 0 := by
  intro ν hν
  have hmap : AnalyticTaylor.seriesHom (analyticAuxiliary f e k M d z) =
      PowerSeries.map ι (jetCombination (normalizedMonomialSeries g e k M d) z) := by
    rw [seriesHom_analyticAuxiliary, hseries]
    simp [jetCombination, normalizedMonomialSeries, Algebra.smul_def]
  have hc := congrArg (PowerSeries.coeff ν) hmap
  rw [AnalyticTaylor.coeff_seriesHom, PowerSeries.coeff_map, hjet ν hν, map_zero] at hc
  change iteratedDeriv ν (analyticAuxiliary f e k M d z).val 0 / (ν.factorial : ℂ) = 0 at hc
  exact (div_eq_zero_iff.mp hc).resolve_right (by exact_mod_cast Nat.factorial_ne_zero ν)

end

end Analytic

/-- A directly computable coefficient mass for the auxiliary polynomial. -/
def coefficientMass {c : ℕ} (z : Fin c → ℤ) : ℕ := ∑ j, (z j).natAbs

/-- The normalized auxiliary has a concrete boundary bound once the
normalized local generator does. -/
theorem norm_normalizedAuxiliaryValue_le (e k M d : ℕ)
    (z : Fin ((M + 1) * d) → ℤ) (v w : ℂ) (B : ℝ)
    (hv : ‖v‖ ≤ 1) (hB : 1 ≤ B) (hw : ‖w‖ ≤ B) :
    ‖normalizedAuxiliaryValue e k M d z v w‖ ≤
      (coefficientMass z : ℝ) * B ^ (d - 1) := by
  unfold normalizedAuxiliaryValue
  apply (norm_sum_le _ _).trans
  calc
    (∑ col, ‖(z col : ℂ) *
        v ^ (e * M + k * (d - 1) -
          (e * (finProdFinEquiv.symm col).1.val + k * (finProdFinEquiv.symm col).2.val)) *
        w ^ (finProdFinEquiv.symm col).2.val‖) ≤
        ∑ col, ((z col).natAbs : ℝ) * B ^ (d - 1) := by
      apply Finset.sum_le_sum
      intro col _
      have hj : (finProdFinEquiv.symm col : Fin (M + 1) × Fin d).2.val ≤ d - 1 := by
        have := (finProdFinEquiv.symm col : Fin (M + 1) × Fin d).2.isLt
        omega
      have hz : ‖(z col : ℂ)‖ = ((z col).natAbs : ℝ) := by simp
      simp only [norm_mul, norm_pow, hz]
      calc
        _ ≤ ((z col).natAbs : ℝ) * 1 * B ^ (d - 1) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv) (by positivity)
          · exact (pow_le_pow_left₀ (norm_nonneg _) hw _).trans (pow_le_pow_right₀ hB hj)
          · positivity
          · positivity
        _ = _ := by ring
    _ = (coefficientMass z : ℝ) * B ^ (d - 1) := by
      simp [coefficientMass, Finset.sum_mul]

end Laguerre.RungeEffective
