import Laguerre.MultiformDerivativeAlgebra
import Laguerre.MultiformPerturbation

/-!
# Taylor coefficients from multiform auxiliary vanishing

Initial mixed vanishing at the original exponential orbit kills every
polynomial derivative in a direction from the span of the chosen invariant
operators. Perturbation from the original logarithms to a nearby vector in that
span then bounds ordinary derivatives, and hence Taylor coefficients, on the
perturbed exponential curve. All constants and degree losses are explicit.
-/

noncomputable section
namespace Laguerre
open scoped BigOperators

/-- Weighted coefficient-growth factor for ordinary differentiation along an
exponential curve. -/
def curveDerivativeWeight {r : ℕ} (ℓ : Fin r → ℂ) (D : Fin (r + 1) → ℕ) : ℝ :=
  (D 0 : ℝ) + ∑ i : Fin r, (D i.succ : ℝ) * ‖ℓ i‖

theorem curveDerivativeWeight_nonneg {r : ℕ} (ℓ : Fin r → ℂ) (D : Fin (r + 1) → ℕ) :
    0 ≤ curveDerivativeWeight ℓ D := by
  unfold curveDerivativeWeight
  positivity

theorem invariantWeight_cons_eq_curveDerivativeWeight {r : ℕ}
    (ℓ : Fin r → ℂ) (D : Fin (r + 1) → ℕ) :
    (∑ i, ‖(Fin.cons 1 ℓ : Fin (r + 1) → ℂ) i‖ * (D i : ℝ)) =
      curveDerivativeWeight ℓ D := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, norm_one, one_mul, curveDerivativeWeight]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Explicit ordinary derivative bound obtained by combining mixed vanishing
with a nearby logarithm vector whose curve direction lies in the operator span. -/
theorem norm_iteratedDeriv_fAt_applyW_le_of_mixed_vanishing {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℂ) (t : Fin q → ℕ)
    (ℓ ℓ' : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (D : Fin (r + 1) → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A : Fin r → ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ A i)
    (z : ℂ) {R ε B : ℝ} (hz : ‖z‖ ≤ R) (hε : 0 ≤ ε)
    (hdiff : ∀ i, ‖ℓ' i - ℓ i‖ ≤ ε)
    (hsmall : R * ε * ∑ i : Fin r, (D i.succ : ℝ) ≤ 1)
    (hB : 0 ≤ B) (hw : ∀ k i, ‖w k i‖ ≤ B)
    (T : ℕ) (hvan : ∀ u : Fin q → ℕ, (∑ k, u k) ≤ T →
      Work.BW.fAt ℓ (Work.BW.applyW w u P) z = 0)
    (hspan : (Fin.cons 1 ℓ' : Fin (r + 1) → ℂ) ∈ Submodule.span ℂ (Set.range w))
    (m : ℕ) (hbudget : m + ∑ k, t k ≤ T) :
    ‖iteratedDeriv m (Work.BW.fAt ℓ' (Work.BW.applyW w t P)) z‖ ≤
      (2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) * curveDerivativeWeight ℓ' D ^ m *
        (B * ∑ i, (D i : ℝ)) ^ (∑ k, t k) * mvCoefficientMass P *
        (max 1 R) ^ D 0 * Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i) := by
  let Q := (Work.BW.derC (Fin.cons 1 ℓ'))^[m] (Work.BW.applyW w t P)
  have hQdeg (i) : Q.degreeOf i ≤ D i :=
    (degreeOf_iterate_invariantDeriv_le _ _ _ _).trans
      ((applyW_degree_and_coefficientMass_le w t P D hdeg).1 i)
  have hQzero : Work.BW.fAt ℓ Q z = 0 :=
    eval_iterate_invariantDeriv_eq_zero_of_span w P (Work.BW.ptC ℓ z) T hvan
      (Fin.cons 1 ℓ') hspan m t hbudget
  have hQmass : mvCoefficientMass Q ≤ curveDerivativeWeight ℓ' D ^ m *
      ((B * ∑ i, (D i : ℝ)) ^ (∑ k, t k) * mvCoefficientMass P) := by
    have h := mvCoefficientMass_iterate_invariantDeriv_le (Fin.cons 1 ℓ')
      (Work.BW.applyW w t P) D (applyW_degree_and_coefficientMass_le w t P D hdeg).1 m
    rw [invariantWeight_cons_eq_curveDerivativeWeight] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mvCoefficientMass_applyW_le_of_norm_le w t P D hdeg hB hw)
      (pow_nonneg (curveDerivativeWeight_nonneg _ _) _))
  have hpert := norm_fAt_sub_fAt_le ℓ ℓ' Q D hQdeg A hℓ z hz hε hdiff hsmall
  rw [hQzero, sub_zero] at hpert
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hE : 0 ≤ 2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ) := by positivity
  rw [iteratedDeriv_fAt_eq_invariantDeriv]
  calc
    _ ≤ (2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) * mvCoefficientMass Q *
        (max 1 R) ^ D 0 * Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i) := hpert
    _ ≤ (2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) *
        (curveDerivativeWeight ℓ' D ^ m *
          ((B * ∑ i, (D i : ℝ)) ^ (∑ k, t k) * mvCoefficientMass P)) *
        (max 1 R) ^ D 0 * Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_max_of_le_left zero_le_one) _)
      exact mul_le_mul_of_nonneg_left hQmass hE
    _ = _ := by ring

/-- The ordinary-derivative bound also bounds the Taylor coefficient, since
the factorial divisor has absolute value at least one. -/
theorem norm_taylorC_fAt_applyW_le_of_mixed_vanishing {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℂ) (t : Fin q → ℕ)
    (ℓ ℓ' : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (D : Fin (r + 1) → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A : Fin r → ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ A i)
    (z : ℂ) {R ε B : ℝ} (hz : ‖z‖ ≤ R) (hε : 0 ≤ ε)
    (hdiff : ∀ i, ‖ℓ' i - ℓ i‖ ≤ ε)
    (hsmall : R * ε * ∑ i : Fin r, (D i.succ : ℝ) ≤ 1)
    (hB : 0 ≤ B) (hw : ∀ k i, ‖w k i‖ ≤ B)
    (T : ℕ) (hvan : ∀ u : Fin q → ℕ, (∑ k, u k) ≤ T →
      Work.BW.fAt ℓ (Work.BW.applyW w u P) z = 0)
    (hspan : (Fin.cons 1 ℓ' : Fin (r + 1) → ℂ) ∈ Submodule.span ℂ (Set.range w))
    (m : ℕ) (hbudget : m + ∑ k, t k ≤ T) :
    ‖Work.BW.taylorC (Work.BW.fAt ℓ' (Work.BW.applyW w t P)) m z‖ ≤
      (2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) * curveDerivativeWeight ℓ' D ^ m *
        (B * ∑ i, (D i : ℝ)) ^ (∑ k, t k) * mvCoefficientMass P *
        (max 1 R) ^ D 0 * Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i) := by
  unfold Work.BW.taylorC
  rw [norm_div, norm_natCast]
  apply le_trans (div_le_self (norm_nonneg _) (by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos m))))
  exact norm_iteratedDeriv_fAt_applyW_le_of_mixed_vanishing w t ℓ ℓ' P D hdeg A hℓ z
    hz hε hdiff hsmall hB hw T hvan hspan m hbudget

end Laguerre
