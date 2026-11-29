import Laguerre.MultiformAnalyticBounds

/-!
# Perturbing auxiliary exponential curves

A small change in the logarithm vector changes every auxiliary monomial by a
controlled small factor. Summing over the polynomial support gives a uniform
perturbation bound in terms of coefficient mass and coordinate degrees. The
bound applies to all mixed invariant derivatives without any restriction on
the codimension of the chosen directions.
-/

noncomputable section
namespace Laguerre
open scoped BigOperators

/-- A small change in a complex exponent gives a uniform first-order bound. -/
theorem norm_exp_sub_exp_le_of_sub_norm_le_one (x y : ℂ) (hxy : ‖y - x‖ ≤ 1) :
    ‖Complex.exp y - Complex.exp x‖ ≤ 2 * ‖y - x‖ * Real.exp ‖x‖ := by
  have heq : Complex.exp y - Complex.exp x =
      Complex.exp x * (Complex.exp (y - x) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, show x + (y - x) = y by ring]
  rw [heq, norm_mul]
  calc
    _ ≤ Real.exp ‖x‖ * (2 * ‖y - x‖) :=
      mul_le_mul (Complex.norm_exp_le_exp_norm x)
        (Complex.norm_exp_sub_one_le hxy) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- A torus monomial evaluated on an exponential curve is one exponential. -/
theorem prod_ptC_pow_eq {r : ℕ} (ℓ : Fin r → ℂ) (z : ℂ)
    (d : Fin (r + 1) →₀ ℕ) :
    (∏ i, (Work.BW.ptC ℓ z i) ^ d i) =
      z ^ d 0 * Complex.exp (z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ i) := by
  rw [Fin.prod_univ_succ]
  simp only [Work.BW.ptC, Fin.cons_zero, Fin.cons_succ]
  congr 1
  simp_rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Quantitative perturbation of an arbitrary auxiliary exponential curve.
Only the original logarithm vector needs a size bound. -/
theorem norm_fAt_sub_fAt_le {r : ℕ}
    (ℓ ℓ' : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (D : Fin (r + 1) → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A : Fin r → ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ A i)
    (z : ℂ) {R ε : ℝ} (hz : ‖z‖ ≤ R) (hε : 0 ≤ ε)
    (hdiff : ∀ i, ‖ℓ' i - ℓ i‖ ≤ ε)
    (hsmall : R * ε * ∑ i : Fin r, (D i.succ : ℝ) ≤ 1) :
    ‖Work.BW.fAt ℓ' P z - Work.BW.fAt ℓ P z‖ ≤
      (2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) * mvCoefficientMass P *
        (max 1 R) ^ D 0 * Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i) := by
  classical
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hsumD : 0 ≤ ∑ i : Fin r, (D i.succ : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have herr : 0 ≤ R * ε * ∑ i : Fin r, (D i.succ : ℝ) := by positivity
  have hmono (d : Fin (r + 1) →₀ ℕ) (hd : d ∈ P.support) :
      ‖P.coeff d * z ^ d 0 *
        (Complex.exp (z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ' i) -
          Complex.exp (z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ i))‖ ≤
      ‖P.coeff d‖ * (max 1 R) ^ D 0 *
        ((2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) *
          Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i)) := by
    have hdD (i) : d i ≤ D i := (MvPolynomial.monomial_le_degreeOf i hd).trans (hdeg i)
    have hlin : ‖∑ i : Fin r, (d i.succ : ℂ) * (ℓ' i - ℓ i)‖ ≤
        ε * ∑ i : Fin r, (D i.succ : ℝ) := by
      calc
        _ ≤ ∑ i : Fin r, ‖(d i.succ : ℂ) * (ℓ' i - ℓ i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin r, ε * (D i.succ : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul, norm_natCast]
          calc
            _ ≤ (D i.succ : ℝ) * ε := mul_le_mul
              (by exact_mod_cast hdD i.succ) (hdiff i) (norm_nonneg _) (Nat.cast_nonneg _)
            _ = _ := by ring
        _ = _ := (Finset.mul_sum ..).symm
    have hdelta : ‖z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ' i -
        z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ i‖ ≤
        R * ε * ∑ i : Fin r, (D i.succ : ℝ) := by
      have heq : z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ' i -
          z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ i =
          z * ∑ i : Fin r, (d i.succ : ℂ) * (ℓ' i - ℓ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [heq, norm_mul]
      calc
        _ ≤ R * (ε * ∑ i : Fin r, (D i.succ : ℝ)) :=
          mul_le_mul hz hlin (norm_nonneg _) hR
        _ = _ := by ring
    have horig : ‖z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ i‖ ≤
        R * ∑ i : Fin r, (D i.succ : ℝ) * A i := by
      rw [norm_mul]
      apply mul_le_mul hz _ (norm_nonneg _) hR
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_natCast]
      exact mul_le_mul (by exact_mod_cast hdD i.succ) (hℓ i)
        (norm_nonneg _) (Nat.cast_nonneg _)
    have hexp : ‖Complex.exp (z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ' i) -
        Complex.exp (z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ i)‖ ≤
        (2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) *
          Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i) := by
      apply (norm_exp_sub_exp_le_of_sub_norm_le_one _ _ (hdelta.trans hsmall)).trans
      have hfactor : 2 * ‖z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ' i -
          z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ i‖ ≤
          2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ) := by nlinarith
      exact mul_le_mul hfactor (Real.exp_le_exp.mpr horig) (Real.exp_pos _).le (by nlinarith)
    have hpow : ‖z‖ ^ d 0 ≤ (max 1 R) ^ D 0 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hz.trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (hdD 0))
    rw [norm_mul, norm_mul, norm_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) hexp
      (norm_nonneg _) (by positivity)
  have heval : Work.BW.fAt ℓ' P z - Work.BW.fAt ℓ P z =
      ∑ d ∈ P.support, P.coeff d * z ^ d 0 *
        (Complex.exp (z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ' i) -
          Complex.exp (z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ i)) := by
    unfold Work.BW.fAt
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [prod_ptC_pow_eq, prod_ptC_pow_eq]
    ring
  rw [heval]
  calc
    _ ≤ ∑ d ∈ P.support, ‖P.coeff d * z ^ d 0 *
        (Complex.exp (z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ' i) -
          Complex.exp (z * ∑ i : Fin r, (d i.succ : ℂ) * ℓ i))‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ P.support, ‖P.coeff d‖ * (max 1 R) ^ D 0 *
        ((2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) *
          Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i)) := Finset.sum_le_sum hmono
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; unfold mvCoefficientMass; ring

/-- The same perturbation bound after arbitrary mixed invariant
 differentiation, with explicit dependence on the total derivative order. -/
theorem norm_fAt_applyW_sub_fAt_applyW_le {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℂ) (t : Fin q → ℕ)
    (ℓ ℓ' : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (D : Fin (r + 1) → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A : Fin r → ℝ) (hℓ : ∀ i, ‖ℓ i‖ ≤ A i)
    (z : ℂ) {R ε B : ℝ} (hz : ‖z‖ ≤ R) (hε : 0 ≤ ε)
    (hdiff : ∀ i, ‖ℓ' i - ℓ i‖ ≤ ε)
    (hsmall : R * ε * ∑ i : Fin r, (D i.succ : ℝ) ≤ 1)
    (hB : 0 ≤ B) (hw : ∀ k i, ‖w k i‖ ≤ B) :
    ‖Work.BW.fAt ℓ' (Work.BW.applyW w t P) z - Work.BW.fAt ℓ (Work.BW.applyW w t P) z‖ ≤
      (2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) *
        (B * ∑ i, (D i : ℝ)) ^ (∑ k, t k) * mvCoefficientMass P *
        (max 1 R) ^ D 0 * Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hE : 0 ≤ 2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ) := by
    positivity
  calc
    _ ≤ (2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) *
        mvCoefficientMass (Work.BW.applyW w t P) *
        (max 1 R) ^ D 0 * Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i) :=
      norm_fAt_sub_fAt_le ℓ ℓ' _ D (applyW_degree_and_coefficientMass_le w t P D hdeg).1
        A hℓ z hz hε hdiff hsmall
    _ ≤ (2 * R * ε * ∑ i : Fin r, (D i.succ : ℝ)) *
        ((B * ∑ i, (D i : ℝ)) ^ (∑ k, t k) * mvCoefficientMass P) *
        (max 1 R) ^ D 0 * Real.exp (R * ∑ i : Fin r, (D i.succ : ℝ) * A i) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_max_of_le_left zero_le_one) _)
      exact mul_le_mul_of_nonneg_left
        (mvCoefficientMass_applyW_le_of_norm_le w t P D hdeg hB hw) hE
    _ = _ := by ring

end Laguerre
