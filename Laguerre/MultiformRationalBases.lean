import Laguerre.MultiformArithmeticBounds
import Mathlib.NumberTheory.Height.NumberField

/-!+# Positive rational changes of logarithmic basis

An integer character matrix sends positive rational bases to positive
rational monomials. Its rows act on the real logarithms by the same
matrix. Independent rows preserve logarithmic independence, and the
new logarithmic heights are bounded by the weighted row lengths used
in the subgroup zero estimate.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Height
open scoped Classical

/-- The positive rational number attached to an integer character. -/
def rationalMonomial {r : ℕ} (α : Fin r → ℚ) (v : Fin r → ℤ) : ℚ :=
  ∏ i, α i ^ v i

/-- The weighted size of an integer character. -/
def weightedRowHeight {r : ℕ} (A : Fin r → ℝ) (v : Fin r → ℤ) : ℝ :=
  ∑ i, A i * |(v i : ℝ)|

theorem rationalMonomial_pos {r : ℕ} (α : Fin r → ℚ)
    (hα : ∀ i, 0 < α i) (v : Fin r → ℤ) : 0 < rationalMonomial α v := by
  exact Finset.prod_pos (fun i _ => zpow_pos (hα i) _)

theorem log_rationalMonomial {r : ℕ} (α : Fin r → ℚ)
    (hα : ∀ i, 0 < α i) (v : Fin r → ℤ) :
    Real.log (rationalMonomial α v : ℝ) =
      ∑ i, (v i : ℝ) * Real.log (α i : ℝ) := by
  simp only [rationalMonomial,Rat.cast_prod,Rat.cast_zpow]
  rw [Real.log_prod (fun i _ => zpow_ne_zero _ (by exact_mod_cast (hα i).ne'))]
  simp only [Real.log_zpow]

theorem logHeight_rationalMonomial_le {r : ℕ} (α : Fin r → ℚ)
    (A : Fin r → ℝ) (hA : ∀ i, logHeight₁ (α i) ≤ A i) (v : Fin r → ℤ) :
    logHeight₁ (rationalMonomial α v) ≤ weightedRowHeight A v := by
  calc
    _ ≤ ∑ i,logHeight₁ (α i ^ v i) := Height.logHeight₁_prod_le _ _
    _ ≤ weightedRowHeight A v := by
      apply Finset.sum_le_sum
      intro i _
      rw [Height.logHeight₁_zpow]
      have hc : ((v i).natAbs : ℝ) = |(v i : ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
      rw [hc,mul_comm]
      exact mul_le_mul_of_nonneg_right (hA i) (abs_nonneg _)

theorem weightedRowHeight_ge_two {r : ℕ} (A : Fin r → ℝ)
    (hA : ∀ i, 2 ≤ A i) (v : Fin r → ℤ) (hv : v ≠ 0) :
    2 ≤ weightedRowHeight A v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact hv (funext hh)
  have hvi : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  calc
    _ ≤ A i := hA i
    _ ≤ A i * |(v i : ℝ)| := le_mul_of_one_le_right (by linarith [hA i]) hvi
    _ ≤ weightedRowHeight A v := by
      unfold weightedRowHeight
      have hnonneg (j : Fin r) : 0 ≤ A j * |(v j : ℝ)| :=
        mul_nonneg (by linarith [hA j]) (abs_nonneg _)
      exact Finset.single_le_sum
        (fun j _ => hnonneg j) (Finset.mem_univ i)

/-- A linearly independent tuple defines an injective finite linear-combination map. -/
theorem finite_log_combination_injective {r : ℕ} (ℓ : Fin r → ℝ)
    (hℓ : LinearIndependent ℚ ℓ) :
    Function.Injective (Fintype.linearCombination ℚ ℓ) := by
  apply (LinearMap.ker_eq_bot).mp
  apply (LinearMap.ker_eq_bot').mpr
  intro v hv
  exact funext (Fintype.linearIndependent_iff.mp hℓ v hv)

theorem rationalMonomial_logs_independent {r ρ : ℕ} (α : Fin r → ℚ)
    (hα : ∀ i, 0 < α i)
    (hlog : LinearIndependent ℚ (fun i => Real.log (α i : ℝ)))
    (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ))) :
    LinearIndependent ℚ (fun j => Real.log (rationalMonomial α (M j) : ℝ)) := by
  have hinj := finite_log_combination_injective _ hlog
  have hh := hM.map' (Fintype.linearCombination ℚ (fun i => Real.log (α i : ℝ)))
    ((LinearMap.ker_eq_bot).mpr hinj)
  convert hh using 1
  · funext j
    simp only [Function.comp_apply,Fintype.linearCombination_apply,Rat.smul_def,Rat.cast_intCast,
      log_rationalMonomial α hα]
  all_goals rfl

theorem log_num_le_logHeight (a : ℚ) :
    Real.log (a.num.natAbs : ℝ) ≤ logHeight₁ a := by
  by_cases hn : a.num.natAbs = 0
  · simpa only [hn,Nat.cast_zero,Real.log_zero] using Height.zero_le_logHeight₁ a
  · rw [Rat.logHeight₁_eq_log_max]
    apply Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hn))
    exact_mod_cast (le_max_left a.num.natAbs a.den)

theorem log_den_le_logHeight (a : ℚ) :
    Real.log (a.den : ℝ) ≤ logHeight₁ a := by
  rw [Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by exact_mod_cast a.den_pos)
  exact_mod_cast (le_max_right a.num.natAbs a.den)

/-- The real logarithm of a positive rational is bounded in absolute value
by its absolute logarithmic height. -/
theorem abs_log_le_logHeight {a : ℚ} (ha : 0 < a) :
    |Real.log (a : ℝ)| ≤ logHeight₁ a := by
  have hnum : 0 < a.num := Rat.num_pos.mpr ha
  have hnumR : (0 : ℝ) < a.num := by exact_mod_cast hnum
  have hdenR : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos
  have hnumAbs : (a.num.natAbs : ℝ) = (a.num : ℝ) := by
    have hh : (a.num.natAbs : ℝ) = |(a.num : ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    exact hh.trans (abs_of_pos hnumR)
  have hnum1 : (1 : ℝ) ≤ a.num := by exact_mod_cast (show 1 ≤ a.num by omega)
  have hden1 : (1 : ℝ) ≤ a.den := by exact_mod_cast a.den_pos
  have hn0 : 0 ≤ Real.log (a.num : ℝ) := Real.log_nonneg hnum1
  have hd0 : 0 ≤ Real.log (a.den : ℝ) := Real.log_nonneg hden1
  have hn := log_num_le_logHeight a
  rw [hnumAbs] at hn
  have hd := log_den_le_logHeight a
  rw [Rat.cast_def,Real.log_div hnumR.ne' hdenR.ne',abs_le]
  constructor <;> linarith

end Laguerre.Multiform
