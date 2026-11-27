import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Retaining many indices under two allocation budgets

The first budget counts exceptional prime factors and the second bounds
the sum of logarithmic cofactors. An elementary weighted count retains
many indices satisfying both individual bounds simultaneously.
-/

noncomputable section
namespace Laguerre
open Finset
open scoped Classical

/-- Two total budgets leave a quantitatively large set of good indices. -/
theorem exists_many_two_budget_indices {ι : Type*} (I : Finset ι)
    (a : ι→ℕ) (w : ι→ℝ) (R : ℕ) {A W H K : ℝ}
    (hH : 0<H) (hw : ∀i∈I,0≤w i)
    (ha : (∑i∈I,(a i:ℝ))≤A) (hW : (∑i∈I,w i)≤W)
    (hcard : K+A/(R+1)+W/H<(I.card:ℝ)) :
    ∃ J : Finset ι, J⊆I ∧ K<(J.card:ℝ) ∧
      ∀i∈J,a i≤R ∧ w i≤H := by
  let good (i : ι) := a i≤R ∧ w i≤H
  let J := I.filter good
  have hR : (0:ℝ)<R+1 := by positivity
  have hpoint (i : ι) (hi : i∈I) :
      (1:ℝ)≤(if good i then 1 else 0)+(a i:ℝ)/(R+1)+w i/H := by
    have ha0 : 0≤(a i:ℝ)/(R+1) := div_nonneg (Nat.cast_nonneg _) hR.le
    have hw0 : 0≤w i/H := div_nonneg (hw i hi) hH.le
    by_cases hg : good i
    · rw [if_pos hg]
      linarith
    · rw [if_neg hg]
      by_cases hai : a i≤R
      · have hwi : H<w i := lt_of_not_ge (fun h=>hg ⟨hai,h⟩)
        have hdiv : 1<w i/H := (one_lt_div hH).mpr hwi
        linarith
      · have hai' : (R:ℝ)+1≤a i := by exact_mod_cast (show R+1≤a i by omega)
        have hdiv : 1≤(a i:ℝ)/(R+1) := (le_div_iff₀ hR).mpr (by simpa using hai')
        linarith
  have hsum := sum_le_sum hpoint
  have hsumJ : (∑i∈I,if good i then (1:ℝ) else 0)=(J.card:ℝ) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div] at hsum
  rw [hsumJ] at hsum
  have hsumA := div_le_div_of_nonneg_right ha hR.le
  have hsumW := div_le_div_of_nonneg_right hW hH.le
  refine ⟨J,filter_subset _ _,by linarith,?_⟩
  intro i hi
  exact (mem_filter.mp hi).2

end Laguerre
