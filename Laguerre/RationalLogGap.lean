import Laguerre.MatveevElementary

/-!
# An elementary lower bound for an arbitrary rational logarithmic form

Clearing the signs of the integral exponents writes the exponential of
the form as a ratio of two positive integers. Their separation gives a
lower bound even when the summands cancel. The price is linear dependence
on the coefficients, so this does not prove the uniform Matveev estimate.
It does prove the stated Matveev inequality whenever its full budget
dominates this elementary coefficient-height budget.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

private theorem term_le_prod_of_one_le {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 1 ≤ x i) {i : ι} (hi : i ∈ S) :
    x i ≤ ∏ j ∈ S, x j := by
  have hs : ({i} : Finset ι) ⊆ S := Finset.singleton_subset_iff.mpr hi
  simpa only [Finset.prod_singleton] using
    (Finset.prod_le_prod_of_subset_of_one_le hs
      (fun j hj => (by linarith [hx j (hs hj)])) (fun j hj _ => hx j hj))

/-- A nonzero integral linear combination of rational logarithms has an
elementary lower bound in the sum of coefficient-weighted heights.
This statement allows cancellation and unreduced rational bases. -/
theorem rational_log_form_elementary_lower_bound
    {ι : Type*} [Fintype ι] (a b : ι → ℕ) (c : ι → ℤ) (A : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : ∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i)
    (hne : (∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))) ≠ 0) :
    -(∑ i, |(c i : ℝ)| * A i) <
      Real.log |∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))| := by
  let x : ι → ℕ := fun i =>
    if 0 ≤ c i then a i ^ (c i).natAbs else b i ^ (c i).natAbs
  let y : ι → ℕ := fun i =>
    if 0 ≤ c i then b i ^ (c i).natAbs else a i ^ (c i).natAbs
  have hx (i : ι) : 0 < x i := by
    dsimp [x]
    split_ifs
    · exact pow_pos (ha i) _
    · exact pow_pos (hb i) _
  have hy (i : ι) : 0 < y i := by
    dsimp [y]
    split_ifs
    · exact pow_pos (hb i) _
    · exact pow_pos (ha i) _
  have hxp : 0 < ∏ i, x i := Finset.prod_pos (fun i _ => hx i)
  have hyp : 0 < ∏ i, y i := Finset.prod_pos (fun i _ => hy i)
  have hxlog : Real.log (∏ i, x i : ℕ) = ∑ i, Real.log (x i) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (hx i).ne'
  have hylog : Real.log (∏ i, y i : ℕ) = ∑ i, Real.log (y i) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (hy i).ne'
  have hterm (i : ι) : Real.log (x i) - Real.log (y i) =
      (c i : ℝ) * (Real.log (a i) - Real.log (b i)) := by
    by_cases hc : 0 ≤ c i
    · have hcR : (0 : ℝ) ≤ c i := by exact_mod_cast hc
      simp only [x, y, if_pos hc, Nat.cast_pow, Real.log_pow,
        Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hcR]
      ring
    · have hcR : (c i : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hc)
      simp only [x, y, if_neg hc, Nat.cast_pow, Real.log_pow,
        Nat.cast_natAbs, Int.cast_abs, abs_of_neg hcR]
      ring
  have heq : Real.log (∏ i, x i : ℕ) - Real.log (∏ i, y i : ℕ) =
      ∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i)) := by
    rw [hxlog, hylog, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hneq : (∏ i, x i) ≠ ∏ i, y i := by
    intro h
    apply hne
    rw [← heq, h, sub_self]
  have hxbound : Real.log (∏ i, x i : ℕ) ≤ ∑ i, |(c i : ℝ)| * A i := by
    rw [hxlog]
    apply Finset.sum_le_sum
    intro i _
    dsimp only [x]
    split_ifs with hc
    · simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs] using
        mul_le_mul_of_nonneg_left (hA i).1 (abs_nonneg (c i : ℝ))
    · simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs] using
        mul_le_mul_of_nonneg_left (hA i).2 (abs_nonneg (c i : ℝ))
  have hybound : Real.log (∏ i, y i : ℕ) ≤ ∑ i, |(c i : ℝ)| * A i := by
    rw [hylog]
    apply Finset.sum_le_sum
    intro i _
    dsimp only [y]
    split_ifs with hc
    · simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs] using
        mul_le_mul_of_nonneg_left (hA i).2 (abs_nonneg (c i : ℝ))
    · simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_natAbs, Int.cast_abs] using
        mul_le_mul_of_nonneg_left (hA i).1 (abs_nonneg (c i : ℝ))
  have hgap := neg_max_log_lt_log_abs_log_sub hxp hyp hneq
  rw [heq] at hgap
  exact (neg_le_neg (max_le hxbound hybound)).trans_lt hgap

/-- The exact rational Matveev inequality in the elementary
coefficient-height regime. No transcendence estimate is a premise. -/
theorem matveev_of_elementary_height_budget
    {ι : Type*} [Fintype ι] (a b : ι → ℕ) (c : ι → ℤ) (A : ι → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : ∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i)
    (hbudget : (∑ i, |(c i : ℝ)| * A i) ≤
      (2 : ℝ)^(6 * Fintype.card ι + 20) * (∏ i, A i) * (1 + Real.log B))
    (hne : (∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))) ≠ 0) :
    -((2 : ℝ)^(6 * Fintype.card ι + 20) * (∏ i, A i) * (1 + Real.log B)) <
      Real.log |∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))| :=
  (neg_le_neg hbudget).trans_lt
    (rational_log_form_elementary_lower_bound a b c A ha hb hA hne)

/-- A coefficient-only sufficient condition for the elementary regime
when all logarithmic height caps are at least one. The form may have
any number of terms and arbitrary cancellation. -/
theorem matveev_of_coefficient_budget
    {ι : Type*} [Fintype ι] (a b : ι → ℕ) (c : ι → ℤ) (A : ι → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : ∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i ∧ 1 ≤ A i)
    (hB : 0 ≤ B) (hc : ∀ i, |(c i : ℝ)| ≤ B)
    (hbudget : B * Fintype.card ι ≤
      (2 : ℝ)^(6 * Fintype.card ι + 20) * (1 + Real.log B))
    (hne : (∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))) ≠ 0) :
    -((2 : ℝ)^(6 * Fintype.card ι + 20) * (∏ i, A i) * (1 + Real.log B)) <
      Real.log |∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))| := by
  have hprod0 : 0 ≤ ∏ i, A i :=
    Finset.prod_nonneg (fun i _ => (by linarith [(hA i).2.2]))
  apply matveev_of_elementary_height_budget a b c A B ha hb
    (fun i => ⟨(hA i).1, (hA i).2.1⟩) _ hne
  calc
    (∑ i, |(c i : ℝ)| * A i) ≤ ∑ _i : ι, B * ∏ j, A j := by
      apply Finset.sum_le_sum
      intro i _
      have hi : A i ≤ ∏ j, A j :=
        term_le_prod_of_one_le Finset.univ A (fun j _ => (hA j).2.2) (Finset.mem_univ i)
      exact mul_le_mul (hc i) hi (by linarith [(hA i).2.2]) hB
    _ = (B * Fintype.card ι) * ∏ j, A j := by simp; ring
    _ ≤ ((2 : ℝ)^(6 * Fintype.card ι + 20) * (1 + Real.log B)) * ∏ j, A j :=
      mul_le_mul_of_nonneg_right hbudget hprod0
    _ = _ := by ring

private theorem sum_le_prod_of_two_le {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 2 ≤ x i) :
    (∑ i ∈ S, x i) ≤ ∏ i ∈ S, x i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha2 : 2 ≤ x a := hx a (Finset.mem_insert_self a S)
    have hS : ∀ i ∈ S, 2 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    by_cases hne : S.Nonempty
    · obtain ⟨i, hi⟩ := hne
      have hp2 : 2 ≤ ∏ j ∈ S, x j :=
        (hS i hi).trans (term_le_prod_of_one_le S x
          (fun j hj => (by linarith [hS j hj])) hi)
      have hsum := ih hS
      nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hp2)]
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp only [hS0, Finset.sum_empty, Finset.prod_empty, add_zero, mul_one]
      exact le_rfl

/-- The complete rational Matveev inequality is elementary whenever
the coefficient bound is at most `2^26`. This theorem has arbitrary
finite rank, the original `4/25` height floor, and permits cancellation.
It does not address unbounded coefficient size. -/
theorem matveev_of_coefficient_bound_le_two_pow_twenty_six
    {ι : Type*} [Fintype ι] (a b : ι → ℕ) (c : ι → ℤ) (A : ι → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : ∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i ∧ (4/25 : ℝ) ≤ A i)
    (hB : 1 ≤ B) (hc : ∀ i, |(c i : ℝ)| ≤ B) (hsmall : B ≤ (2 : ℝ)^26)
    (hne : (∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))) ≠ 0) :
    -((2 : ℝ)^(6 * Fintype.card ι + 20) * (∏ i, A i) * (1 + Real.log B)) <
      Real.log |∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))| := by
  apply matveev_of_elementary_height_budget a b c A B ha hb
    (fun i => ⟨(hA i).1, (hA i).2.1⟩) _ hne
  have hsumprod : 64 * (∑ i, A i) ≤ ∏ i, 64 * A i := by
    rw [Finset.mul_sum]
    exact sum_le_prod_of_two_le Finset.univ (fun i => 64 * A i)
      (fun i _ => by linarith [(hA i).2.2])
  have hsum : (∑ i, |(c i : ℝ)| * A i) ≤ (2 : ℝ)^26 * ∑ i, A i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      ((hc i).trans hsmall) (by linarith [(hA i).2.2]))
  have hprod0 : 0 ≤ ∏ i, 64 * A i := Finset.prod_nonneg
    (fun i _ => mul_nonneg (by norm_num) (by linarith [(hA i).2.2]))
  have hlog : 1 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB]
  calc
    (∑ i, |(c i : ℝ)| * A i) ≤ (2 : ℝ)^26 * ∑ i, A i := hsum
    _ = (2 : ℝ)^20 * (64 * ∑ i, A i) := by norm_num; ring
    _ ≤ (2 : ℝ)^20 * ∏ i, 64 * A i :=
      mul_le_mul_of_nonneg_left hsumprod (by norm_num)
    _ ≤ ((2 : ℝ)^20 * ∏ i, 64 * A i) * (1 + Real.log B) :=
      le_mul_of_one_le_right (mul_nonneg (by norm_num) hprod0) hlog
    _ = _ := by
      have hh := matveev_height_product_eq Finset.univ A
      simp only [Finset.card_univ] at hh
      rw [hh]

end Laguerre
