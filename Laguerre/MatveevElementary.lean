import Laguerre.MatveevRational

/-!
# Elementary cases of the rational logarithmic estimate

The one-term case of the stated Matveev estimate follows from the gap
between distinct positive integers. This file proves that case, including
nonreduced rational representatives and arbitrary nonzero integer
coefficients. No transcendence estimate is assumed.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- The logarithmic gap between two positive integers exceeds the
reciprocal of the larger integer. -/
theorem one_div_lt_log_nat_sub {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    1 / (b : ℝ) < Real.log b - Real.log a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hstep : (1 : ℝ) ≤ (b : ℝ) - a := by
    have h : a + 1 ≤ b := hab
    exact_mod_cast (show (1 : ℤ) ≤ (b : ℤ) - a by omega)
  have hlog := Real.log_lt_sub_one_of_pos (div_pos ha' hb')
    (ne_of_lt ((div_lt_one hb').mpr hab'))
  rw [Real.log_div ha'.ne' hb'.ne'] at hlog
  have hgap : 1 / (b : ℝ) ≤ 1 - (a : ℝ) / b := by
    apply (div_le_iff₀ hb').mpr
    have heq : (1 - (a : ℝ) / b) * b = (b : ℝ) - a := by
      field_simp
    rw [heq]
    exact hstep
  linarith

/-- A sharp elementary lower bound for the logarithm of the absolute
logarithmic difference. Coprimality is unnecessary. -/
theorem neg_max_log_lt_log_abs_log_sub {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    -max (Real.log a) (Real.log b) <
      Real.log |Real.log a - Real.log b| := by
  have ordered {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
      -max (Real.log x) (Real.log y) <
        Real.log |Real.log x - Real.log y| := by
    have hy : (0 : ℝ) < y := by exact_mod_cast hx.trans hxy
    have hlogxy : Real.log x < Real.log y :=
      Real.log_lt_log (by exact_mod_cast hx) (by exact_mod_cast hxy)
    have h := Real.log_lt_log (one_div_pos.mpr hy) (one_div_lt_log_nat_sub hx hxy)
    rw [Real.log_div one_ne_zero hy.ne', Real.log_one, zero_sub] at h
    rw [max_eq_right hlogxy.le, abs_of_neg (sub_neg.mpr hlogxy)]
    simpa only [neg_sub] using h
  rcases lt_or_gt_of_ne hab with h | h
  · exact ordered ha h
  · simpa only [max_comm, abs_sub_comm] using ordered hb h

/-- Multiplying by a nonzero integer cannot make a rational logarithm
smaller. This gives the elementary one-term lower bound. -/
theorem neg_height_lt_log_abs_int_mul_log_sub {a b : ℕ} {c : ℤ} {A : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hA : Real.log a ≤ A ∧ Real.log b ≤ A)
    (hne : (c : ℝ) * (Real.log a - Real.log b) ≠ 0) :
    -A < Real.log |(c : ℝ) * (Real.log a - Real.log b)| := by
  have hc : c ≠ 0 := by intro h; simp [h] at hne
  have hab : a ≠ b := by intro h; simp [h] at hne
  have hdiff : Real.log a - Real.log b ≠ 0 := (mul_ne_zero_iff.mp hne).2
  have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  have hbound : |Real.log a - Real.log b| ≤
      |(c : ℝ) * (Real.log a - Real.log b)| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) hc1
  exact (neg_le_neg (max_le hA.1 hA.2)).trans_lt
    ((neg_max_log_lt_log_abs_log_sub ha hb hab).trans_le
      (Real.log_le_log (abs_pos.mpr hdiff) hbound))

/-- The one-term Matveev inequality, with exactly the normalization used
by `MatveevRationalEstimate`, is unconditional. -/
theorem matveev_one_term {a b : ℕ} {c : ℤ} {A B : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hA : Real.log a ≤ A ∧ Real.log b ≤ A ∧ (4 / 25 : ℝ) ≤ A)
    (hB : 1 ≤ B)
    (hne : (c : ℝ) * (Real.log a - Real.log b) ≠ 0) :
    -((2 : ℝ)^26 * A * (1 + Real.log B)) <
      Real.log |(c : ℝ) * (Real.log a - Real.log b)| := by
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have hA0 : 0 ≤ A := by linarith [hA.2.2]
  have hbound : A ≤ (2 : ℝ)^26 * A * (1 + Real.log B) := by
    nlinarith [mul_nonneg hA0 hlog]
  exact (neg_le_neg hbound).trans_lt
    (neg_height_lt_log_abs_int_mul_log_sub ha hb ⟨hA.1, hA.2.1⟩ hne)

/-- Writing the exponential rank factor inside the height product makes
the effect of adjoining unused terms explicit. -/
theorem matveev_height_product_eq {ι : Type*} (S : Finset ι) (A : ι → ℝ) :
    (2 : ℝ)^(6 * S.card + 20) * (∏ i ∈ S, A i) =
      (2 : ℝ)^20 * ∏ i ∈ S, 64 * A i := by
  rw [prod_mul_distrib, prod_const, pow_add, pow_mul]
  norm_num
  ring

/-- The height floor in Matveev's theorem makes its whole budget
monotone under insertion of zero coefficients or unit bases. -/
theorem matveev_height_product_mono {ι : Type*} {S T : Finset ι}
    (hST : S ⊆ T) (A : ι → ℝ) (hA : ∀ i ∈ T, (4 / 25 : ℝ) ≤ A i) :
    (2 : ℝ)^(6 * S.card + 20) * (∏ i ∈ S, A i) ≤
      (2 : ℝ)^(6 * T.card + 20) * (∏ i ∈ T, A i) := by
  rw [matveev_height_product_eq, matveev_height_product_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prod_le_prod_of_subset_of_one_le hST
    (fun i hi => by linarith [hA i (hST hi)])
    (fun i hi _ => by linarith [hA i hi])

/-- An arbitrary finite family with at most one nonzero summand satisfies
the full rational Matveev bound without any transcendence input. -/
theorem matveev_of_single_support {ι : Type} [Fintype ι]
    (a b : ι → ℕ) (c : ι → ℤ) (A : ι → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : ∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i ∧ (4 / 25 : ℝ) ≤ A i)
    (hB : 1 ≤ B) (i₀ : ι)
    (hsupp : ∀ i, i ≠ i₀ → (c i : ℝ) * (Real.log (a i) - Real.log (b i)) = 0)
    (hne : (∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))) ≠ 0) :
    -((2 : ℝ)^(6 * Fintype.card ι + 20) * (∏ i, A i) * (1 + Real.log B)) <
      Real.log |∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))| := by
  have hsum : (∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))) =
      (c i₀ : ℝ) * (Real.log (a i₀) - Real.log (b i₀)) := by
    apply sum_eq_single i₀
    · intro i _ hi
      exact hsupp i hi
    · simp
  have hmono := matveev_height_product_mono
    (show ({i₀} : Finset ι) ⊆ univ by simp) A (fun i _ => (hA i).2.2)
  simp only [card_singleton, mul_one, prod_singleton, card_univ] at hmono
  have hbound := mul_le_mul_of_nonneg_right hmono
    (show 0 ≤ 1 + Real.log B by linarith [Real.log_nonneg hB])
  rw [hsum] at hne ⊢
  exact (neg_le_neg hbound).trans_lt (matveev_one_term (ha i₀) (hb i₀) (hA i₀) hB hne)

/-- Cancellation is the essential issue in the logarithmic estimate:
the full bound already holds for a form whose absolute value is the sum
of the absolute values of its terms. -/
theorem matveev_of_no_cancellation {ι : Type} [Fintype ι]
    (a b : ι → ℕ) (c : ι → ℤ) (A : ι → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : ∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i ∧ (4 / 25 : ℝ) ≤ A i)
    (hB : 1 ≤ B)
    (hc : |∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))| =
      ∑ i, |(c i : ℝ) * (Real.log (a i) - Real.log (b i))|)
    (hne : (∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))) ≠ 0) :
    -((2 : ℝ)^(6 * Fintype.card ι + 20) * (∏ i, A i) * (1 + Real.log B)) <
      Real.log |∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))| := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hmono := matveev_height_product_mono
    (show ({i} : Finset ι) ⊆ univ by simp) A (fun i _ => (hA i).2.2)
  simp only [card_singleton, mul_one, prod_singleton, card_univ] at hmono
  have hbound := mul_le_mul_of_nonneg_right hmono
    (show 0 ≤ 1 + Real.log B by linarith [Real.log_nonneg hB])
  have hterm : |(c i : ℝ) * (Real.log (a i) - Real.log (b i))| ≤
      |∑ j, (c j : ℝ) * (Real.log (a j) - Real.log (b j))| := by
    rw [hc]
    exact single_le_sum
      (fun j _ => abs_nonneg ((c j : ℝ) * (Real.log (a j) - Real.log (b j)))) (mem_univ i)
  exact ((neg_le_neg hbound).trans_lt (matveev_one_term (ha i) (hb i) (hA i) hB hi)).trans_le
    (Real.log_le_log (abs_pos.mpr hi) hterm)

end Laguerre
