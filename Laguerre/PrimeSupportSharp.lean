import Laguerre.UniformArithmeticPrimes
import Mathlib.Algebra.BigOperators.Intervals

/-!
# A coefficient-one bound for the prime support

The correction from `log p / p` to `log p / (p-1)` has an elementary
telescoping majorant. This gives a uniform additive constant without
enlarging the coefficient of the main logarithm.
-/

namespace Laguerre
open Finset Real

private noncomputable def correctionPotential (p : ℕ) : ℝ :=
  (Real.log p + 1) / ((p : ℝ) - 1)

private theorem correction_le_potential_sub {p : ℕ} (hp : 2 ≤ p) :
    Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      correctionPotential p - correctionPotential (p+1) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm : (0 : ℝ) < (p : ℝ)-1 := by linarith
  have hratio : 0 < ((p : ℝ)+1)/(p : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div (by positivity) hp0.ne'] at hlog
  have hid : ((p : ℝ)+1)/(p : ℝ)-1 = 1/(p : ℝ) := by field_simp; ring
  rw [hid] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hpm.le
  have hfrac : ((p : ℝ)-1) * (1/(p : ℝ)) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one hp0).mpr (by linarith)
  have hkey : ((p : ℝ)-1) * (Real.log ((p : ℝ)+1)-Real.log p) ≤ 1 := hm.trans hfrac
  dsimp [correctionPotential]
  push_cast
  rw [add_sub_cancel_right]
  have hid2 :
      (Real.log p + 1) / ((p : ℝ)-1) -
        (Real.log ((p : ℝ)+1)+1)/(p : ℝ) -
        Real.log p / ((p : ℝ)*((p : ℝ)-1)) =
      (1-((p : ℝ)-1)*(Real.log ((p : ℝ)+1)-Real.log p)) /
        ((p : ℝ)*((p : ℝ)-1)) := by
    field_simp
    ring
  have hn : 0 ≤ (1-((p : ℝ)-1)*(Real.log ((p : ℝ)+1)-Real.log p)) /
      ((p : ℝ)*((p : ℝ)-1)) := div_nonneg (by linarith) (mul_pos hp0 hpm).le
  rw [← hid2] at hn
  linarith

/-- The entire correction from reciprocal primes to reciprocal predecessors
is bounded by the absolute constant two, independently of the integer. -/
theorem primeSupport_log_correction_le_two (k : ℕ) :
    ∑ p ∈ k.primeFactors, Real.log p / ((p : ℝ)*((p : ℝ)-1)) ≤ 2 := by
  let F := correctionPotential
  have hsub : k.primeFactors ⊆ Ico 2 (k+2) := by
    intro p hp
    exact mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      by have := Nat.le_of_mem_primeFactors hp; omega⟩
  have hsum : (∑ p ∈ k.primeFactors, Real.log p / ((p : ℝ)*((p : ℝ)-1))) ≤
      ∑ p ∈ Ico 2 (k+2), Real.log p / ((p : ℝ)*((p : ℝ)-1)) := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
    exact div_nonneg (Real.log_nonneg (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  have hpoint := sum_le_sum (s := Ico 2 (k+2))
    (fun p hp => correction_le_potential_sub (mem_Ico.mp hp).1)
  have htel : (∑ p ∈ Ico 2 (k+2), (F p-F (p+1))) = F 2-F (k+2) := by
    simpa only [neg_sub_neg] using
      (sum_Ico_sub (fun p => -F p) (by omega : 2 ≤ k+2))
  change _ ≤ ∑ p ∈ Ico 2 (k+2), (F p-F (p+1)) at hpoint
  rw [htel] at hpoint
  have hF : 0 ≤ F (k+2) := by
    dsimp [F, correctionPotential]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlog : 0 ≤ Real.log (k+2 : ℕ) := Real.log_nonneg (by push_cast; linarith)
    exact div_nonneg (by linarith) (by push_cast; linarith)
  have hF2 : F 2 ≤ 2 := by
    dsimp [F, correctionPotential]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith

/-- A prime-support bound with coefficient exactly one on the logarithm. -/
theorem primeSupport_log_div_pred_le_sharp (k m : ℕ) (hm : 0 < m) :
    ∑ p ∈ k.primeFactors, Real.log p / ((p : ℝ)-1) ≤
      Real.log m + Real.log k / m + 2 := by
  have hid (p : ℕ) (hp : p ∈ k.primeFactors) :
      Real.log p / ((p : ℝ)-1) = Real.log p / p +
        Real.log p / ((p : ℝ)*((p : ℝ)-1)) := by
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [ne_of_gt (show (0 : ℝ) < p by linarith),
      ne_of_gt (show (0 : ℝ) < (p : ℝ)-1 by linarith)]
    ring
  simp_rw [sum_congr rfl hid, sum_add_distrib]
  linarith [primeSupport_log_div_prime_le k m hm, primeSupport_log_correction_le_two k]

/-- A convenient version in terms of a real upper bound for the logarithmic
height. Rounding that bound up costs at most two additional units. -/
theorem primeSupport_log_div_pred_le_log_height {k : ℕ} {X : ℝ}
    (hX : 1 ≤ X) (hk : Real.log k ≤ X) :
    ∑ p ∈ k.primeFactors, Real.log p / ((p : ℝ)-1) ≤ Real.log X+4 := by
  have hX0 : 0 < X := by linarith
  have hm : 0 < ⌈X⌉₊ := Nat.ceil_pos.mpr hX0
  have hm0 : (0 : ℝ) < ⌈X⌉₊ := by exact_mod_cast hm
  have hceil : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hceilupper : (⌈X⌉₊ : ℝ) ≤ 2*X := by
    have h := Nat.ceil_lt_add_one hX0.le
    linarith
  have hlogceil : Real.log (⌈X⌉₊ : ℝ) ≤ Real.log X+1 := by
    have h := Real.log_le_log hm0 hceilupper
    rw [Real.log_mul (by norm_num) hX0.ne'] at h
    have hlog2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hfrac : Real.log k/(⌈X⌉₊ : ℝ) ≤ 1 :=
    (div_le_one hm0).mpr (hk.trans hceil)
  have h := primeSupport_log_div_pred_le_sharp k ⌈X⌉₊ hm
  linarith

/-- Taking each prime divisor once costs at most the logarithm of the integer. -/
theorem primeSupport_log_sum_le (k : ℕ) :
    ∑ p ∈ k.primeFactors, Real.log p ≤ Real.log k := by
  rw [Real.log_nat_eq_sum_factorization]
  apply sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hval : 0 < k.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  exact le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hpr.one_le))
    (by exact_mod_cast hval)

/-- Split the prime support at `sqrt X`. The small primes contribute at
most `sqrt X`, while every remaining prime costs at least `log X / 2`. -/
theorem primeSupport_card_le_sqrt {k : ℕ} {X : ℝ} (hX : 1 < X)
    (hk : Real.log k ≤ X) :
    (k.primeFactors.card : ℝ) ≤ Real.sqrt X + 2*X/Real.log X := by
  classical
  let S := k.primeFactors
  let T := S.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt X)
  have hsmall : T.card ≤ ⌊Real.sqrt X⌋₊ := by
    have ht : T ⊆ Icc 1 ⌊Real.sqrt X⌋₊ := by
      intro p hp
      obtain ⟨hS, hp⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hS).one_le, Nat.le_floor hp⟩
    simpa using card_le_card ht
  have hsmall' : (T.card : ℝ) ≤ Real.sqrt X :=
    (show (T.card : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) by exact_mod_cast hsmall).trans
      (Nat.floor_le (Real.sqrt_nonneg X))
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hpoint (p : ℕ) (hp : p ∈ S) :
      Real.log X/2 ≤ Real.log p + (if (p : ℝ) ≤ Real.sqrt X then Real.log X/2 else 0) := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h : (p : ℝ) ≤ Real.sqrt X
    · rw [if_pos h]
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hpr.one_le)]
    · rw [if_neg h, add_zero]
      have hcmp := Real.log_le_log (Real.sqrt_pos.mpr (by linarith : 0 < X))
        (le_of_not_ge h)
      simpa only [Real.log_sqrt (by linarith : 0 ≤ X)] using hcmp
  have hsum := sum_le_sum (s := S) hpoint
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul] at hsum
  change (S.card : ℝ) * _ ≤ _ + (T.card : ℝ) * _ at hsum
  have hsupport := primeSupport_log_sum_le k
  change ∑ p ∈ S, _ ≤ _ at hsupport
  have hsmallmul := mul_le_mul_of_nonneg_right hsmall' (by linarith : 0 ≤ Real.log X/2)
  have hmul : (S.card : ℝ) * (Real.log X/2) ≤
      (Real.sqrt X+2*X/Real.log X)*(Real.log X/2) := by
    have hid : (Real.sqrt X+2*X/Real.log X)*(Real.log X/2) =
        Real.sqrt X*(Real.log X/2)+X := by field_simp
    rw [hid]
    linarith
  exact le_of_mul_le_mul_right hmul (by linarith : 0 < Real.log X/2)

end Laguerre
