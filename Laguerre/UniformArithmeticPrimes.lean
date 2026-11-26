import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Elementary bounds for the primes in a Padé factor

The first power of each prime in Legendre's factorial formula suffices
to control the truncated prime sum in the tangent argument. The estimates
below use no prime number theorem.
-/

namespace Laguerre
open Finset Real

private theorem log_primeFactors_le (k : ℕ) :
    ∑ p ∈ k.primeFactors, Real.log p ≤ Real.log k := by
  rw [Real.log_nat_eq_sum_factorization]
  apply sum_le_sum
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < k.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have h : (1 : ℝ) ≤ k.factorization p := by exact_mod_cast hpos
  exact le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hp'.one_le)) h

private theorem partial_log_factorization_le (k : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (k.factorization p : ℝ) * Real.log p ≤ Real.log k := by
  let t := fun p : ℕ => (k.factorization p : ℝ) * Real.log p
  have ht : ∀ p, 0 ≤ t p := by
    intro p
    cases p with
    | zero => simp [t]
    | succ j => exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast Nat.succ_pos j))
  calc
    _ ≤ ∑ p ∈ S ∪ k.primeFactors, t p := sum_le_sum_of_subset_of_nonneg subset_union_left
        (fun p _ _ => ht p)
    _ = _ := by
      rw [Real.log_nat_eq_sum_factorization]
      symm
      apply sum_subset subset_union_right
      intro p _ hp
      have hz : k.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]

/-- A finite elementary Mertens-type inequality on the prime support of an
integer. The remainder term is especially effective when the support is small. -/
theorem primeSupport_log_div_prime_le (k n : ℕ) (hn : 0 < n) :
    ∑ p ∈ k.primeFactors, Real.log p / p ≤ Real.log n + Real.log k / n := by
  have hpoint (p : ℕ) (hp : p.Prime) :
      (n : ℝ) * (Real.log p / p) ≤
      (n.factorial.factorization p : ℝ) * Real.log p + Real.log p := by
    have hval : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
      have hm : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
      simpa using single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hm
    have hdiv : n < (n / p + 1) * p := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)
    have hval' : n < (n.factorial.factorization p + 1) * p := lt_of_lt_of_le hdiv (Nat.mul_le_mul_right p (by omega))
    have hr : (n : ℝ) ≤ ((n.factorial.factorization p : ℝ) + 1) * (p:ℝ) := by exact_mod_cast hval'.le
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp').mpr hr)
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le))
    calc
      (n : ℝ) * (Real.log p / p) = ((n:ℝ) / p) * Real.log p := by ring
      _ ≤ _ := by linarith
  have hsum := sum_le_sum (s := k.primeFactors) (fun p hp => hpoint p (Nat.prime_of_mem_primeFactors hp))
  rw [← mul_sum, sum_add_distrib] at hsum
  have hfac : Real.log (n.factorial : ℝ) ≤ (n:ℝ) * Real.log n := by
    have h := Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
      (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
    rwa [Real.log_pow] at h
  have hh := partial_log_factorization_le n.factorial k.primeFactors
  have hk := log_primeFactors_le k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := (le_div_iff₀ hn').mpr (show
      (∑ p ∈ k.primeFactors, Real.log p / p) * n ≤ Real.log n * n + Real.log k by linarith)
  simpa [add_div,hn'.ne'] using this

/-- Bounding small primes trivially and all remaining terms by the preceding
factorial estimate yields the coefficient needed at the tangent scale. -/
theorem primeSupport_log_div_pred_le (k n : ℕ) (hn : 0 < n) :
    ∑ p ∈ k.primeFactors, Real.log p / ((p : ℝ)-1) ≤
      64 + 64/63 * (Real.log n + Real.log k / n) := by
  let S := k.primeFactors
  let T := S.filter (· < 64)
  have hsmall : T.card ≤ 64 := by
    have ht : T ⊆ range 64 := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card ht
  have hcount : ∑ p ∈ S, (if p < 64 then (1:ℝ) else 0) ≤ 64 := by
    simpa [T] using (show (T.card : ℝ) ≤ 64 by exact_mod_cast hsmall)
  have hpoint (p : ℕ) (hp : p ∈ S) :
      Real.log p / ((p : ℝ)-1) ≤ (if p < 64 then 1 else 0) + 64/63 * (Real.log p / p) := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    by_cases h : p < 64
    · rw [if_pos h]
      have hw := Real.log_le_sub_one_of_pos (show (0:ℝ) < p by linarith)
      have h₁ : Real.log p / ((p:ℝ)-1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith [div_nonneg hlog (show (0:ℝ) ≤ p by linarith)]
    · rw [if_neg h, zero_add]
      have h64 : (64:ℝ) ≤ p := by exact_mod_cast le_of_not_gt h
      have hcmp : (1:ℝ)/((p:ℝ)-1) ≤ (64/63) / p := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        linarith
      calc
        _ = Real.log p * (1 / ((p:ℝ)-1)) := by ring
        _ ≤ Real.log p * ((64/63) / p) := mul_le_mul_of_nonneg_left hcmp hlog
        _ = _ := by ring
  have hsum := sum_le_sum (s := S) hpoint
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hmain := primeSupport_log_div_prime_le k n hn
  change ∑ p ∈ S, _ ≤ _ at hmain ⊢
  linarith

/-- Under the height bound forced by a small-degree factor, the number of
primes in its constant term is at most one quarter of the ambient degree. -/
theorem primeSupport_card_le_quarter {k n : ℕ} (hn : 0 < n)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hk : Real.log k ≤ (n:ℝ)*Real.log n/16) :
    (k.primeFactors.card : ℝ) ≤ n/4 := by
  let S := k.primeFactors
  let T := S.filter (· ≤ n/8)
  have hsmall : T.card ≤ n/8 := by
    have ht : T ⊆ Icc 1 (n/8) := by
      intro p hp
      obtain ⟨hS,hp⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hS).one_le,hp⟩
    simpa using card_le_card ht
  have hsmall' : (T.card : ℝ) ≤ (n:ℝ)/8 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact_mod_cast (show T.card*8 ≤ n from (Nat.mul_le_mul_right 8 hsmall).trans (Nat.div_mul_le_self n 8))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlog8 : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]
  have hpoint (p : ℕ) (hp : p ∈ S) :
      Real.log n / 2 ≤ Real.log p + (if p ≤ n/8 then Real.log n / 2 else 0) := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h : p ≤ n/8
    · rw [if_pos h]
      linarith [Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hpr.one_le)]
    · rw [if_neg h, add_zero]
      have h' : n < p * 8 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 8)).mp (lt_of_not_ge h)
      have hw := Real.log_le_log hn' (show (n:ℝ) ≤ (p:ℝ)*8 by exact_mod_cast h'.le)
      rw [Real.log_mul (by exact_mod_cast hpr.ne_zero) (by norm_num)] at hw
      linarith
  have hsum := sum_le_sum (s := S) hpoint
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul] at hsum
  change (S.card:ℝ) * _ ≤ _ + (T.card:ℝ) * _ at hsum
  have hw := log_primeFactors_le k
  change ∑ p ∈ S, _ ≤ _ at hw
  have h := mul_le_mul_of_nonneg_right hsmall' (show 0 ≤ Real.log n / 2 by linarith)
  apply le_of_mul_le_mul_right (a := Real.log n / 2) _ (by linarith : 0 < Real.log n / 2)
  change (S.card : ℝ) * _ ≤ _
  linarith

end Laguerre
