import Laguerre.NearbyLogHeights
import Laguerre.FixedRationalLogarithms

/-!
# Pairwise nearby logarithms and a fixed-rank estimate

Subtracting two of the nearby logarithmic forms cancels their common
reference node. The remaining expression has at most seven rational
bases: a cofactor ratio, two extracted roots, and at most four exceptional
primes. This gives a useful parameter inequality from the fixed-eight
logarithmic input, without using a simultaneous logarithmic estimate.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

/-- Two distinct nearby forms remain nonzero after subtraction, and
their difference satisfies the same short-interval bound. -/
theorem WeightedNearbyPowerData.pair_logForm_small {n s : ℕ} {H : ℝ}
    (W : WeightedNearbyPowerData n s H) (hs : 0 < s)
    {i j : Fin 8} (hij : i ≠ j) :
    0 < |W.logForm i - W.logForm j| ∧
      |W.logForm i - W.logForm j| ≤ (n : ℝ) / s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsum : (0 : ℝ) < (s : ℝ) + n := by positivity
  have hz0 (k : Fin 9) : (0 : ℝ) < W.node k := by
    exact_mod_cast hs.trans_le (W.node_lower k)
  have hlo (k : Fin 9) : Real.log (s : ℝ) ≤ Real.log (W.node k) :=
    Real.log_le_log hs0 (by exact_mod_cast W.node_lower k)
  have hhi (k : Fin 9) : Real.log (W.node k) ≤ Real.log ((s : ℝ) + n) :=
    Real.log_le_log (hz0 k) (by exact_mod_cast W.node_upper k)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsum hs0)
  rw [Real.log_div hsum.ne' hs0.ne'] at hlog
  have hratio : ((s : ℝ) + n) / (s : ℝ) - 1 = (n : ℝ) / s := by
    field_simp
    ring
  rw [hratio] at hlog
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr
    ((W.logForm_linearIndependent hs).injective.ne hij)), ?_⟩
  rw [abs_le]
  dsimp only [WeightedNearbyPowerData.logForm]
  constructor
  · linarith only [hlog, hlo i.succ, hhi j.succ]
  · linarith only [hlog, hhi i.succ, hlo j.succ]

/-- The fixed-eight input applied to a pair of nodes yields a quadratic
dependence on the extracted-root height. -/
theorem WeightedNearbyPowerData.pair_parameter_log_inequality_of_eight
    {n s C : ℕ} {H : ℝ} (W : WeightedNearbyPowerData n s H)
    (hEight : FixedEightRationalLogarithmEstimate C)
    (hn : 3 ≤ n) (hs : 0 < s) (hH : 1 ≤ H)
    (hL : 2 * Real.log n ≤ Real.log s) :
    Real.log s < 64 * (C : ℝ) * H * (Real.log n)^5 *
      (max 1 (Real.log s / (n : ℝ)))^2 := by
  let u := Real.log (n : ℝ)
  let L := Real.log (s : ℝ)
  let U := max 1 (L / (n : ℝ))
  let i : Fin 8 := 0
  let j : Fin 8 := 1
  let E := (W.primes i) ⊕ (W.primes j)
  let ι := Option (Option (Option E))
  let a : ι → ℕ
    | none => W.cofactor i
    | some none => W.root i
    | some (some none) => W.root j
    | some (some (some (.inl p))) => p.val
    | some (some (some (.inr p))) => p.val
  let b : ι → ℕ
    | none => W.cofactor j
    | some _ => 1
  let c : ι → ℤ
    | none => 1
    | some none => W.width i
    | some (some none) => -(W.width j : ℤ)
    | some (some (some (.inl p))) => W.exponent i p.val
    | some (some (some (.inr p))) => -(W.exponent j p.val : ℤ)
  let A : ι → ℝ
    | none => H
    | some none => 4 * U
    | some (some none) => 4 * U
    | some (some (some _)) => u
  have hu : 1 ≤ u := (nearby_log_height_domain hn hs hL).1
  have hu0 : 0 < u := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hU : 1 ≤ U := le_max_left _ _
  have hU0 : 0 ≤ U := by linarith
  have hcard : Fintype.card ι ≤ 8 := by
    simp only [ι, E, Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
    have := W.prime_count i
    have := W.prime_count j
    omega
  have ha (k : ι) : 0 < a k := by
    rcases k with _ | (_ | (_ | (p | p)))
    · exact W.cofactor_pos i
    · exact W.root_pos i
    · exact W.root_pos j
    · exact (W.primes_prime i p p.property).pos
    · exact (W.primes_prime j p p.property).pos
  have hb (k : ι) : 0 < b k := by
    rcases k with _ | k
    · exact W.cofactor_pos j
    · exact Nat.zero_lt_one
  have hA (k : ι) : Real.log (a k) ≤ A k ∧
      Real.log (b k) ≤ A k ∧ 1 ≤ A k := by
    rcases k with _ | (_ | (_ | (p | p)))
    · exact ⟨W.cofactor_height i, W.cofactor_height j, hH⟩
    · refine ⟨W.root_log_height hn hs hL i, ?_, ?_⟩
      · simpa only [b, A, Nat.cast_one, Real.log_one] using
          (show 0 ≤ 4 * U by positivity)
      · change 1 ≤ 4 * U
        linarith
    · refine ⟨W.root_log_height hn hs hL j, ?_, ?_⟩
      · simpa only [b, A, Nat.cast_one, Real.log_one] using
          (show 0 ≤ 4 * U by positivity)
      · change 1 ≤ 4 * U
        linarith
    · refine ⟨?_, ?_, hu⟩
      · exact Real.log_le_log (by exact_mod_cast (W.primes_prime i p p.property).pos)
          (by exact_mod_cast W.primes_small i p p.property)
      · simpa only [b, A, Nat.cast_one, Real.log_one] using hu0.le
    · refine ⟨?_, ?_, hu⟩
      · exact Real.log_le_log (by exact_mod_cast (W.primes_prime j p p.property).pos)
          (by exact_mod_cast W.primes_small j p p.property)
      · simpa only [b, A, Nat.cast_one, Real.log_one] using hu0.le
  have hc (k : ι) : |(c k : ℝ)| ≤ (n : ℝ) := by
    rcases k with _ | (_ | (_ | (p | p)))
    · simpa only [c, Int.cast_one, abs_one] using hn1
    · simpa only [c, Int.cast_natCast, Nat.abs_cast] using
        (show (W.width i : ℝ) ≤ n by exact_mod_cast W.width_upper i)
    · simpa only [c, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using
        (show (W.width j : ℝ) ≤ n by exact_mod_cast W.width_upper j)
    · simpa only [c, Int.cast_natCast, Nat.abs_cast] using
        (show (W.exponent i p : ℝ) ≤ n by exact_mod_cast W.exponent_le i p p.property)
    · simpa only [c, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using
        (show (W.exponent j p : ℝ) ≤ n by exact_mod_cast W.exponent_le j p p.property)
  have hsum : (∑ k : ι, (c k : ℝ) * (Real.log (a k) - Real.log (b k))) =
      W.logForm i - W.logForm j := by
    simp only [ι, E, Fintype.sum_option, Fintype.sum_sum_type, a, b, c,
      Int.cast_one, one_mul, Int.cast_natCast, Int.cast_neg, Nat.cast_one,
      Real.log_one, sub_zero, neg_mul, Finset.sum_neg_distrib]
    have hi := Finset.sum_coe_sort (W.primes i)
      (fun p => (W.exponent i p : ℝ) * Real.log p)
    have hj := Finset.sum_coe_sort (W.primes j)
      (fun p => (W.exponent j p : ℝ) * Real.log p)
    rw [hi, hj, W.logForm_eq i, W.logForm_eq j]
    ring
  have hprod : (∏ k : ι, A k) =
      H * (4 * U)^2 * u^((W.primes i).card + (W.primes j).card) := by
    simp [ι, E, Fintype.prod_option, A, pow_add]
    ring
  have hsmall := W.pair_logForm_small hs (show i ≠ j by decide)
  have hform := hEight ι a b c A (n : ℝ) hcard ha hb hA hn1 hc
    (by rw [hsum]; exact (abs_pos.mp hsmall.1))
  rw [hsum, hprod] at hform
  have hupper := Real.log_le_log hsmall.1 hsmall.2
  rw [Real.log_div hn0.ne' (by exact_mod_cast hs.ne')] at hupper
  change Real.log |W.logForm i - W.logForm j| ≤ u - L at hupper
  have hpow : u^((W.primes i).card + (W.primes j).card) ≤ u^4 :=
    pow_le_pow_right₀ hu (by have := W.prime_count i; have := W.prime_count j; omega)
  have hlog : 1 + Real.log (n : ℝ) ≤ 2 * u := by dsimp [u]; linarith
  have hbound : (C : ℝ) *
      (H * (4 * U)^2 * u^((W.primes i).card + (W.primes j).card)) *
        (1 + Real.log (n : ℝ)) ≤ 32 * (C : ℝ) * H * u^5 * U^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (C : ℝ) * (H * (4 * U)^2) by positivity)
    have h₂ := mul_le_mul h₁ hlog (by dsimp [u] at hu; linarith)
      (show 0 ≤ (C : ℝ) * (H * (4 * U)^2) * u^4 by positivity)
    calc
      _ = ((C : ℝ) * (H * (4 * U)^2) *
          u^((W.primes i).card + (W.primes j).card)) * (1 + Real.log (n : ℝ)) := by ring
      _ ≤ ((C : ℝ) * (H * (4 * U)^2) * u^4) * (2 * u) := h₂
      _ = _ := by ring
  change 2 * u ≤ L at hL
  change L < 64 * (C : ℝ) * H * u^5 * U^2
  linarith only [hform, hupper, hbound, hL]

end Laguerre
