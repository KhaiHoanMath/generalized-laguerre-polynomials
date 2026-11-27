import Laguerre.UniformIrreducibility
import Laguerre.PrimitiveClassificationReduction
import Laguerre.BlockSubpowerLarge
import Laguerre.Alternating
import Laguerre.PadeTable

/-!
# Arithmetic in a subexponential parameter range

The tangent and Farey estimates already exclude a reducible specialization
when `log s < n^(1/8)`. Here that parameter inequality is supplied directly,
so no logarithmic-form estimate is needed. The subpower block obstruction
also proves primitivity in this range. Both conclusions concern the actual
polynomial and its action on the complex roots.

Alternating containment is exported separately with the universal
Burness--Guralnick classification as an explicit hypothesis. These are
partial parameter ranges; no arbitrary-parameter theorem or effective
numerical degree cutoff is asserted here.
-/

namespace Laguerre
open Polynomial MulAction

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Unconditional irreducibility whenever the logarithm of the positive
integral parameter is less than `n^(1/8)`, uniformly in sufficiently large
degree. The height inequality is a range condition, not an external estimate. -/
theorem exists_subexponential_parameter_irreducible :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ) →
      Irreducible (H n (s : ℚ)) := by
  obtain ⟨Nsmall, hsmall⟩ := exists_small_parameter_irreducible
  refine ⟨max Nsmall (3^10000), ?_⟩
  intro n s hn hs hheight
  obtain ⟨hn0, hu⟩ := log_degree_of_exp_threshold ((le_max_right ..).trans hn)
  exact irreducible_from_two_estimates n s hn0 hs hu
    (hsmall n s ((le_max_left ..).trans hn) hs) (fun _ => hheight)

/-- Every sufficiently large irreducible specialization with
`log s ≤ sqrt n` is primitive. The conclusion uses the cubic prime cycle
or the full subpower block obstruction, with no logarithmic-form input. -/
theorem exists_primitive_of_log_le_sqrt :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → Real.log (s : ℝ) ≤ Real.sqrt n →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  obtain ⟨Nc, hc⟩ := exists_cubic_galois_primitive
  obtain ⟨Ns, hsub⟩ := exists_no_subpower_block
  refine ⟨max Nc (max Ns (galoisComparisonThreshold 0)), ?_⟩
  intro n s hn hs hf hupper
  have hrest : max Ns (galoisComparisonThreshold 0) ≤ n :=
    (le_max_right ..).trans hn
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3 / (10*Real.log n)
  · exact hc n s ((le_max_left ..).trans hn) hs hsmall hf
  have hlarge := lt_of_not_ge hsmall
  have bounds := alternatingComparisons_of_threshold 0
    ((le_max_right ..).trans hrest)
  have hns := bounds.cubic_large.trans hlarge
  by_contra hnot
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnot
  have hheight : (n : ℝ)^(101/200 : ℝ) ≤
      Real.log ((s : ℝ)+n) / Real.log n :=
    le_of_not_gt (fun hsp => hsub n ((le_max_left ..).trans hrest) s hlarge hsp hf ⟨B⟩)
  have hsum : (n : ℝ)^(101/200 : ℝ)*Real.log n ≤ Real.log ((s : ℝ)+n) :=
    (le_div_iff₀ bounds.log_pos).mp hheight
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hlog2 : Real.log ((s : ℝ)+n) ≤ Real.log 2+Real.log s := by
    rw [← Real.log_mul (by norm_num) hs'.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  linarith [bounds.subpower_lower]

/-- Unconditional irreducibility and actual Galois primitivity in the
subexponential range `log s < n^(1/8)`. -/
theorem exists_subexponential_parameter_irreducible_primitive :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ) →
      Irreducible (H n (s : ℚ)) ∧
        IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  obtain ⟨Ni, hi⟩ := exists_subexponential_parameter_irreducible
  obtain ⟨Np, hp⟩ := exists_primitive_of_log_le_sqrt
  refine ⟨max 1 (max Ni Np), ?_⟩
  intro n s hn hs hheight
  have hrest : max Ni Np ≤ n := (le_max_right ..).trans hn
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast ((le_max_left 1 (max Ni Np)).trans hn)
  have hroot : (n : ℝ)^(1/8 : ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hirr := hi n s ((le_max_left ..).trans hrest) hs hheight
  exact ⟨hirr, hp n s ((le_max_right ..).trans hrest) hs hirr (hheight.le.trans hroot)⟩

/-- In the same subexponential parameter range, alternating containment
needs only the universal finite primitive-group classification. Matveev,
weighted powers, and the imaginary quadratic height bound are not inputs. -/
theorem exists_subexponential_parameter_arithmetic_of_classification
    (hBG : BurnessGuralnickClassification) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ) →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ni, hi⟩ := exists_subexponential_parameter_irreducible_primitive
  obtain ⟨Ng, hg⟩ := exists_primitive_containsAlternating_of_classification hBG
  refine ⟨max Ni Ng, ?_⟩
  intro n s hn hs hheight
  obtain ⟨hirr, hprim⟩ := hi n s ((le_max_left ..).trans hn) hs hheight
  exact ⟨hirr, hg n s ((le_max_right ..).trans hn) hs hirr hprim⟩

/-- Unconditional irreducibility of both actual normalized Padé
polynomials in their corresponding subexponential parameter ranges. -/
theorem padeTable_subexponential_irreducible :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Real.log ((b : ℝ)+1) < (a : ℝ)^(1/8 : ℝ) →
        Irreducible (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Real.log ((a : ℝ)+1) < (b : ℝ)^(1/8 : ℝ) →
        Irreducible (padeDenominator a b)) := by
  obtain ⟨N, hN⟩ := exists_subexponential_parameter_irreducible
  refine ⟨N, ?_, ?_⟩
  · intro a b ha hb
    have hi := hN a (b+1) ha (Nat.succ_pos b)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hb)
    have hi' : Irreducible (H a ((b : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hi
    exact irreducible_C_mul_of_ne_zero (by positivity) hi'
  · intro a b hb ha
    have hi := hN b (a+1) hb (Nat.succ_pos a)
      (by simpa only [Nat.cast_add, Nat.cast_one] using ha)
    have hi' : Irreducible (H b ((a : ℚ)+1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hi
    exact irreducible_C_mul_of_ne_zero (by positivity) (irreducible_comp_neg_X hi')

end Laguerre
