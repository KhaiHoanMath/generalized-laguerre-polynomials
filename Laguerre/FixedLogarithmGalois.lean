import Laguerre.PrimitiveHeightWitness
import Laguerre.BlockHeight
import Laguerre.SmallPowerParameterArithmetic
import Laguerre.AlternatingArithmeticReduction
import Laguerre.GaloisBlocks

/-!
# Galois consequences of a fixed-eight logarithmic estimate

The group-theoretic height arguments only require a fixed number of rational
logarithms. These theorems expose that smaller input, allowing any positive
absolute coefficient. In particular their statements do not demand the
varying-rank prime estimate used for uniform irreducibility.

All logarithmic assumptions remain explicit. No external logarithmic-form
proof is imported by this module.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction Filter Real Asymptotics
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The primitive exceptional parameter has a uniform logarithmic
height cap, using only the fixed-eight estimate. No classification
of finite primitive groups is an input. -/
theorem exists_primitive_nonalternating_height_of_eight
    {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ¬ContainsAlternating (H n (s : ℚ)) →
      Real.log s ≤ ((blockHeightConstantFor C) : ℝ)*(Real.log n)^9 := by
  obtain ⟨Nw, hw⟩ := eventually_atTop.mp eventually_exists_primitiveHeightWitness
  refine ⟨max Nw (max (galoisComparisonThreshold (blockHeightConstantFor C)) 3), ?_⟩
  intro n s hn hs hf hprim hnot
  obtain ⟨W⟩ := hw n (by omega) s hs hf hprim hnot
  have hn3 : 3 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hu : 1 ≤ Real.log (n : ℝ) := by
    calc
      1 ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn3)
  have bounds := alternatingComparisons_of_threshold (blockHeightConstantFor C) (n := n) (by omega)
  exact W.parameter_log_bound_of_eight hC hEight hs hu
    (bounds.logarithmic_cap.trans_le (Real.sqrt_le_self_iff.mpr (Or.inr hn1)))

/-- Uniform alternating containment for primitive Laguerre actions,
with the fixed-eight estimate as the sole external input. -/
theorem exists_primitive_containsAlternating_of_eight
    {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨ε, hε, Na, ha⟩ := exists_small_power_parameter_arithmetic
  obtain ⟨Nh, hh⟩ := exists_primitive_nonalternating_height_of_eight hC hEight
  let K : ℝ := (blockHeightConstantFor C)
  have hK : 0 < K := by dsimp [K, blockHeightConstantFor]; positivity
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hslow : ∀ᶠ n : ℕ in atTop, K*(Real.log n)^9 ≤ (n : ℝ)^ε := by
    have h := hcast.eventually
      ((isLittleO_log_rpow_rpow_atTop (9 : ℝ) hε).bound (by positivity : 0 < 1/K))
    filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hln : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hln 9),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)] at hn
    calc
      K*(Real.log n)^9 ≤ K*((1/K)*(n : ℝ)^ε) :=
        mul_le_mul_of_nonneg_left hn hK.le
      _ = (n : ℝ)^ε := by field_simp
  obtain ⟨Nc, hc⟩ := eventually_atTop.mp hslow
  refine ⟨max Na (max Nh Nc), ?_⟩
  intro n s hn hs hf hprim
  by_contra hnot
  have hheight := hh n s (by omega) hs hf hprim hnot
  have hbound : Real.log s ≤ (n : ℝ)^ε := hheight.trans (hc n (by omega))
  exact hnot (ha n s (by omega) hs hbound).2

/-- Above the cubic range, every remaining block has exactly two translates.
This isolates the final quadratic obstruction as an actual block system. -/
theorem exists_two_block_reduction_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10 * Real.log n) < s →
      ∀ B : RootBlock (H n (s : ℚ)),
        B.count = 2 ∧ Real.sqrt n < Real.log s := by
  obtain ⟨Nh, hh⟩ := exists_many_blocks_height_of_eight hC hEight
  obtain ⟨Np, hp⟩ := exists_no_pair_block
  obtain ⟨Ns, hsub⟩ := exists_no_subpower_block
  refine ⟨max (max Nh Np) (max Ns (galoisComparisonThreshold (blockHeightConstantFor C))), ?_⟩
  intro n s hn hs hf hlarge B
  have hleft : max Nh Np ≤ n := (le_max_left ..).trans hn
  have hright : max Ns (galoisComparisonThreshold (blockHeightConstantFor C)) ≤ n :=
    (le_max_right ..).trans hn
  have bounds := alternatingComparisons_of_threshold (blockHeightConstantFor C)
    ((le_max_right ..).trans hright)
  have hns := bounds.cubic_large.trans hlarge
  have hheight : (n : ℝ)^(101/200 : ℝ) ≤
      Real.log ((s : ℝ)+n) / Real.log n :=
    le_of_not_gt (fun hsp => hsub n ((le_max_left ..).trans hright) s hlarge hsp hf ⟨B⟩)
  have hsum : (n : ℝ)^(101/200 : ℝ) * Real.log n ≤ Real.log ((s : ℝ)+n) :=
    (le_div_iff₀ bounds.log_pos).mp hheight
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hlog2 : Real.log ((s : ℝ)+n) ≤ Real.log 2 + Real.log s := by
    rw [← Real.log_mul (by norm_num) hs'.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hlow : Real.sqrt n < Real.log s := by linarith [bounds.subpower_lower]
  refine ⟨?_, hlow⟩
  have hcount := B.count_ge_two hf
  have hsize := B.size_ge_two
  have hpairs := hp n s ((le_max_right ..).trans hleft) hs hlarge hf B
  by_contra htwo
  have hab : B.size * B.count = n := by
    simpa only [natDegree_H] using B.size_mul_count hf
  have htriple : 3 * B.size ≤ n := by
    calc
      _ ≤ B.count * B.size := Nat.mul_le_mul_right _ (by omega)
      _ = n := (Nat.mul_comm _ _).trans hab
  exact (not_lt_of_ge ((hh n s ((le_max_left ..).trans hleft) hs hf B
    (by omega) htriple).trans bounds.logarithmic_cap.le)) hlow

/-- Irreducible odd-degree specializations are primitive for every positive
integral parameter, once the degree exceeds a single absolute threshold.
The only external estimate is the fixed-eight logarithmic bound. -/
theorem exists_odd_degree_primitive_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  obtain ⟨Nt, ht⟩ := exists_two_block_reduction_of_eight hC hEight
  obtain ⟨Nc, hc⟩ := exists_cubic_galois_primitive
  refine ⟨max Nt Nc, ?_⟩
  intro n s hn hodd hs hf
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3 / (10 * Real.log n)
  · exact hc n s ((le_max_right ..).trans hn) hs hsmall hf
  · by_contra hprim
    obtain ⟨B⟩ := rootBlock_of_not_primitive hf hprim
    have htwo := (ht n s ((le_max_left ..).trans hn) hs hf (lt_of_not_ge hsmall) B).1
    exact B.count_ne_two_of_odd_degree hf (by simpa only [natDegree_H] using hodd) htwo

/-- For irreducible specializations of odd degree, the fixed-eight
estimate alone implies alternating containment, uniformly in the parameter. -/
theorem exists_odd_degree_containsAlternating_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Np, hp⟩ := exists_odd_degree_primitive_of_eight hC hEight
  obtain ⟨Na, ha⟩ := exists_primitive_containsAlternating_of_eight hC hEight
  refine ⟨max Np Na, ?_⟩
  intro n s hn hodd hs hf
  exact ha n s (by omega) hs hf (hp n s (by omega) hodd hs hf)

end Laguerre
