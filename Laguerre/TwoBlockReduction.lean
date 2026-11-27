import Laguerre.AlternatingArithmeticReduction
import Laguerre.GaloisBlocks
import Laguerre.UniformIrreducibility

/-!
# Every remaining block has exactly two translates

The subpower obstruction, pair-block exclusion, and many-block height
estimate imply an actual structural conclusion before any quadratic-field
estimate is used: above the cubic range, every proper Galois block has
exactly two translates and its parameter satisfies `sqrt n < log s`.
The rational Matveev estimate is the only external input to this step.

In odd degree a two-block partition is impossible. Consequently uniform
primitivity in odd degree uses neither the imaginary quadratic interpolation
argument nor the simultaneous nearby-node estimate.
-/

namespace Laguerre
open Polynomial MulAction

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Above the cubic range, every remaining block has exactly two translates.
This isolates the final quadratic obstruction as an actual block system. -/
theorem exists_two_block_reduction_of_matveev (hMat : MatveevRationalEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      (n : ℝ)^3 / (10 * Real.log n) < s →
      ∀ B : RootBlock (H n (s : ℚ)),
        B.count = 2 ∧ Real.sqrt n < Real.log s := by
  obtain ⟨Nh, hh⟩ := exists_many_blocks_height_of_matveev hMat
  obtain ⟨Np, hp⟩ := exists_no_pair_block
  obtain ⟨Ns, hsub⟩ := exists_no_subpower_block
  refine ⟨max (max Nh Np) (max Ns (galoisComparisonThreshold blockHeightConstant)), ?_⟩
  intro n s hn hs hf hlarge B
  have hleft : max Nh Np ≤ n := (le_max_left ..).trans hn
  have hright : max Ns (galoisComparisonThreshold blockHeightConstant) ≤ n :=
    (le_max_right ..).trans hn
  have bounds := alternatingComparisons_of_threshold blockHeightConstant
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
The only external estimate is the rational Matveev theorem. -/
theorem exists_odd_degree_primitive_of_matveev (hMat : MatveevRationalEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  obtain ⟨Nt, ht⟩ := exists_two_block_reduction_of_matveev hMat
  obtain ⟨Nc, hc⟩ := exists_cubic_galois_primitive
  refine ⟨max Nt Nc, ?_⟩
  intro n s hn hodd hs hf
  by_cases hsmall : (s : ℝ) ≤ (n : ℝ)^3 / (10 * Real.log n)
  · exact hc n s ((le_max_right ..).trans hn) hs hsmall hf
  · by_contra hprim
    obtain ⟨B⟩ := rootBlock_of_not_primitive hf hprim
    have htwo := (ht n s ((le_max_left ..).trans hn) hs hf (lt_of_not_ge hsmall) B).1
    exact B.count_ne_two_of_odd_degree hf (by simpa only [natDegree_H] using hodd) htwo

/-- Uniform irreducibility and primitivity in odd degree, with Matveev as
the sole remaining mathematical input. No quadratic block bound or
simultaneous logarithmic-form estimate is assumed. -/
theorem odd_degree_irreducible_primitive_of_matveev (hMat : MatveevRationalEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
      Irreducible (H n (s : ℚ)) ∧
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  obtain ⟨Ni, hi⟩ := uniform_irreducible_of_matveev hMat.prime
  obtain ⟨Np, hp⟩ := exists_odd_degree_primitive_of_matveev hMat
  refine ⟨max Ni Np, ?_⟩
  intro n s hn hodd hs
  have hirr := hi n s ((le_max_left ..).trans hn) hs
  exact ⟨hirr, hp n s ((le_max_right ..).trans hn) hodd hs hirr⟩

end Laguerre
