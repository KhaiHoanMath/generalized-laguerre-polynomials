import Laguerre.Alternating

/-!
# The uniform theorem and its remaining mathematical hypotheses

The threshold below is an explicit expression in common thresholds for
the estimates. An unconditional proof would have to produce those
thresholds and prove the two records of estimates uniformly.
-/
namespace Laguerre

/-- The four arithmetic estimates used to finish Proposition 3.21. -/
structure IrreducibilityInputs (n s : ℕ) : Prop where
  small_parameter : (s : ℝ) < (n : ℝ)^(5/2 : ℝ) → Irreducible (H n (s : ℚ))
  height : ¬ Irreducible (H n (s : ℚ)) → Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ)
  tangent : (n : ℝ)^(5/2 : ℝ) ≤ s → ∀ d, SmallFactor n s d →
    (n : ℝ) / (16*(Real.log ((s : ℝ)+n) / Real.log n)) < d
  farey : (n : ℝ)^(5/2 : ℝ) ≤ s → ∀ d, SmallFactor n s d →
    d < 4800 ∨ ((n : ℝ)/4800)^(1/4 : ℝ) < Real.log ((s : ℝ)+n) / Real.log n

/-- The conditional assembly of Theorem 1.1, with all quantitative
and group-theoretic inputs exposed in the type. -/
theorem uniform_from_estimates (Nirr Ngal A : ℕ)
    (irr : ∀ n s : ℕ, Nirr ≤ n → 0 < s → IrreducibilityInputs n s)
    (gal : ∀ n s : ℕ, Ngal ≤ n → 0 < s → AlternatingInputs n s A) :
    UniformFrom (max (max Nirr (3^10000)) (max Ngal (galoisComparisonThreshold A))) := by
  apply uniformFrom_max
  · intro n s hn hs
    have hb : 3^10000 ≤ n := (le_max_right ..).trans hn
    have hb' : (3:ℝ)^10000 ≤ n := by exact_mod_cast hb
    have hn0 : 0 < n := (pow_pos (by decide : 0 < 3) _).trans_le hb
    have hlog3 : (1:ℝ) ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
    have hlog : 10000 ≤ Real.log (n:ℝ) := by
      have h := Real.log_le_log (by positivity) hb'
      rw [Real.log_pow] at h
      norm_num at h
      linarith
    have h := irr n s ((le_max_left ..).trans hn) hs
    exact irreducible_of_four_estimates n s hn0 hs hlog h.small_parameter h.height h.tangent h.farey
  · exact alternating_from_common_threshold A Ngal gal

end Laguerre
