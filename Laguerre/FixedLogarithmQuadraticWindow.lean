import Laguerre.FixedLogarithmRealBlocks

/-!
# Primitivity in a near-quadratic logarithmic window

The seven-base nearby-node estimate gives
`L < K * max 1 (L / n)^2`, where `K = 64000 C (log n)^7`.
Above the unconditional square-root window, this forces `n^2 < K L`.
Consequently the fixed-eight logarithmic estimate excludes every
nontrivial root block when
`log s ≤ n^2 / (128000 C (log n)^7)`.

Irreducibility and the fixed-eight estimate are explicit hypotheses.
No simultaneous logarithmic estimate is used.
-/

noncomputable section
namespace Laguerre
open Finset Real Filter Asymptotics Polynomial MulAction
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The quadratic height term cannot coexist with the product budget
`K L ≤ n^2` above `sqrt n`, once `K < sqrt n`. -/
theorem quadratic_log_height_budget_contradiction {n L K : ℝ}
    (hn : 0 < n) (hsmall : K < Real.sqrt n)
    (hlo : Real.sqrt n < L) (hbudget : K * L ≤ n^2)
    (hineq : L < K * (max 1 (L / n))^2) : False := by
  have hL : 0 < L := (Real.sqrt_pos.mpr hn).trans hlo
  by_cases hLn : L ≤ n
  · rw [max_eq_left ((div_le_one hn).mpr hLn), one_pow, mul_one] at hineq
    linarith
  have hLn' : n < L := lt_of_not_ge hLn
  rw [max_eq_right ((one_le_div hn).mpr hLn'.le)] at hineq
  have hscaled := mul_lt_mul_of_pos_right hineq (sq_pos_of_pos hn)
  have he : K * (L / n)^2 * n^2 = (K * L) * L := by
    field_simp
  rw [he, mul_comm L] at hscaled
  have hreverse : n^2 < K * L := (mul_lt_mul_iff_left₀ hL).mp hscaled
  exact (not_lt_of_ge hbudget) hreverse

/-- The fixed-eight logarithmic estimate gives primitivity for
`log s ≤ n^2 / (128000 C (log n)^7)`, assuming irreducibility. -/
theorem exists_primitive_of_log_le_quadratic_window_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      Real.log (s : ℝ) ≤ (n : ℝ)^2 / (128000 * (C : ℝ) * (Real.log (n : ℝ))^7) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
  obtain ⟨Np, hp⟩ := exists_primitive_of_log_le_sqrt
  obtain ⟨Nw, hw⟩ := exists_nearbyBlockWitness
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 2
  have hslow := eventually_constant_log_pow_lt_sqrt
    (64000 * (C : ℝ)) (by positivity) 7
  have hsix := eventually_constant_log_pow_lt_sqrt 1 (by norm_num) 6
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      Irreducible (H n (s : ℚ)) →
      Real.log (s : ℝ) ≤ (n : ℝ)^2 / (128000 * (C : ℝ) * (Real.log (n : ℝ))^7) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
    filter_upwards [eventually_ge_atTop (max 3 (max Np Nw)), hlog, hslow, hsix]
      with n hn hu hslow hsix
    change 2 ≤ Real.log (n : ℝ) at hu
    intro s hs hf hupper
    have hn3 : 3 ≤ n := (le_max_left ..).trans hn
    have hnrest : max Np Nw ≤ n := (le_max_right ..).trans hn
    by_cases hsmall : Real.log (s : ℝ) ≤ Real.sqrt n
    · exact hp n s ((le_max_left ..).trans hnrest) hs hf hsmall
    have hlower : Real.sqrt n < Real.log (s : ℝ) := lt_of_not_ge hsmall
    by_contra hnot
    obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnot
    have hheight : (Real.log (n : ℝ))^6 ≤ Real.log s := by
      simpa only [one_mul] using (hsix.trans hlower).le
    obtain ⟨W⟩ := hw n s ((le_max_right ..).trans hnrest) hs hheight hf B
    have hu0 : 0 < Real.log (n : ℝ) := by linarith
    have hp : (Real.log (n : ℝ))^2 ≤ (Real.log (n : ℝ))^6 :=
      pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 6)
    have h2u : 2 * Real.log (n : ℝ) ≤ Real.log s := by nlinarith
    have hH : (1 : ℝ) ≤ 1000 * (Real.log (n : ℝ))^2 := by nlinarith
    have hpair := W.weightedPowerData.pair_parameter_log_inequality_of_eight
      hEight hn3 hs hH h2u
    have hineq : Real.log s < (64000 * (C : ℝ) * (Real.log (n : ℝ))^7) *
        (max 1 (Real.log s / (n : ℝ)))^2 := by
      convert hpair using 1
      ring
    have hden : 0 < 128000 * (C : ℝ) * (Real.log (n : ℝ))^7 := by positivity
    have hscaled := (le_div_iff₀ hden).mp hupper
    have hL0 : 0 ≤ Real.log (s : ℝ) := (Real.sqrt_nonneg _).trans hlower.le
    have hprod : 0 ≤ 64000 * (C : ℝ) * (Real.log (n : ℝ))^7 * Real.log (s : ℝ) :=
      by positivity
    have hbudget : (64000 * (C : ℝ) * (Real.log (n : ℝ))^7) * Real.log s ≤ (n : ℝ)^2 :=
      by nlinarith only [hscaled, hprod]
    exact quadratic_log_height_budget_contradiction
      (by exact_mod_cast (show 0 < n by omega)) hslow hlower hbudget hineq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  exact ⟨N, fun n s hn hs hf hupper => hN n hn s hs hf hupper⟩

/-- Alternating containment in the same near-quadratic window follows
from primitivity and the fixed-eight logarithmic estimate. -/
theorem exists_containsAlternating_of_log_le_quadratic_window_of_eight
    {C : ℕ} (hC : 0 < C) (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      Real.log (s : ℝ) ≤ (n : ℝ)^2 / (128000 * (C : ℝ) * (Real.log (n : ℝ))^7) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Np, hp⟩ := exists_primitive_of_log_le_quadratic_window_of_eight hC hEight
  obtain ⟨Na, ha⟩ := exists_primitive_containsAlternating_of_eight hC hEight
  refine ⟨max Np Na, ?_⟩
  intro n s hn hs hf hheight
  exact ha n s ((le_max_right ..).trans hn) hs hf
    (hp n s ((le_max_left ..).trans hn) hs hf hheight)

end Laguerre
