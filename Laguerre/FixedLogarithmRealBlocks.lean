import Laguerre.NearbyPairLogarithms
import Laguerre.FixedLogarithmGalois
import Laguerre.SubexponentialArithmetic
import Laguerre.PolylogParameterComparison
import Laguerre.QuadraticHeight

/-!
# A larger primitive window and exclusion of real quadratic blocks

The seven-base nearby-node inequality is enough to exclude all nontrivial
blocks when `sqrt n < log s ≤ n sqrt n`. The lower parameter range is
already primitive unconditionally. A real quadratic block always has
`log s < 2 n log n`, so the same fixed-eight logarithmic input excludes
this entire branch without a simultaneous logarithmic theorem.

The fixed-eight estimate remains an explicit hypothesis throughout.
-/

noncomputable section
namespace Laguerre
open Finset Real Filter Asymptotics Polynomial MulAction
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Elementary absorption of the quadratic root-height term on the
window between `sqrt n` and `n sqrt n`. -/
theorem quadratic_log_height_window_contradiction {n L K : ℝ}
    (hn : 0 < n) (hK : 0 ≤ K) (hsmall : K < Real.sqrt n)
    (hlo : Real.sqrt n < L) (hhi : L ≤ n * Real.sqrt n)
    (hineq : L < K * (max 1 (L / n))^2) : False := by
  have hroot : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hL : 0 < L := hroot.trans hlo
  by_cases hLn : L ≤ n
  · rw [max_eq_left ((div_le_one hn).mpr hLn), one_pow, mul_one] at hineq
    linarith
  have hLn' : n < L := lt_of_not_ge hLn
  rw [max_eq_right ((one_le_div hn).mpr hLn'.le)] at hineq
  have hKroot : K * Real.sqrt n < n := by
    have h := mul_lt_mul_of_pos_right hsmall hroot
    nlinarith only [h, Real.sq_sqrt hn.le]
  have hbudget : K * L < n^2 := by
    calc
      K * L ≤ K * (n * Real.sqrt n) := mul_le_mul_of_nonneg_left hhi hK
      _ = n * (K * Real.sqrt n) := by ring
      _ < n * n := mul_lt_mul_of_pos_left hKroot hn
      _ = n^2 := by ring
  have hscaled := mul_lt_mul_of_pos_right hineq (sq_pos_of_pos hn)
  have he : K * (L / n)^2 * n^2 = (K * L) * L := by
    field_simp
  rw [he, mul_comm L] at hscaled
  have hreverse : n^2 < K * L := (mul_lt_mul_iff_left₀ hL).mp hscaled
  exact lt_asymm hbudget hreverse

/-- Every fixed coefficient times a fixed logarithmic power is
eventually smaller than the square root of the degree. -/
theorem eventually_constant_log_pow_lt_sqrt (K : ℝ) (hK : 0 < K) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * (Real.log (n : ℝ))^k < Real.sqrt n := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlittle : (fun x : ℝ => (Real.log x)^k) =o[atTop]
      (fun x : ℝ => x^(1/2 : ℝ)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1/2)
  have hslow := (hlittle.bound (show (0 : ℝ) < 1 / (2 * K) by positivity)).filter_mono hcast
  filter_upwards [hslow, eventually_ge_atTop (2 : ℕ)] with n hh hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  change ‖(Real.log (n : ℝ))^k‖ ≤ (1 / (2 * K)) * ‖(n : ℝ)^(1/2 : ℝ)‖ at hh
  rw [Real.norm_of_nonneg (pow_nonneg hu _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), ← Real.sqrt_eq_rpow] at hh
  have hm := mul_le_mul_of_nonneg_left hh hK.le
  have he : K * (1 / (2 * K) * Real.sqrt n) = Real.sqrt n / 2 := by
    field_simp
  rw [he] at hm
  linarith [Real.sqrt_pos.mpr hn0]

/-- The fixed-eight logarithmic input gives primitivity throughout the
window `log s ≤ n sqrt n`, conditional only on irreducibility. -/
theorem exists_primitive_of_log_le_degree_sqrt_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → Real.log (s : ℝ) ≤ (n : ℝ) * Real.sqrt n →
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
      Irreducible (H n (s : ℚ)) → Real.log (s : ℝ) ≤ (n : ℝ) * Real.sqrt n →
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
    have hu0 : 0 ≤ Real.log (n : ℝ) := by linarith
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
    exact quadratic_log_height_window_contradiction
      (by exact_mod_cast (show 0 < n by omega)) (by positivity) hslow hlower hupper hineq
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  exact ⟨N, fun n s hn hs hf hupper => hN n hn s hs hf hupper⟩

/-- Real quadratic blocks are excluded by a single fixed-rank
logarithmic estimate; no simultaneous logarithmic input is used. -/
theorem exists_no_real_quadratic_block_of_eight {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      ∀ _hf : Irreducible (H n (s : ℚ)), ∀ B : RootBlock (H n (s : ℚ)),
        B.count = 2 → ¬ B.HasRealEmbedding := by
  obtain ⟨Np, hp⟩ := exists_primitive_of_log_le_degree_sqrt_of_eight hC hEight
  obtain ⟨Ns, hslow⟩ := eventually_atTop.mp
    (eventually_constant_log_pow_lt_sqrt 2 (by norm_num) 1)
  refine ⟨max Np Ns, ?_⟩
  intro n s hn hs hf B hc hr
  have hreal := real_quadratic_block_height hs hf B hc hr
  have hcomp := mul_le_mul_of_nonneg_left
    (hslow n ((le_max_right ..).trans hn)).le (show (0 : ℝ) ≤ n by positivity)
  have hupper : Real.log (s : ℝ) ≤ (n : ℝ) * Real.sqrt n := by
    simp only [pow_one] at hcomp
    nlinarith only [hreal, hcomp]
  have hprim := hp n s ((le_max_left ..).trans hn) hs hf hupper
  rcases hprim.isTrivialBlock_of_isBlock B.isBlock with hsub | hall
  · exact B.not_subsingleton hsub
  · exact B.ne_univ hall

/-- In the same larger window, the primitive-action argument gives
alternating containment from the fixed-eight logarithmic input. -/
theorem exists_containsAlternating_of_log_le_degree_sqrt_of_eight
    {C : ℕ} (hC : 0 < C) (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) → Real.log (s : ℝ) ≤ (n : ℝ) * Real.sqrt n →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Np, hp⟩ := exists_primitive_of_log_le_degree_sqrt_of_eight hC hEight
  obtain ⟨Na, ha⟩ := exists_primitive_containsAlternating_of_eight hC hEight
  refine ⟨max Np Na, ?_⟩
  intro n s hn hs hf hheight
  exact ha n s ((le_max_right ..).trans hn) hs hf
    (hp n s ((le_max_left ..).trans hn) hs hf hheight)

end Laguerre
