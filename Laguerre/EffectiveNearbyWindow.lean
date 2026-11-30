import Laguerre.EffectiveLogThresholds
import Laguerre.WeakIntegralLogarithms

/-!
# An explicit elementary cutoff for the weak nearby-node window

The natural coefficient and exponent of the simultaneous estimate give a
computable degree threshold excluding weighted nearby data throughout
`n ≤ log s ≤ n^7`. The existential Galois wrapper in this module uses
three structural thresholds. The fully effective assembly in
`EffectiveTheoremOneOne` supplies numerical bounds for these steps.
-/

namespace Laguerre
open Polynomial MulAction
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

namespace EffectiveCutoff

def weakNearbyLogExponent (E : ℕ) : ℕ := (E + 1) * 8

def weakNearbyWeightedCoefficient (C E : ℕ) : ℕ :=
  512 * (C + 1) ^ 8 * 16 ^ 8 * 2000 ^ weakNearbyLogExponent E

def weakNearbyWindowCoefficient (C E : ℕ) : ℕ :=
  weakNearbyWeightedCoefficient C E * 1000 ^ 8 * 8 ^ weakNearbyLogExponent E

def weakNearbyWindowPower (E : ℕ) : ℕ := 32 + weakNearbyLogExponent E

/-- The complete elementary window cutoff, with no eventuality or chosen
constant in its definition. -/
def weakNearbyWindowThreshold (C E : ℕ) : ℕ :=
  max (3 ^ 11)
    (max (logPowerThreshold 1 6 1)
      (logPowerThreshold (weakNearbyWindowCoefficient C E) (weakNearbyWindowPower E) 1))

/-- Every inequality needed by the elementary window contradiction holds
at the displayed natural threshold. -/
theorem weakNearbyWindowThreshold_bounds (C E n : ℕ)
    (hn : weakNearbyWindowThreshold C E ≤ n) :
    3 ≤ n ∧ 10 ≤ Real.log (n : ℝ) ∧ (Real.log (n : ℝ)) ^ 6 ≤ n ∧
      (weakNearbyWindowCoefficient C E : ℝ) *
        (Real.log (n : ℝ)) ^ weakNearbyWindowPower E < n := by
  have hbase : 3 ^ 11 ≤ n := (le_max_left _ _).trans hn
  have hlog6 : logPowerThreshold 1 6 1 ≤ n :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
  have hlogP : logPowerThreshold (weakNearbyWindowCoefficient C E)
      (weakNearbyWindowPower E) 1 ≤ n :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
  have hn3 : 3 ≤ n := (by norm_num : 3 ≤ (3 : ℕ) ^ 11).trans hbase
  have hbaseR : (3 : ℝ) ^ 11 ≤ n := by exact_mod_cast hbase
  have hlog3 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hu10 : (10 : ℝ) ≤ Real.log (n : ℝ) := by
    calc
      _ ≤ 11 * Real.log 3 := by linarith
      _ = Real.log ((3 : ℝ) ^ 11) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hbaseR
  have hu6 : (Real.log (n : ℝ)) ^ 6 ≤ n := by
    have h := constant_log_pow_lt_rpow_of_threshold 1 6 1 n (by norm_num) hlog6
    simpa only [Nat.cast_one, one_mul, one_div_one, Real.rpow_one] using h.le
  have hsmall : (weakNearbyWindowCoefficient C E : ℝ) *
      (Real.log (n : ℝ)) ^ weakNearbyWindowPower E < n := by
    have h := constant_log_pow_lt_rpow_of_threshold
      (weakNearbyWindowCoefficient C E) (weakNearbyWindowPower E) 1 n (by norm_num) hlogP
    simpa only [Nat.cast_one, one_div_one, Real.rpow_one] using h
  exact ⟨hn3, hu10, hu6, hsmall⟩

/-- One explicit logarithmic comparison also pays for every elementary
condition in the Baker–Wüstholz counterexample window. -/
def bakerWustholzWindowThreshold : ℕ :=
  max 3 (logPowerThreshold (128000 * 2 ^ 128) 7 1)

theorem bakerWustholzWindowThreshold_bounds (n : ℕ)
    (hn : bakerWustholzWindowThreshold ≤ n) :
    3 ≤ n ∧ (Real.log (n : ℝ)) ^ 6 ≤ n ∧
      (n : ℝ) ≤ (n : ℝ) ^ 2 / (128000 * (2 : ℝ) ^ 128 * (Real.log n) ^ 7) ∧
      1000 * (n : ℝ) ^ 6 * Real.log n ≤ (n : ℝ) ^ 7 := by
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnlog : logPowerThreshold (128000 * 2 ^ 128) 7 1 ≤ n :=
    (le_max_right _ _).trans hn
  let D : ℝ := 128000 * (2 : ℝ) ^ 128
  have hD : (1000 : ℝ) ≤ D := by norm_num [D]
  have hD0 : 0 < D := by linarith
  have hlog3 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  have hu : (1 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hu0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hup : 0 < Real.log (n : ℝ) := by linarith
  have hmain : D * (Real.log (n : ℝ)) ^ 7 ≤ n := by
    have h := constant_log_pow_lt_rpow_of_threshold
      (128000 * 2 ^ 128) 7 1 n (by norm_num) hnlog
    simpa only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, one_div_one, Real.rpow_one] using h.le
  have hpow1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hu (by norm_num : 1 ≤ 7)
  have hpow6 : (Real.log (n : ℝ)) ^ 6 ≤ (Real.log (n : ℝ)) ^ 7 :=
    pow_le_pow_right₀ hu (by norm_num : 6 ≤ 7)
  have hsmall : 1000 * Real.log (n : ℝ) ≤ n :=
    (mul_le_mul hD hpow1 hu0 hD0.le).trans hmain
  refine ⟨hn3, ?_, ?_, ?_⟩
  · exact (hpow6.trans (le_mul_of_one_le_left (pow_nonneg hu0 _)
      (show 1 ≤ D by linarith))).trans hmain
  · change (n : ℝ) ≤ (n : ℝ) ^ 2 / (D * (Real.log n) ^ 7)
    apply (le_div_iff₀ (show 0 < D * (Real.log (n : ℝ)) ^ 7 by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hmain hn0]
  · calc
      _ = (n : ℝ) ^ 6 * (1000 * Real.log n) := by ring
      _ ≤ (n : ℝ) ^ 6 * n := mul_le_mul_of_nonneg_left hsmall (pow_nonneg hn0 _)
      _ = _ := by ring

end EffectiveCutoff

/-- The weak nearby window is excluded at an explicit natural threshold.
Only the stated logarithm estimate is an analytic premise. -/
theorem no_weighted_nearby_of_weak_nat {C E : ℕ} (hC : 0 < C)
    (hSL : WeakIntegralEightLogarithmEstimate (C : ℝ) E)
    {n s : ℕ} (hn : EffectiveCutoff.weakNearbyWindowThreshold C E ≤ n)
    (hs : 0 < s) (hlo : (n : ℝ) ≤ Real.log s)
    (hhi : Real.log s ≤ (n : ℝ) ^ 7)
    (W : WeightedNearbyPowerData n s (1000 * (Real.log n) ^ 2)) : False := by
  obtain ⟨hn3, hu10, hu6, hsmall⟩ := EffectiveCutoff.weakNearbyWindowThreshold_bounds C E n hn
  let m := EffectiveCutoff.weakNearbyLogExponent E
  let J : ℝ := EffectiveCutoff.weakNearbyWeightedCoefficient C E
  let K : ℝ := EffectiveCutoff.weakNearbyWindowCoefficient C E
  let P := EffectiveCutoff.weakNearbyWindowPower E
  let u : ℝ := Real.log (n : ℝ)
  let L : ℝ := Real.log (s : ℝ)
  change 10 ≤ u at hu10
  change u ^ 6 ≤ (n : ℝ) at hu6
  change K * u ^ P < (n : ℝ) at hsmall
  change (n : ℝ) ≤ L at hlo
  change L ≤ (n : ℝ) ^ 7 at hhi
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hJ : 0 < J := by
    dsimp only [J, EffectiveCutoff.weakNearbyWeightedCoefficient]
    positivity
  have hK : 0 < K := by
    dsimp only [K, EffectiveCutoff.weakNearbyWindowCoefficient,
      EffectiveCutoff.weakNearbyWeightedCoefficient]
    positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hu : 0 < u := by linarith
  have hL : 0 < L := hn0.trans_le hlo
  have hu2 : (100 : ℝ) ≤ u ^ 2 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hu10 2
    norm_num at hh
    exact hh
  have hu4 : (1000 : ℝ) ≤ u ^ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hu10 4
    norm_num at hh
    linarith
  have hH2 : (2 : ℝ) ≤ 1000 * u ^ 2 := by linarith
  have hH6 : 1000 * u ^ 2 ≤ u ^ 6 := by
    calc
      _ ≤ u ^ 4 * u ^ 2 := mul_le_mul_of_nonneg_right hu4 (sq_nonneg u)
      _ = _ := by ring
  have hHL : 1000 * u ^ 2 ≤ L := hH6.trans (hu6.trans hlo)
  have hL2 : (2 : ℝ) ≤ L := hH2.trans hHL
  have h2u : 2 * u ≤ L := by
    have hh : 0 ≤ u * (u - 1) := mul_nonneg hu.le (by linarith)
    nlinarith only [hh, hu10, hHL]
  have hraw : L ^ 7 ≤ J * (1000 * u ^ 2) ^ 8 * u ^ 16 *
      (max 1 (L / (n : ℝ))) ^ 8 * (Real.log ((n : ℝ) * L)) ^ m := by
    simpa only [J, m, u, L, EffectiveCutoff.weakNearbyWeightedCoefficient,
      EffectiveCutoff.weakNearbyLogExponent, Nat.cast_mul, Nat.cast_add,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      weak_weighted_nearby_power_inequality hC0 hSL hn3 hs h2u hH2 hHL W
  have hlogL := Real.log_le_log hL hhi
  rw [Real.log_pow] at hlogL
  norm_num only [Nat.cast_ofNat] at hlogL
  have hlogbound : Real.log ((n : ℝ) * L) ≤ 8 * u := by
    rw [Real.log_mul hn0.ne' hL.ne']
    change u + Real.log L ≤ 8 * u
    linarith
  have hlognonneg : 0 ≤ Real.log ((n : ℝ) * L) := Real.log_nonneg (by
    nlinarith only [hn1, hL2])
  have hlogpow := pow_le_pow_left₀ hlognonneg hlogbound m
  have hestimate : L ^ 7 ≤ K * u ^ P * (max 1 (L / (n : ℝ))) ^ 8 := by
    calc
      _ ≤ J * (1000 * u ^ 2) ^ 8 * u ^ 16 * (max 1 (L / (n : ℝ))) ^ 8 *
          (Real.log ((n : ℝ) * L)) ^ m := hraw
      _ ≤ J * (1000 * u ^ 2) ^ 8 * u ^ 16 * (max 1 (L / (n : ℝ))) ^ 8 *
          (8 * u) ^ m := mul_le_mul_of_nonneg_left hlogpow (by positivity)
      _ = _ := by
        dsimp only [K, P, EffectiveCutoff.weakNearbyWindowCoefficient,
          EffectiveCutoff.weakNearbyWindowPower]
        push_cast
        dsimp only [J, m]
        simp only [mul_pow, pow_add]
        ring
  exact weak_weighted_window_contradiction P hn0 hu.le hK hsmall hlo hhi hestimate

/-- An existential all-parameter Galois implication using both elementary
window cutoffs and three structural thresholds. The numerical bounds for
the complete effective theorem are assembled in `EffectiveTheoremOneOne`. -/
theorem exists_containsAlternating_of_weak_nat {C E : ℕ} (hC : 0 < C)
    (hSL : WeakIntegralEightLogarithmEstimate (C : ℝ) E) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ng, hg⟩ := exists_primitive_containsAlternating
  obtain ⟨Nb, hb⟩ := exists_imaginary_two_block_obstruction
  obtain ⟨Nw, hw⟩ := exists_nearbyBlockWitness
  let Nh := EffectiveCutoff.bakerWustholzWindowThreshold
  let Ne := EffectiveCutoff.weakNearbyWindowThreshold C E
  refine ⟨max Ng (max Nb (max Nw (max Nh Ne))), ?_⟩
  intro n s hn hs hf
  obtain ⟨hnG, hnB, hnW, hnH, hnE⟩ :
      Ng ≤ n ∧ Nb ≤ n ∧ Nw ≤ n ∧ Nh ≤ n ∧ Ne ≤ n := by
    simpa only [max_le_iff] using hn
  by_contra hbad
  have hnot : ¬IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
    intro hprim
    exact hbad (hg n s hnG hs hf hprim)
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnot
  obtain ⟨_, _, hlo, hhi⟩ := hb n s hnB hs hf B
  obtain ⟨_, hu6, hnQ, hcap⟩ :=
    EffectiveCutoff.bakerWustholzWindowThreshold_bounds n hnH
  change (n : ℝ) ≤ bakerWustholzLogCutoff n at hnQ
  have hLlow : (n : ℝ) ≤ Real.log s := hnQ.trans hlo.le
  have hLupper : Real.log s ≤ (n : ℝ) ^ 7 := hhi.le.trans hcap
  obtain ⟨W⟩ := hw n s hnW hs (hu6.trans hLlow) hf B
  exact no_weighted_nearby_of_weak_nat hC hSL hnE hs hLlow hLupper W.weightedPowerData

end Laguerre
