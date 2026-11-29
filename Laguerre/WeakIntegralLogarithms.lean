import Laguerre.NearbyIntegralLogarithms
import Laguerre.ArithmeticRankObstructions

/-!
# A polynomial-logarithm multiform bound suffices for the actual window

The arithmetic application needs the eighth root of the height product,
but permits any fixed power of the logarithmic factor. This file records
that weaker analytic interface and proves its consequences for the actual
nearby-node data. The interface is explicit here; the unconditional
analytic proof is supplied in `MultiformRankReduction`, and its actual
Galois consequences are exported by `MultiformGaloisConsequences`.
-/

noncomputable section
namespace Laguerre
open Finset Real Filter Asymptotics Polynomial MulAction
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

def WeakIntegralEightLogarithmEstimate (C : ℝ) (E : ℕ) : Prop :=
  ∀ r : ℕ, 9 ≤ r → r ≤ 33 →
    ∀ a : Fin r → ℕ, (∀ j, 0 < a j) →
      LinearIndependent ℚ (fun j => Real.log (a j : ℝ)) →
    ∀ b : Fin 8 → Fin r → ℤ,
      LinearIndependent ℚ (fun i j => (b i j : ℚ)) →
    ∀ A : Fin r → ℝ, ∀ B : ℝ,
      (∀ j, 2 ≤ A j) → 4 ≤ B →
      (∀ j, Real.log (a j : ℝ) ≤ A j) →
      (∀ i j, |(b i j : ℝ)| ≤ B) →
      ∃ i : Fin 8,
        Real.exp (-(C*(∏ j,A j)^(1/(8 : ℝ))*(Real.log (B*∏ j,A j))^E)) <
          |∑ j,(b i j : ℝ)*Real.log (a j : ℝ)|

/-- The elementary eighth-power calculation allows an arbitrary fixed
natural power of the logarithmic factor. -/
theorem weak_simultaneous_eight_weighted_inequality
    {L u H U T Ω B K : ℝ} (m : ℕ) (hL : 0 < L) (_hT : 0 ≤ T)
    (_hK : 0 ≤ K) (hΩ : 1 ≤ Ω) (hB : 1 ≤ B) (hhalf : 2*u ≤ L)
    (hΩbound : Ω ≤ 2*L*(16*H*U*u^2)^8)
    (hlogB : Real.log (B*Ω) ≤ 2000*T)
    (hlower : L-u ≤ K*Ω^(1/(8 : ℝ))*(Real.log (B*Ω))^m) :
    L^7 ≤ (512*K^8*16^8*2000^(m*8))*H^8*u^16*U^8*T^(m*8) := by
  have hΩ0 : 0 ≤ Ω := by linarith
  have hlogB0 : 0 ≤ Real.log (B*Ω) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hB hΩ)
  have hh : L/2 ≤ K*Ω^(1/(8 : ℝ))*(Real.log (B*Ω))^m := by linarith
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ L/2) hh 8
  have hroot : (Ω^(1/(8 : ℝ)))^8 = Ω := by
    simpa only [one_div,Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow hΩ0 (by decide : (8:ℕ) ≠ 0)
  rw [mul_pow,mul_pow,hroot,div_pow,←pow_mul] at hp
  have hL8 : L^8 ≤ 256*K^8*Ω*(Real.log (B*Ω))^(m*8) := by
    norm_num only [show (2:ℝ)^8 = 256 by norm_num] at hp
    nlinarith only [hp]
  have hpow := pow_le_pow_left₀ hlogB0 hlogB (m*8)
  have hfull : L^8 ≤
      ((512*K^8*16^8*2000^(m*8))*H^8*u^16*U^8*T^(m*8))*L := by
    calc
      _ ≤ 256*K^8*Ω*(Real.log (B*Ω))^(m*8) := hL8
      _ ≤ 256*K^8*(2*L*(16*H*U*u^2)^8)*(2000*T)^(m*8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΩbound (by positivity)) hpow
          (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  exact le_of_mul_le_mul_right (by
    nlinarith only [hfull] : L^7*L ≤
      ((512*K^8*16^8*2000^(m*8))*H^8*u^16*U^8*T^(m*8))*L) hL

/-- The actual integer-coordinate forms yield a weighted power bound
with a fixed, possibly nonoptimal logarithmic exponent. -/
theorem weak_weighted_nearby_power_inequality {C : ℝ} {E : ℕ}
    (hC : 0 < C) (hSL : WeakIntegralEightLogarithmEstimate C E)
    {n s : ℕ} {H : ℝ} (hn : 3 ≤ n) (hs : 0 < s)
    (hL : 2*Real.log n ≤ Real.log s) (hH : 2 ≤ H) (hHL : H ≤ Real.log s)
    (W : WeightedNearbyPowerData n s H) :
    (Real.log s)^7 ≤ (512*(C+1)^8*16^8*2000^((E+1)*8))*H^8*(Real.log n)^16*
      (max 1 (Real.log s/(n : ℝ)))^8*(Real.log ((n : ℝ)*Real.log s))^((E+1)*8) := by
  obtain ⟨D,hrnine,q,M,hq,hqb,hMb,hscale⟩ :=
    W.exists_simultaneousData_common_denominator hn hs hL hHL
  let a : Fin D.rank → ℕ := fun j => W.logBase (D.basisIndex j)
  let A : Fin D.rank → ℝ := fun j => W.logHeightCap (D.basisIndex j)
  let B : ℝ := nearbyCoefficientHeight n s
  have ha (j : Fin D.rank) : 0 < a j := W.logBase_pos hs (D.basisIndex j)
  have hA (j : Fin D.rank) : 2 ≤ A j := W.logHeightCap_ge_two hn hs hL hH _
  have hheight (j : Fin D.rank) : Real.log (a j : ℝ) ≤ A j :=
    W.logBase_le_heightCap hn hs hL _
  have hB : 4 ≤ B := nearbyCoefficientHeight_ge_four hn hs hL
  let u : ℚˣ := Units.mk0 (q : ℚ) (by exact_mod_cast hq)
  have hmat : (fun i j => (M i j : ℚ)) = fun i => u • D.coefficient i := by
    funext i j
    simpa only [u,Units.smul_def,Units.val_mk0,Pi.smul_apply,smul_eq_mul] using hscale i j
  have hrow : LinearIndependent ℚ (fun i j => (M i j : ℚ)) := by
    rw [hmat]
    exact D.coefficient_independent.units_smul (fun _ => u)
  obtain ⟨i,hi⟩ := hSL D.rank hrnine D.rank_upper a ha D.basis_independent
    M hrow A B hA hB hheight hMb
  have hform : (∑ j,(M i j : ℝ)*Real.log (a j : ℝ)) = (q : ℝ)*W.logForm i := by
    have hscaleR (j) : (M i j : ℝ) = (q : ℝ)*(D.coefficient i j : ℝ) := by
      exact_mod_cast hscale i j
    simp_rw [hscaleR,mul_assoc]
    rw [←Finset.mul_sum,←D.represents i]
  rw [hform] at hi
  change Real.exp (-(C*D.omega^(1/(8 : ℝ))*(Real.log (B*D.omega))^E)) <
    |(q : ℝ)*W.logForm i| at hi
  have hΩ1 : 1 ≤ D.omega := D.omega_ge_one hn hs hL hH
  have hB0 : 0 < B := by linarith
  have hΩ0 : 0 < D.omega := by linarith
  have hT1 : 1 ≤ Real.log (B*D.omega) := by
    apply (Real.le_log_iff_exp_le (mul_pos hB0 hΩ0)).mpr
    have hm : 4 ≤ B*D.omega := hB.trans (le_mul_of_one_le_right hB0.le hΩ1)
    exact Real.exp_one_lt_three.le.trans (by linarith)
  have hroot : 1 ≤ D.omega^(1/(8 : ℝ)) := Real.one_le_rpow hΩ1 (by norm_num)
  have hpay : 1 ≤ D.omega^(1/(8 : ℝ))*(Real.log (B*D.omega))^E :=
    one_le_mul_of_one_le_of_one_le hroot (one_le_pow₀ hT1)
  have hpow : (Real.log (B*D.omega))^E ≤ (Real.log (B*D.omega))^(E+1) :=
    pow_le_pow_right₀ hT1 (Nat.le_succ E)
  have hi' : Real.exp (-(C*(D.omega^(1/(8 : ℝ))*(Real.log (B*D.omega))^E)*
      Real.log (B*D.omega))) < |(q : ℝ)*W.logForm i| := by
    have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hpow
      (mul_nonneg hC.le (by positivity : 0 ≤ D.omega^(1/(8 : ℝ))))))
    have hlt := he.trans_lt hi
    simpa only [pow_succ,mul_assoc] using hlt
  have hbound := simultaneous_bound_divide_common_denominator hpay
    (by linarith : 1 ≤ B) hΩ1 hqb hi'
  have hraw := hbound.trans_le (W.logForm_small hs i).2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hlog := Real.log_lt_log (Real.exp_pos _) hraw
  rw [Real.log_exp,Real.log_div hn0.ne' hs0.ne'] at hlog
  have hlower : Real.log s-Real.log n ≤
      (C+1)*D.omega^(1/(8 : ℝ))*(Real.log (B*D.omega))^(E+1) := by
    rw [pow_succ]
    nlinarith only [hlog]
  obtain ⟨_,hLs,_,_⟩ := nearby_log_height_domain hn hs hL
  have hT : 0 ≤ Real.log ((n : ℝ)*Real.log s) := Real.log_nonneg (by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith only [hn1,hLs])
  exact weak_simultaneous_eight_weighted_inequality (E+1) (by linarith) hT
    (by linarith) hΩ1 (by linarith) hL
    (D.omega_weighted_bound hn hs hL hH)
    (D.log_height_omega_bound hn hs hL hH hHL) hlower

/-- In the upper half of the nearby-node window every fixed logarithmic
power is harmless: cancellation leaves a fixed power of `log n` below `n`. -/
theorem weak_weighted_window_contradiction {n u L K : ℝ} (P : ℕ)
    (hn : 0 < n) (hu : 0 ≤ u) (hK : 0 < K)
    (hsmall : K*u^P < n) (hlo : n ≤ L) (hhi : L ≤ n^7)
    (hestimate : L^7 ≤ K*u^P*(max 1 (L/n))^8) : False := by
  have hL : 0 < L := hn.trans_le hlo
  have hmax : max 1 (L/n) = L/n := max_eq_right ((one_le_div hn).mpr hlo)
  rw [hmax,div_pow] at hestimate
  have hscaled : L^7*n^8 ≤ K*u^P*L^8 := by
    apply (le_div_iff₀ (pow_pos hn 8)).mp
    simpa only [mul_div_assoc] using hestimate
  have hcancel : n^8 ≤ K*u^P*L := le_of_mul_le_mul_left
    (by nlinarith only [hscaled] : L^7*n^8 ≤ L^7*(K*u^P*L)) (pow_pos hL 7)
  have hbound := hcancel.trans
    (mul_le_mul_of_nonneg_left hhi (mul_nonneg hK.le (pow_nonneg hu _)))
  have hnle : n ≤ K*u^P := le_of_mul_le_mul_left
    (by nlinarith only [hbound] : n^7*n ≤ n^7*(K*u^P)) (pow_pos hn 7)
  exact hsmall.not_ge hnle

/-- A fixed polynomial-logarithm loss already excludes the actual
weighted power data throughout `n ≤ log s ≤ n^7`. -/
theorem exists_no_weighted_nearby_of_weak {C : ℝ} {E : ℕ}
    (hC : 0 < C) (hSL : WeakIntegralEightLogarithmEstimate C E) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → (n : ℝ) ≤ Real.log s →
      Real.log s ≤ (n : ℝ)^7 →
      ∀ _W : WeightedNearbyPowerData n s (1000*(Real.log n)^2), False := by
  let m : ℕ := (E+1)*8
  let J : ℝ := 512*(C+1)^8*16^8*2000^m
  let K : ℝ := J*1000^8*8^m
  let P : ℕ := 32+m
  have hJ : 0 < J := by dsimp [J]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlittle : (fun x : ℝ => (Real.log x)^P) =o[atTop] (fun x : ℝ => x^1) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (P : ℝ) (s := ((1 : ℕ) : ℝ)) (by norm_num)
  have hslow := (hlittle.bound (by positivity : (0 : ℝ) < 1/(2*K))).filter_mono hcast
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 10
  obtain ⟨N₀,hN₀⟩ := exists_baker_wustholz_counterexample_window_threshold
  have hall : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s → (n : ℝ) ≤ Real.log s →
      Real.log s ≤ (n : ℝ)^7 →
      ∀ _W : WeightedNearbyPowerData n s (1000*(Real.log n)^2), False := by
    filter_upwards [hslow,hlog,eventually_ge_atTop N₀] with n hslow hu10 hnN
    obtain ⟨hn,hu6,_,_⟩ := hN₀ n hnN
    intro s hs hlo hhi W
    let u : ℝ := Real.log (n : ℝ)
    let L : ℝ := Real.log (s : ℝ)
    change 10 ≤ u at hu10
    change u^6 ≤ (n : ℝ) at hu6
    change (n : ℝ) ≤ L at hlo
    change L ≤ (n : ℝ)^7 at hhi
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hu : 0 < u := by linarith
    have hL : 0 < L := hn0.trans_le hlo
    have hu2 : (100 : ℝ) ≤ u^2 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hu10 2
      norm_num at hh
      exact hh
    have hu4 : (1000 : ℝ) ≤ u^4 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hu10 4
      norm_num at hh
      linarith
    have hH2 : (2 : ℝ) ≤ 1000*u^2 := by linarith
    have hH6 : 1000*u^2 ≤ u^6 := by
      calc
        _ ≤ u^4*u^2 := mul_le_mul_of_nonneg_right hu4 (sq_nonneg u)
        _ = _ := by ring
    have hHL : 1000*u^2 ≤ L := hH6.trans (hu6.trans hlo)
    have hL2 : (2 : ℝ) ≤ L := hH2.trans hHL
    have h2u : 2*u ≤ L := by
      have hh : 0 ≤ u*(u-1) := mul_nonneg hu.le (by linarith)
      nlinarith only [hh,hu10,hHL]
    have hraw := weak_weighted_nearby_power_inequality hC hSL hn hs h2u hH2 hHL W
    change L^7 ≤ J*(1000*u^2)^8*u^16*(max 1 (L/(n : ℝ)))^8*
      (Real.log ((n : ℝ)*L))^m at hraw
    have hlogL := Real.log_le_log hL hhi
    rw [Real.log_pow] at hlogL
    norm_num only [Nat.cast_ofNat] at hlogL
    have hlogbound : Real.log ((n : ℝ)*L) ≤ 8*u := by
      rw [Real.log_mul hn0.ne' hL.ne']
      change u+Real.log L ≤ 8*u
      linarith
    have hlognonneg : 0 ≤ Real.log ((n : ℝ)*L) := Real.log_nonneg (by
      nlinarith only [hn1,hL2])
    have hlogpow := pow_le_pow_left₀ hlognonneg hlogbound m
    have hestimate : L^7 ≤ K*u^P*(max 1 (L/(n : ℝ)))^8 := by
      calc
        _ ≤ J*(1000*u^2)^8*u^16*(max 1 (L/(n : ℝ)))^8*
            (Real.log ((n : ℝ)*L))^m := hraw
        _ ≤ J*(1000*u^2)^8*u^16*(max 1 (L/(n : ℝ)))^8*(8*u)^m :=
          mul_le_mul_of_nonneg_left hlogpow (by positivity)
        _ = _ := by dsimp [K,P]; rw [mul_pow,pow_add]; ring
    change ‖u^P‖ ≤ (1/(2*K))*‖(n : ℝ)^1‖ at hslow
    rw [Real.norm_of_nonneg (pow_nonneg hu.le _),
      Real.norm_of_nonneg (pow_nonneg hn0.le _)] at hslow
    have hsmall : K*u^P < (n : ℝ) := by
      calc
        _ ≤ K*((1/(2*K))*(n : ℝ)^1) := mul_le_mul_of_nonneg_left hslow hK.le
        _ = (n : ℝ)/2 := by field_simp
        _ < (n : ℝ) := by linarith
    exact weak_weighted_window_contradiction P hn0 hu.le hK hsmall hlo hhi hestimate
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  exact ⟨N,fun n s hn hs hlo hhi W => hN n hn s hs hlo hhi W⟩

/-- The weak fixed-rank multiform estimate is the only analytic input
needed for the alternating-group assertion after irreducibility. -/
theorem exists_containsAlternating_of_weak {C : ℝ} {E : ℕ}
    (hC : 0 < C) (hSL : WeakIntegralEightLogarithmEstimate C E) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → Irreducible (H n (s : ℚ)) →
      ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ng,hg⟩ := exists_primitive_containsAlternating
  obtain ⟨Nb,hb⟩ := exists_imaginary_two_block_obstruction
  obtain ⟨Nw,hw⟩ := exists_nearbyBlockWitness
  obtain ⟨Nh,hh⟩ := exists_baker_wustholz_counterexample_window_threshold
  obtain ⟨Ne,he⟩ := exists_no_weighted_nearby_of_weak hC hSL
  refine ⟨max Ng (max Nb (max Nw (max Nh Ne))),?_⟩
  intro n s hn hs hf
  by_contra hbad
  have hnot : ¬IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) := by
    intro hprim
    exact hbad (hg n s (by omega) hs hf hprim)
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf hnot
  obtain ⟨_,_,hlo,hhi⟩ := hb n s (by omega) hs hf B
  obtain ⟨_,hu6,hnQ,hcap⟩ := hh n (by omega)
  change (n : ℝ) ≤ bakerWustholzLogCutoff n at hnQ
  have hLlow : (n : ℝ) ≤ Real.log s := hnQ.trans hlo.le
  have hLupper : Real.log s ≤ (n : ℝ)^7 := hhi.le.trans hcap
  obtain ⟨W⟩ := hw n s (by omega) hs (hu6.trans hLlow) hf B
  exact he n s (by omega) hs hLlow hLupper W.weightedPowerData

/-- A version of the unrestricted target permitting any fixed power of
the logarithm in its simultaneous analytic hypothesis. Both hypotheses
are stated explicitly; this theorem does not assert either estimate. -/
theorem uniform_from_prime_and_weak_integral
    (hPrime : MatveevPrimeEstimate) {C : ℝ} {E : ℕ}
    (hC : 0 < C) (hSL : WeakIntegralEightLogarithmEstimate C E) :
    ∃ N : ℕ, UniformFrom N := by
  obtain ⟨Ni,hi⟩ := uniform_irreducible_of_matveev hPrime
  obtain ⟨Ng,hg⟩ := exists_containsAlternating_of_weak hC hSL
  exact ⟨max Ni Ng,uniformFrom_max Ni Ng hi hg⟩

end Laguerre
