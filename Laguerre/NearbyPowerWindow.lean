import Laguerre.NearbyBlockExclusion

/-!
# Extending the nearby-block height window

The weighted simultaneous estimate excludes nontrivial blocks throughout
`(log n)^6 ≤ log s ≤ n^7`. In the upper branch, cancellation gives
`n^8 ≤ K (log n)^41 log s`, contradicting eventual domination of every
fixed logarithmic power by `n`. The previously proved fifth-power
endpoint remains available without any change to its statement.
-/

noncomputable section
namespace Laguerre
open Finset Polynomial Filter Real Asymptotics

/-- The numerical contradiction after the eight-form estimate has
been normalized. The two cases correspond to `log s≤n` and `n<log s`. -/
theorem weighted_power_seventh_window_contradiction {n u L K : ℝ}
    (hn : 0<n) (hu : 0<u) (hK : 0<K) (hKu : K<u)
    (hsmall : K*u^41<n) (hlo : u^6≤L) (hhi : L≤n^7)
    (hestimate : L^7≤K*u^41*(max 1 (L/n))^8) : False := by
  have hL : 0<L := (pow_pos hu 6).trans_le hlo
  by_cases hLn : L≤n
  · have hmax : max 1 (L/n)=1 := max_eq_left ((div_le_one hn).mpr hLn)
    rw [hmax,one_pow,mul_one] at hestimate
    have hp := pow_le_pow_left₀ (pow_nonneg hu.le 6) hlo 7
    have h42 : u^41*u≤K*u^41 := by nlinarith only [hp,hestimate]
    have hcancel : u≤K := le_of_mul_le_mul_left (by nlinarith only [h42] : u^41*u≤u^41*K)
      (pow_pos hu 41)
    exact hKu.not_ge hcancel
  · have hmax : max 1 (L/n)=L/n := max_eq_right ((one_le_div hn).mpr (le_of_not_ge hLn))
    rw [hmax,div_pow] at hestimate
    have hn8 : 0<n^8 := pow_pos hn 8
    have hscaled : L^7*n^8≤K*u^41*L^8 := by
      apply (le_div_iff₀ hn8).mp
      simpa only [mul_div_assoc] using hestimate
    have hcancel : n^8≤K*u^41*L := le_of_mul_le_mul_left
      (by nlinarith only [hscaled] : L^7*n^8≤L^7*(K*u^41*L)) (pow_pos hL 7)
    have hbound := hcancel.trans (mul_le_mul_of_nonneg_left hhi (by positivity : 0≤K*u^41))
    have hcancel' : n≤K*u^41 := le_of_mul_le_mul_left
      (by nlinarith only [hbound] : n^7*n≤n^7*(K*u^41)) (pow_pos hn 7)
    exact hsmall.not_ge hcancel'

/-- The weighted estimate excludes the arithmetic data themselves,
independently of their source in a block or a permutation obstruction. -/
theorem exists_no_nearbyPowerWitness_of_weighted_powers_seventh (hW : WeightedNearbyPowerEstimate) :
    ∃ N:ℕ,∀n s:ℕ,N≤n→0<s→(Real.log n)^6≤Real.log s→
      Real.log s≤(n:ℝ)^7→∀_W:NearbyBlockWitness n s,False := by
  obtain ⟨C,hC,hCbound⟩ := hW
  let K : ℝ := C*1000^8*8^9
  have hK : 0<K := by dsimp [K]; positivity
  have hcast : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlittle : (fun x:ℝ=>(Real.log x)^41) =o[atTop] (fun x:ℝ=>x^1) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((41:ℕ):ℝ) (s:=((1:ℕ):ℝ)) (by norm_num))
  have hslow := (hlittle.bound (by positivity : (0:ℝ)<1/(2*K))).filter_mono hcast
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_gt_atTop (max 10 K)
  have hall : ∀ᶠn:ℕ in atTop,∀s:ℕ,0<s→(Real.log n)^6≤Real.log s→
      Real.log s≤(n:ℝ)^7→∀_W:NearbyBlockWitness n s,False := by
    filter_upwards [hslow,hlog,eventually_ge_atTop (3:ℕ)]
      with n hslow hlog hn
    intro s hs hlo hhi W
    let u := Real.log (n:ℝ)
    let L := Real.log (s:ℝ)
    change u^6≤L at hlo
    change L≤(n:ℝ)^7 at hhi
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have hu10 : (10:ℝ)≤u := (le_max_left 10 K).trans hlog.le
    have hu : 0<u := by linarith
    have hKu : K<u := (le_max_right 10 K).trans_lt hlog
    have hL : 0<L := (pow_pos hu 6).trans_le hlo
    have hu2 : (100:ℝ)≤u^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) hu10 2
      norm_num at h
      exact h
    have hu4 : (1000:ℝ)≤u^4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) hu10 4
      norm_num at h
      linarith
    have hH2 : (2:ℝ)≤1000*u^2 := by linarith
    have hH6 : 1000*u^2≤u^6 := by
      calc
        _ ≤ u^4*u^2 := mul_le_mul_of_nonneg_right hu4 (sq_nonneg u)
        _ = _ := by ring
    have hHL : 1000*u^2≤L := hH6.trans hlo
    have hL2 : (2:ℝ)≤L := hH2.trans hHL
    have h2u : 2*u≤L := by
      have hh : 0≤u*(u-1) := mul_nonneg hu.le (by linarith)
      nlinarith only [hh,hu10,hHL]
    have hraw := hCbound n s (1000*u^2) hn hs h2u hH2 hHL W.weightedPowerData
    change L^7≤C*(1000*u^2)^8*u^16*(max 1 (L/(n:ℝ)))^8*
      (Real.log ((n:ℝ)*L))^9 at hraw
    have hlogL := Real.log_le_log hL hhi
    rw [Real.log_pow] at hlogL
    norm_num only [Nat.cast_ofNat] at hlogL
    have hlogbound : Real.log ((n:ℝ)*L)≤8*u := by
      rw [Real.log_mul hn0.ne' hL.ne']
      change u+Real.log L≤8*u
      linarith
    have hlognonneg : 0≤Real.log ((n:ℝ)*L) := by
      apply Real.log_nonneg
      nlinarith only [hn1,hL2]
    have hlogpow := pow_le_pow_left₀ hlognonneg hlogbound 9
    have hestimate : L^7≤K*u^41*(max 1 (L/(n:ℝ)))^8 := by
      calc
        _ ≤ C*(1000*u^2)^8*u^16*(max 1 (L/(n:ℝ)))^8*
            (Real.log ((n:ℝ)*L))^9 := hraw
        _ ≤ C*(1000*u^2)^8*u^16*(max 1 (L/(n:ℝ)))^8*(8*u)^9 :=
          mul_le_mul_of_nonneg_left hlogpow (by positivity)
        _ = _ := by dsimp [K]; ring
    change ‖u^41‖≤(1/(2*K))*‖(n:ℝ)^1‖ at hslow
    rw [Real.norm_of_nonneg (pow_nonneg hu.le _),
      Real.norm_of_nonneg (pow_nonneg hn0.le _)] at hslow
    have hsmall : K*u^41<(n:ℝ) := by
      calc
        _ ≤ K*((1/(2*K))*(n:ℝ)^1) := mul_le_mul_of_nonneg_left hslow hK.le
        _ = (n:ℝ)/2 := by field_simp
        _ < (n:ℝ) := by linarith
    exact weighted_power_seventh_window_contradiction hn0 hu hK hKu hsmall hlo hhi hestimate
  obtain ⟨N,hN⟩ := eventually_atTop.mp hall
  exact ⟨N,fun n s hn hs hlo hhi W=>hN n hn s hs hlo hhi W⟩

/-- The universal weighted-powers inequality excludes every actual
nontrivial root block in the final logarithmic height window. -/
theorem exists_no_rootBlock_of_weighted_powers_seventh (hW : WeightedNearbyPowerEstimate) :
    ∃ N:ℕ,∀n s:ℕ,N≤n→0<s→(Real.log n)^6≤Real.log s→
      Real.log s≤(n:ℝ)^7→Irreducible (H n (s:ℚ))→
      ∀_B:RootBlock (H n (s:ℚ)),False := by
  obtain ⟨Nw,hw⟩ := exists_nearbyBlockWitness
  obtain ⟨Ne,he⟩ := exists_no_nearbyPowerWitness_of_weighted_powers_seventh hW
  refine ⟨max Nw Ne,?_⟩
  intro n s hn hs hlo hhi hf B
  obtain ⟨W⟩ := hw n s ((le_max_left ..).trans hn) hs hlo hf B
  exact he n s ((le_max_right ..).trans hn) hs hlo hhi W

end Laguerre
