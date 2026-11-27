import Laguerre.NearbyLoxtonBounds
import Laguerre.NearbyPowerWindow

/-!
# The weighted-powers estimate from the literal simultaneous-form input

The coordinate selection, rational coefficient heights, full row rank,
weighted height product and numerical reduction are proved here and in
the imported files. The only remaining hypothesis in the endpoint is
the explicit simultaneous logarithmic lower-bound theorem.
-/

noncomputable section
namespace Laguerre
open Finset Real
open scoped Classical

theorem loxton_rank_constant_le {r:ℕ} (hr:r≤33) :
    (16*(r:ℝ))^(200*r)≤(528:ℝ)^6600 := by
  calc
    _ ≤ (528:ℝ)^(200*r) := pow_le_pow_left₀ (by positivity)
      (by
        have h : (r:ℝ)≤33 := by exact_mod_cast hr
        linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The scalar eighth-power calculation, isolated from all arithmetic
and all transcendence assumptions. -/
theorem simultaneous_eight_weighted_inequality
    {L u H U T Ω B K:ℝ} (hL:0<L)
    (hT:0≤T) (hΩ:1≤Ω) (hB:1≤B)
    (hhalf:2*u≤L)
    (hΩbound:Ω≤2*L*(16*H*U*u^2)^8)
    (hlogΩ:Real.log Ω≤66*T) (hlogB:Real.log (B*Ω)≤2000*T)
    (hlower:L-u≤K*(Ω*Real.log Ω)^(1/(8:ℝ))*Real.log (B*Ω)) :
    L^7≤(132*64000^8*K^8)*H^8*u^16*U^8*T^9 := by
  have hΩ0 : 0≤Ω := by linarith
  have hlogΩ0 : 0≤Real.log Ω := Real.log_nonneg hΩ
  have hlogB0 : 0≤Real.log (B*Ω) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hB hΩ)
  have hh : L/2≤K*(Ω*Real.log Ω)^(1/(8:ℝ))*Real.log (B*Ω) := by
    linarith only [hhalf,hlower]
  have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ)≤L/2) hh 8
  have hroot : ((Ω*Real.log Ω)^(1/(8:ℝ)))^8=Ω*Real.log Ω := by
    simpa only [one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (mul_nonneg hΩ0 hlogΩ0)
      (show (8:ℕ)≠0 by norm_num)
  rw [mul_pow,mul_pow,hroot,div_pow] at hpow
  norm_num only [show (2:ℝ)^8=256 by norm_num] at hpow
  have hL8 : L^8≤256*K^8*(Ω*Real.log Ω)*(Real.log (B*Ω))^8 := by
    nlinarith only [hpow]
  have hΩprod : Ω*Real.log Ω≤(2*L*(16*H*U*u^2)^8)*(66*T) :=
    mul_le_mul hΩbound hlogΩ hlogΩ0 (by positivity)
  have hBpow := pow_le_pow_left₀ hlogB0 hlogB 8
  have hfull : L^8≤((132*64000^8*K^8)*H^8*u^16*U^8*T^9)*L := by
    calc
      _ ≤ 256*K^8*(Ω*Real.log Ω)*(Real.log (B*Ω))^8 := hL8
      _ ≤ 256*K^8*((2*L*(16*H*U*u^2)^8)*(66*T))*(2000*T)^8 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΩprod (by positivity)) hBpow
          (by positivity) (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right
    (by nlinarith only [hfull] : L^7*L≤((132*64000^8*K^8)*H^8*u^16*U^8*T^9)*L) hL

/-- All family-specific and numerical steps of the weighted-powers
estimate follow from the literal rational simultaneous logarithmic
lower bound. No instance of that lower bound is assumed implicitly. -/
theorem weightedNearbyPowerEstimate_of_simultaneous_logarithms
    (hSL:SimultaneousRationalLogarithmLowerBound) : WeightedNearbyPowerEstimate := by
  let K:ℝ:=(528:ℝ)^6600
  refine ⟨132*64000^8*K^8,by dsimp [K]; positivity,?_⟩
  intro n s H hn hs hL hH hHL W
  obtain ⟨D⟩ := W.exists_simultaneousData hn hs hL hHL
  let α:Fin D.rank→ℚ := fun j=>(W.logBase (D.basisIndex j):ℚ)
  let A:Fin D.rank→ℝ := fun j=>Real.exp (W.logHeightCap (D.basisIndex j))
  let B:ℝ:=nearbyCoefficientHeight n s
  have hαpos (j:Fin D.rank) : 0<α j := by
    dsimp [α]
    exact_mod_cast W.logBase_pos hs (D.basisIndex j)
  have hαind : LinearIndependent ℚ (fun j=>Real.log (α j:ℝ)) := by
    simpa only [α,Rat.cast_natCast] using D.basis_independent
  have hA4 (j:Fin D.rank) : 4≤A j := by
    have h2 : (4:ℝ)≤Real.exp 2 := by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_one_gt_two]
    exact h2.trans (Real.exp_le_exp.mpr (W.logHeightCap_ge_two hn hs hL hH _))
  have hB4 : 4≤B := nearbyCoefficientHeight_ge_four hn hs hL
  have hαheight (j:Fin D.rank) : rationalPolynomialHeight (α j)≤A j := by
    change rationalPolynomialHeight (W.logBase (D.basisIndex j):ℚ)≤
      Real.exp (W.logHeightCap (D.basisIndex j))
    rw [rationalPolynomialHeight_natCast _ (W.logBase_pos hs _)]
    exact (Real.log_le_iff_le_exp (by exact_mod_cast W.logBase_pos hs _)).mp
      (W.logBase_le_heightCap hn hs hL _)
  have hcoeff (i:Fin 8) (j:Fin D.rank) :
      rationalPolynomialHeight (D.coefficient i j)≤B :=
    D.coefficient_height_uniform hn hs hL i j
  obtain ⟨i,hi⟩ := hSL D.rank 8 (by have := D.rank_lower; omega) (by norm_num)
    α hαpos hαind D.coefficient D.coefficient_independent A B hA4 hB4 hαheight hcoeff
  simp only [A,Real.log_exp,α,Rat.cast_natCast] at hi
  change Real.exp (-((16*(D.rank:ℝ))^(200*D.rank)*
    (D.omega*Real.log D.omega)^(1/(8:ℝ))*Real.log (B*D.omega)))<
    |∑j,(D.coefficient i j:ℝ)*Real.log (W.logBase (D.basisIndex j))| at hi
  rw [←D.represents i] at hi
  have hsmall := (W.logForm_small hs i).2
  have hraw := hi.trans_le hsmall
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hs0 : (0:ℝ)<s := by exact_mod_cast hs
  have hlog := Real.log_lt_log (Real.exp_pos _) hraw
  rw [Real.log_exp,Real.log_div hn0.ne' hs0.ne'] at hlog
  have hΩ : 1≤D.omega := D.omega_ge_one hn hs hL hH
  have hΩlog0 : 0≤D.omega*Real.log D.omega :=
    mul_nonneg (by linarith) (Real.log_nonneg hΩ)
  have hBΩlog0 : 0≤Real.log (B*D.omega) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (by linarith : 1≤B) hΩ)
  have hrank := loxton_rank_constant_le D.rank_upper
  have hscale := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hrank (Real.rpow_nonneg hΩlog0 (1/(8:ℝ)))) hBΩlog0
  have hlower : Real.log s-Real.log n≤
      K*(D.omega*Real.log D.omega)^(1/(8:ℝ))*Real.log (B*D.omega) := by
    have hh : Real.log s-Real.log n≤
        (16*(D.rank:ℝ))^(200*D.rank)*(D.omega*Real.log D.omega)^(1/(8:ℝ))*
          Real.log (B*D.omega) := by
      linarith only [hlog]
    exact hh.trans hscale
  obtain ⟨hu,hLs,-,-⟩ := nearby_log_height_domain hn hs hL
  have hT : 0≤Real.log ((n:ℝ)*Real.log s) := Real.log_nonneg (by
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    nlinarith only [hn1,hLs])
  exact simultaneous_eight_weighted_inequality (by linarith)
    hT hΩ (by linarith) hL
    (D.omega_weighted_bound hn hs hL hH) (D.log_omega_bound hn hs hL hH hHL)
    (D.log_height_omega_bound hn hs hL hH hHL) hlower

/-- The remaining nearby-block exclusion now follows from the literal
universal simultaneous logarithmic lower bound alone. All extraction,
rank, coefficient-height and asymptotic steps are proved. -/
theorem exists_no_rootBlock_of_simultaneous_logarithms
    (hSL:SimultaneousRationalLogarithmLowerBound) :
    ∃N:ℕ,∀n s:ℕ,N≤n→0<s→(Real.log n)^6≤Real.log s→
      Real.log s≤(n:ℝ)^5→Irreducible (H n (s:ℚ))→
      ∀_B:RootBlock (H n (s:ℚ)),False :=
  exists_no_rootBlock_of_weighted_powers
    (weightedNearbyPowerEstimate_of_simultaneous_logarithms hSL)

/-- The same literal simultaneous logarithmic input excludes blocks in
the larger seventh-power height window. This endpoint permits an
imaginary-quadratic height bound of order `n^6 * log n`. -/
theorem exists_no_rootBlock_of_simultaneous_logarithms_seventh
    (hSL:SimultaneousRationalLogarithmLowerBound) :
    ∃N:ℕ,∀n s:ℕ,N≤n→0<s→(Real.log n)^6≤Real.log s→
      Real.log s≤(n:ℝ)^7→Irreducible (H n (s:ℚ))→
      ∀_B:RootBlock (H n (s:ℚ)),False :=
  exists_no_rootBlock_of_weighted_powers_seventh
    (weightedNearbyPowerEstimate_of_simultaneous_logarithms hSL)

end Laguerre
