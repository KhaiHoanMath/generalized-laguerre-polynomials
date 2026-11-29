import Laguerre.EffectivePrimeIntervals
import Laguerre.SmallParameter
import Laguerre.RootGapUniform

/-! A fully numerical small-parameter cutoff conditional on the single
explicit Chebyshev estimate. Every downstream eventual comparison is
replaced by an elementary inequality with a specified threshold. -/

namespace Laguerre.EffectiveCutoff
open Polynomial Finset Real

/-- A flexible power-of-three input for the elementary logarithmic bound. -/
theorem log_comparison_of_three_pow {K m d L n : ℕ}
    (hd : 0<d) (hL : K*(m+1).factorial*d^(m+1)+1≤L) (hn : 3^L≤n) :
    (K : ℝ)*(Real.log n)^m<(n : ℝ)^(1/(d : ℝ)) := by
  have hpow : logPowerThreshold K m d≤3^L := by
    unfold logPowerThreshold
    exact pow_le_pow_right' (by decide : 1≤(3 : ℕ)) hL
  exact constant_log_pow_lt_rpow_of_threshold K m d n hd (hpow.trans hn)

/-- All elementary comparisons used by the small-parameter argument. -/
theorem small_parameter_comparisons_of_three_pow {L n : ℕ}
    (hL : 50000002≤L) (hn : 3^L≤n) :
    100000<n ∧ 2*Real.log 100000≤Real.log n ∧
      Real.log n≤Real.sqrt n/40 ∧ (Real.log n)^2≤(n : ℝ)/4000000 := by
  have hn0 : 0<n := (pow_pos (by decide : 0<3) _).trans_le hn
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn0
  have hlog := log_ge_of_three_pow hn
  have hlogL : (50000002 : ℝ)≤Real.log n :=
    (by exact_mod_cast hL : (50000002 : ℝ)≤L).trans hlog
  have hlogn := Real.log_le_sub_one_of_pos hnr
  have hnlarge : 100000<n := by
    have hnr' : (100000 : ℝ)<n := by linarith
    exact_mod_cast hnr'
  have hlogbase : Real.log (100000 : ℝ)≤99999 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<100000)]
  have hslow := log_comparison_of_three_pow (K:=40) (m:=1) (d:=2)
    (by decide) (by norm_num; omega : 40*(1+1).factorial*2^(1+1)+1≤L) hn
  have hsquare := log_comparison_of_three_pow (K:=4000000) (m:=2) (d:=1)
    (by decide) (by norm_num; omega : 4000000*(2+1).factorial*1^(2+1)+1≤L) hn
  norm_num only [Nat.cast_ofNat,pow_one,Real.sqrt_eq_rpow] at hslow
  norm_num only [Nat.cast_ofNat,one_div_one,Real.rpow_one] at hsquare
  refine ⟨hnlarge,by linarith,?_,by linarith⟩
  rw [Real.sqrt_eq_rpow]
  linarith

/-- The prime-support weight under explicit elementary comparisons. -/
theorem support_weight_le_one_of_comparisons {x : ℝ} {k : ℕ}
    (hx : 100000 < x) (hlog : 2*Real.log 100000 ≤ Real.log x)
    (hslow : Real.log x ≤ Real.sqrt x/8)
    (hk : Real.log k ≤ x/100000) :
    (k.primeFactors.card : ℝ) * (4*Real.log x) / (x+1) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hX : 1 < x/100000 := by linarith
  have hLX : 0 < Real.log (x/100000) := Real.log_pos hX
  have hLXlower : Real.log x/2 ≤ Real.log (x/100000) := by
    rw [Real.log_div hx0.ne' (by norm_num)]
    linarith
  have hc := primeSupport_card_le_sqrt hX hk
  have hsqrt : Real.sqrt (x/100000) ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt (by linarith)
  have hfirst : Real.sqrt (x/100000) * (4*Real.log x) ≤ x/2 := by
    have hh := mul_le_mul_of_nonneg_right hsqrt (by positivity : 0 ≤ 4*Real.log x)
    have hh' := mul_le_mul_of_nonneg_left hslow (Real.sqrt_nonneg x)
    nlinarith [Real.sq_sqrt hx0.le]
  have hsecond : (2*(x/100000)/Real.log (x/100000)) * (4*Real.log x) ≤
      16*x/100000 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hLX]
    nlinarith [mul_le_mul_of_nonneg_left hLXlower hx0.le]
  apply (div_le_one (by linarith : 0 < x+1)).mpr
  have hh := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*Real.log x)
  rw [add_mul] at hh
  linarith

private theorem log_100000_gt_eight_explicit : (8:ℝ) < Real.log 100000 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  have h := Real.exp_one_lt_d9
  have he : Real.exp (1:ℝ) < 3 := by linarith
  have hp := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num : (8:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  linarith

/-- The lower factor-degree bound with its former eventual assumptions
replaced by actual numerical comparisons at this degree. -/
theorem small_factor_degree_of_gap_of_comparisons {n : ℕ}
    (hn : 100000<n) (hlog : 2*Real.log 100000≤Real.log n)
    (hslow : Real.log n≤Real.sqrt n/8)
    (s : ℕ) (hs : 0<s) (hheight : Real.log ((s : ℝ)+n)≤4*Real.log n)
    (hgap : ∀ z : ℂ, (H n (s : ℂ)).IsRoot z → (n : ℝ)/4<‖z‖-(s : ℝ)+1)
    (f : ℚ[X]) (hf : f.Monic) (hdiv : f∣H n (s : ℚ)) (hd : 0<f.natDegree) :
    (n : ℝ)/(400000*Real.log n)<f.natDegree := by
  have hweight (k : ℕ) (hk : Real.log k≤(n : ℝ)/100000) :
      (k.primeFactors.card : ℝ)*(4*Real.log n)/((n : ℝ)+1)≤1 :=
    support_weight_le_one_of_comparisons (by exact_mod_cast hn) hlog hslow hk
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let k := (f.coeff 0).num.natAbs
  by_contra! hdeg
  have hdeg' : (f.natDegree:ℝ)*(400000*Real.log n) ≤ n :=
    (le_div_iff₀ (by positivity)).mp hdeg
  have hk : Real.log k ≤ (n:ℝ)/100000 := by
    have hc := factor_log_constant_le hn2 hs hf hdiv
    have hh := mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg f.natDegree : (0:ℝ) ≤ _)
    change Real.log k ≤ _ at hc
    nlinarith
  have hX : 1 ≤ (n:ℝ)/100000 := by
    have hh : (100000:ℝ) ≤ n := by exact_mod_cast (show 100000 ≤ n by omega)
    linarith
  have hT := (truncatedPrimeSum_div_le_primeSupport hd k).trans
    (primeSupport_log_div_pred_le_log_height hX hk)
  rw [Real.log_div hn0.ne' (by norm_num)] at hT
  have hslog : Real.log (s:ℝ) ≤ 4*Real.log n := by
    exact (Real.log_le_log (by exact_mod_cast hs) (le_add_of_nonneg_right (Nat.cast_nonneg n))).trans hheight
  have hw : (k.primeFactors.card:ℝ)*Real.log s/((n:ℝ)+1) ≤ 1 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hslog (by positivity))
      (by positivity)).trans (hweight k hk)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hg : ∀ z : ℂ, (H n ((r:ℂ)+1)).IsRoot z → (n:ℝ)/4 < ‖z‖-(r:ℝ) := by
    intro z hz
    have h := hgap z (by simpa using hz)
    push_cast at h
    linarith
  have hp := pade_gap_budget_rational n r f hf (by simpa using hdiv) hd
    (show (0:ℝ) < (n:ℝ)/4 by positivity) hg
  change Real.log ((n:ℝ)/4) < truncatedPrimeSum f.natDegree k / f.natDegree +
    (k.primeFactors.card:ℝ)*Real.log ((r:ℝ)+1)/((n:ℝ)+1) at hp
  rw [Real.log_div hn0.ne' (by norm_num)] at hp
  push_cast at hw
  have hfour : Real.log (4:ℝ) ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [log_100000_gt_eight_explicit]
/-- All small-parameter arithmetic at a specified power-of-three degree,
conditional only on the numerical theta bound and the actual root gap. -/
theorem small_parameter_irreducible_of_theta_bound_and_gap {T L n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hT : T+1≤L) (hL : 50000002≤L)
    (hnpow : 3^L≤n) (hs : 0<s) (hsmall : (s : ℝ)<(n : ℝ)^(5/2 : ℝ))
    (hgap : ∀ z : ℂ, (H n (s : ℂ)).IsRoot z → (n : ℝ)/4<‖z‖-(s : ℝ)+1) :
    Irreducible (H n (s : ℚ)) := by
  obtain ⟨hnlarge,hlogbase,hslow,hsquare⟩ := small_parameter_comparisons_of_three_pow hL hnpow
  have hn : 2≤n := by omega
  have hprime : primeIntervalCutoff T 400000≤n := by
    apply le_trans (b:=3^L) _ hnpow
    unfold primeIntervalCutoff
    apply pow_le_pow_right' (by decide : 1≤(3 : ℕ))
    apply max_le hT
    norm_num
    exact hL
  by_contra hirr
  obtain ⟨d,hd0,hd,f,hf,hfd,hdiv⟩ := exists_smallFactor n s (by omega) hirr
  subst d
  have hdl := small_factor_degree_of_gap_of_comparisons hnlarge hlogbase
    (by nlinarith [Real.sqrt_nonneg (n : ℝ)]) s hs
    (small_parameter_log_height hn hs hsmall) hgap f hf hdiv hd0
  have hpl := prime_interval_lower_explicit hθ (by decide : 0<400000)
    hprime hd hdl
  have hpu := prime_square_count_small_parameter (by omega) hs hsmall hdiv hd0 hd
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hln : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hsqrt : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  have hdl' : (n:ℝ) < (f.natDegree:ℝ)*(400000*Real.log n) :=
    (div_lt_iff₀ (by positivity)).mp hdl
  have hdegree_large : 10*Real.log (n:ℝ) < f.natDegree := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hln.le
    nlinarith
  have hterm : 8*(f.natDegree:ℝ)/Real.sqrt n ≤
      (f.natDegree:ℝ)/(5*Real.log n) := by
    apply (div_le_div_iff₀ hsqrt (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hslow (Nat.cast_nonneg f.natDegree : (0:ℝ) ≤ _)
    nlinarith
  have hround : 6 < 3*(f.natDegree:ℝ)/(5*Real.log n) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  have heq : 4*(f.natDegree:ℝ)/(5*Real.log n) =
      (f.natDegree:ℝ)/(5*Real.log n)+3*(f.natDegree:ℝ)/(5*Real.log n) := by ring
  rw [heq] at hpl
  linarith

/-- Every geometric and arithmetic prerequisite has been discharged;
only the displayed numerical theta estimate remains an input. -/
theorem small_parameter_irreducible_of_theta_bound {T L n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hT : T+1≤L) (hL : 50000002≤L)
    (hn : 3^L≤n) (hs : 0<s) (hsmall : (s : ℝ)<(n : ℝ)^(5/2 : ℝ)) :
    Irreducible (H n (s : ℚ)) :=
  small_parameter_irreducible_of_theta_bound_and_gap hθ hT hL hn hs hsmall
    (fun _z hz=>quarter_root_gap_nat n s hs hz)

/-- A closed natural small-parameter cutoff as a function of the
logarithmic starting point of the numerical theta estimate. -/
def smallParameterCutoff (T : ℕ) : ℕ := 3^(max (T+1) 50000002)

theorem small_parameter_irreducible_explicit {T n s : ℕ}
    (hθ : ThetaLogSquareBound T) (hn : smallParameterCutoff T≤n)
    (hs : 0<s) (hsmall : (s : ℝ)<(n : ℝ)^(5/2 : ℝ)) :
    Irreducible (H n (s : ℚ)) :=
  small_parameter_irreducible_of_theta_bound hθ (le_max_left _ _) (le_max_right _ _)
    hn hs hsmall

/-- The concrete candidate cutoff for the prospective `T=2,000,000`
Chebyshev certificate. This theorem retains that certificate as an input. -/
theorem small_parameter_irreducible_of_theta_2000000 {n s : ℕ}
    (hθ : ThetaLogSquareBound 2000000) (hn : 3^50000002≤n)
    (hs : 0<s) (hsmall : (s : ℝ)<(n : ℝ)^(5/2 : ℝ)) :
    Irreducible (H n (s : ℚ)) :=
  small_parameter_irreducible_of_theta_bound hθ (by decide) (by decide) hn hs hsmall

end Laguerre.EffectiveCutoff
