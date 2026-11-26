import Laguerre.SingularRootArguments
import Laguerre.CrossingParameterCharts
import Laguerre.CrossingPositiveGerm
import Laguerre.CrossingPhaseSigns

/-!
# Actual boundary phases through a singular parameter

The exact canonical logarithm matching passes to the two real sides of a
crossing. Its imaginary parts approach the odd crossing phase on the right
and the next even phase on the left. The maximal left germ is positive real.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter Set
open scoped Topology

/-- The canonical log value on the positive side of the ramified parameter. -/
def crossingRightLogValue (N : ℕ) (f : ℂ → ℂ) (r : ℝ) : ℂ :=
  (Real.log (r^N):ℂ)/(N:ℂ)+Complex.log (-f (r:ℂ))+(Real.pi:ℂ)*Complex.I

/-- The canonical log value reached through the upper half-plane on the
negative side of the ramified parameter. -/
def crossingLeftLogValue (N : ℕ) (f : ℂ → ℂ) (r : ℝ) : ℂ :=
  ((Real.log (r^N):ℂ)+(Real.pi:ℂ)*Complex.I)/(N:ℂ)+
    Complex.log (-f (crossingRotation N*(r:ℂ)))+(Real.pi:ℂ)*Complex.I

/-- The two analytic charts give the actual canonical-log boundary limits;
the left chart also gives the actual root boundary limit. -/
theorem singular_boundary_limits_of_log_matching {N m : ℕ} (hN : 0 < N)
    {F f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hslit : -f 0 ∈ Complex.slitPlane) {η : ℝ} (hη : 0 < η)
    (hmatch : ∀ δ : ℂ, 0 < δ.im → ‖δ‖ < η →
      F (δ-(m:ℂ)) = crossingRootScale N δ*f (crossingRootScale N δ) ∧
      upperStripRootLog F (δ-(m:ℂ)) =
        Complex.log δ/(N:ℂ)+Complex.log (-f (crossingRootScale N δ))+(Real.pi:ℂ)*Complex.I) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      Tendsto (upperStripRootLog F)
        (𝓝[upperParameterPlane] ((r^N-(m:ℝ):ℝ):ℂ))
        (𝓝 (crossingRightLogValue N f r)) ∧
      Tendsto (upperStripRootLog F)
        (𝓝[upperParameterPlane] ((-r^N-(m:ℝ):ℝ):ℂ))
        (𝓝 (crossingLeftLogValue N f r)) ∧
      Tendsto F (𝓝[upperParameterPlane] ((-r^N-(m:ℝ):ℝ):ℂ))
        (𝓝 (crossingRotation N*(r:ℂ)*f (crossingRotation N*(r:ℂ)))) := by
  have hlocal : ∀ᶠ ρ : ℂ in 𝓝 0, ContinuousAt f ρ ∧ -f ρ ∈ Complex.slitPlane :=
    hf.eventually_continuousAt.and
      (hf.continuousAt.neg.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hslit))
  have hrt : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) :=
    Complex.continuous_ofReal.tendsto 0
  have hut : Tendsto (fun r : ℝ => crossingRotation N*(r:ℂ))
      (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa using (tendsto_const_nhds.mul hrt : Tendsto
      (fun r : ℝ => crossingRotation N*(r:ℂ)) (𝓝 0) (𝓝 (crossingRotation N*0)))
  have hpow : Tendsto (fun r : ℝ => r^N) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
    have ht := (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 (0:ℝ)) (𝓝 (0:ℝ))).pow N
    simpa [id_eq,zero_pow hN.ne'] using ht
  filter_upwards [(hrt.eventually hlocal).filter_mono nhdsWithin_le_nhds,
    (hut.eventually hlocal).filter_mono nhdsWithin_le_nhds,
    (hpow.eventually (Iio_mem_nhds hη)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr hu hrη hrpos
  have hr0 : 0 < r := hrpos
  have hp : 0 < r^N := pow_pos hr0 N
  have hrealp : (((r^N-(m:ℝ):ℝ):ℂ))+(m:ℂ)=(r:ℂ)^N := by push_cast; ring
  have hrealm : (((-r^N-(m:ℝ):ℝ):ℂ))+(m:ℂ)=-((r:ℂ)^N) := by push_cast; ring
  have hδp : (r:ℂ)^N ∈ Complex.slitPlane := by
    rw [←Complex.ofReal_pow]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hp)
  have hδm : -(-((r:ℂ)^N)) ∈ Complex.slitPlane := by simpa only [neg_neg] using hδp
  have hposscale : crossingRootScale N ((r:ℂ)^N)=(r:ℂ) := crossingRootScale_pos_pow hN hr0
  have hnegscale : leftCrossingRootScale N (-((r:ℂ)^N))=crossingRotation N*(r:ℂ) :=
    leftCrossingRootScale_neg_pow hN hr0
  have hlogp : Complex.log ((r:ℂ)^N)=(Real.log (r^N):ℂ) := by
    rw [←Complex.ofReal_pow,Complex.ofReal_log (pow_nonneg hr0.le N)]
  have hpnear : ∀ᶠ s in 𝓝 (((r^N-(m:ℝ):ℝ):ℂ)), ‖s+(m:ℂ)‖<η := by
    apply (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const).mem_nhds
    change ‖(((r^N-(m:ℝ):ℝ):ℂ))+(m:ℂ)‖<η
    rw [hrealp,←Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact hrη
  have hmnear : ∀ᶠ s in 𝓝 (((-r^N-(m:ℝ):ℝ):ℂ)), ‖s+(m:ℂ)‖<η := by
    apply (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const).mem_nhds
    change ‖(((-r^N-(m:ℝ):ℝ):ℂ))+(m:ℂ)‖<η
    rw [hrealm,norm_neg,←Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact hrη
  let Rp : ℂ → ℂ := fun s => crossingRootScale N (s+(m:ℂ))
  let Rm : ℂ → ℂ := fun s => leftCrossingRootScale N (s+(m:ℂ))
  have hRpc : ContinuousAt Rp (((r^N-(m:ℝ):ℝ):ℂ)) := by
    dsimp [Rp,crossingRootScale]
    exact (continuousAt_cpow_const (hrealp.symm ▸ hδp)).comp (continuousAt_id.add continuousAt_const)
  have hRmc : ContinuousAt Rm (((-r^N-(m:ℝ):ℝ):ℂ)) := by
    dsimp [Rm]
    have hx : ((-r^N:ℝ):ℂ)=-((r:ℂ)^N) := by push_cast; rfl
    have ha := (analyticAt_leftCrossingRootScale N (neg_neg_of_pos hp)).continuousAt
    rw [hx] at ha
    have hca : ContinuousAt (leftCrossingRootScale N) ((((-r^N-(m:ℝ):ℝ):ℂ))+(m:ℂ)) := by
      rw [hrealm]
      exact ha
    exact hca.comp (f := fun s : ℂ => s+(m:ℂ)) (show ContinuousAt (fun s : ℂ => s+(m:ℂ)) (((-r^N-(m:ℝ):ℝ):ℂ)) from continuousAt_id.add continuousAt_const)
  have hRpval : Rp (((r^N-(m:ℝ):ℝ):ℂ))=(r:ℂ) := by dsimp [Rp]; rw [hrealp,hposscale]
  have hRmval : Rm (((-r^N-(m:ℝ):ℝ):ℂ))=crossingRotation N*(r:ℂ) := by dsimp [Rm]; rw [hrealm,hnegscale]
  have hfpc : ContinuousAt (fun s => f (Rp s)) (((r^N-(m:ℝ):ℝ):ℂ)) :=
    (hRpval.symm ▸ hr.1).comp hRpc
  have hfmc : ContinuousAt (fun s => f (Rm s)) (((-r^N-(m:ℝ):ℝ):ℂ)) :=
    (hRmval.symm ▸ hu.1).comp hRmc
  have hKpc : ContinuousAt (fun s : ℂ => Complex.log (s+(m:ℂ))/(N:ℂ)+
      Complex.log (-f (Rp s))+(Real.pi:ℂ)*Complex.I) (((r^N-(m:ℝ):ℝ):ℂ)) := by
    apply ContinuousAt.add_const
    apply ContinuousAt.add
    · apply ContinuousAt.div_const
      apply ContinuousAt.clog (continuousAt_id.add continuousAt_const)
      change (((r^N-(m:ℝ):ℝ):ℂ))+(m:ℂ) ∈ Complex.slitPlane
      rw [hrealp]
      exact hδp
    · apply ContinuousAt.clog hfpc.neg
      change -f (Rp (((r^N-(m:ℝ):ℝ):ℂ))) ∈ Complex.slitPlane
      rw [hRpval]
      exact hr.2
  have hKmc : ContinuousAt (fun s : ℂ => (Complex.log (-(s+(m:ℂ)))+(Real.pi:ℂ)*Complex.I)/(N:ℂ)+
      Complex.log (-f (Rm s))+(Real.pi:ℂ)*Complex.I) (((-r^N-(m:ℝ):ℝ):ℂ)) := by
    apply ContinuousAt.add_const
    apply ContinuousAt.add
    · apply ContinuousAt.div_const
      apply ContinuousAt.add_const
      apply ContinuousAt.clog (continuousAt_id.add continuousAt_const).neg
      change -((((-r^N-(m:ℝ):ℝ):ℂ))+(m:ℂ)) ∈ Complex.slitPlane
      rw [hrealm]
      exact hδm
    · apply ContinuousAt.clog hfmc.neg
      change -f (Rm (((-r^N-(m:ℝ):ℝ):ℂ))) ∈ Complex.slitPlane
      rw [hRmval]
      exact hu.2
  refine ⟨?_,?_,?_⟩
  · have ht := hKpc.tendsto.mono_left (nhdsWithin_le_nhds (s := upperParameterPlane))
    have ht' := ht.congr' (show ∀ᶠ s in 𝓝[upperParameterPlane] (((r^N-(m:ℝ):ℝ):ℂ)),
        Complex.log (s+(m:ℂ))/(N:ℂ)+Complex.log (-f (Rp s))+(Real.pi:ℂ)*Complex.I =
          upperStripRootLog F s from by
      filter_upwards [hpnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hsu
      have hsi : 0<(s+(m:ℂ)).im := by simpa using (show 0<s.im from hsu)
      simpa only [add_sub_cancel_right,Rp] using (hmatch (s+(m:ℂ)) hsi hs).2.symm)
    simpa only [hrealp,hRpval,hlogp,crossingRightLogValue] using ht'
  · have ht := hKmc.tendsto.mono_left (nhdsWithin_le_nhds (s := upperParameterPlane))
    have ht' := ht.congr' (show ∀ᶠ s in 𝓝[upperParameterPlane] (((-r^N-(m:ℝ):ℝ):ℂ)),
        (Complex.log (-(s+(m:ℂ)))+(Real.pi:ℂ)*Complex.I)/(N:ℂ)+Complex.log (-f (Rm s))+(Real.pi:ℂ)*Complex.I =
          upperStripRootLog F s from by
      filter_upwards [hmnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hsu
      have hsi : 0<(s+(m:ℂ)).im := by simpa using (show 0<s.im from hsu)
      have hh := (hmatch (s+(m:ℂ)) hsi hs).2.symm
      rw [log_eq_log_neg_add_pi_I_of_im_pos hsi,crossingRootScale_eq_left_of_im_pos N hsi] at hh
      simpa only [add_sub_cancel_right,Rm] using hh)
    simpa only [hrealm,neg_neg,hRmval,hlogp,crossingLeftLogValue] using ht'
  · have ht := (hRmc.mul hfmc).tendsto.mono_left (nhdsWithin_le_nhds (s := upperParameterPlane))
    have ht' := ht.congr' (show ∀ᶠ s in 𝓝[upperParameterPlane] (((-r^N-(m:ℝ):ℝ):ℂ)),
        Rm s*f (Rm s)=F s from by
      filter_upwards [hmnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hsu
      have hsi : 0<(s+(m:ℂ)).im := by simpa using (show 0<s.im from hsu)
      have hh := (hmatch (s+(m:ℂ)) hsi hs).1.symm
      rw [crossingRootScale_eq_left_of_im_pos N hsi] at hh
      simpa only [add_sub_cancel_right,Rm] using hh)
    simpa only [Pi.mul_apply,hRmval] using ht'

/-- Only the imaginary parts of the local logarithms are needed at the
singularity; their divergent real parts disappear from these limits. -/
theorem crossing_log_value_phase_limits {N : ℕ} {f : ℂ → ℂ}
    (hf : ContinuousAt f 0) (hslit : -f 0 ∈ Complex.slitPlane) :
    Tendsto (fun r : ℝ => (crossingRightLogValue N f r).im)
      (𝓝[>] 0) (𝓝 (Complex.arg (-f 0)+Real.pi)) ∧
    Tendsto (fun r : ℝ => (crossingLeftLogValue N f r).im)
      (𝓝[>] 0) (𝓝 (Complex.arg (-f 0)+Real.pi+Real.pi/(N:ℝ))) := by
  have hrt : ContinuousAt (fun r : ℝ => (r:ℂ)) 0 := Complex.continuous_ofReal.continuousAt
  have hfc : ContinuousAt (fun r : ℝ => f (r:ℂ)) 0 :=
    hf.comp (f := fun r : ℝ => (r:ℂ)) hrt
  have hlogc : ContinuousAt (fun r : ℝ => Complex.log (-f (r:ℂ))) 0 :=
    hfc.neg.clog hslit
  have hplus : ContinuousAt (fun r : ℝ => (Complex.log (-f (r:ℂ))).im+Real.pi) 0 :=
    (Complex.continuous_im.continuousAt.comp hlogc).add_const _
  have hut : ContinuousAt (fun r : ℝ => crossingRotation N*(r:ℂ)) 0 :=
    continuousAt_const.mul hrt
  have hfut : ContinuousAt (fun r : ℝ => f (crossingRotation N*(r:ℂ))) 0 := by
    apply ContinuousAt.comp (f := fun r : ℝ => crossingRotation N*(r:ℂ)) _ hut
    simpa only [Complex.ofReal_zero,mul_zero] using hf
  have hminus : ContinuousAt (fun r : ℝ => (Complex.log (-f (crossingRotation N*(r:ℂ)))).im+
      Real.pi+Real.pi/(N:ℝ)) 0 := by
    apply ContinuousAt.add_const
    apply ContinuousAt.add_const
    apply ContinuousAt.comp Complex.continuous_im.continuousAt
    apply ContinuousAt.clog hfut.neg
    change -f (crossingRotation N*(0:ℂ)) ∈ Complex.slitPlane
    simpa only [mul_zero] using hslit
  constructor
  · simpa [crossingRightLogValue,Complex.div_natCast_im,Complex.log_im] using
      hplus.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · have he : (fun r : ℝ => (crossingLeftLogValue N f r).im) =
        (fun r : ℝ => (Complex.log (-f (crossingRotation N*(r:ℂ)))).im+Real.pi+Real.pi/(N:ℝ)) := by
      funext r
      simp only [crossingLeftLogValue,Complex.add_im,Complex.div_natCast_im,
        Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
        Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
      ring
    rw [he]
    simpa only [Complex.ofReal_zero,mul_zero,Complex.log_im] using
      hminus.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

/-- Every actual branch vanishing at a singular parameter has the two
prescribed boundary phase limits. The maximal phase gives a positive real
actual root on the left, so that endpoint contributes no negative sign. -/
theorem exists_actual_singular_boundary_phases {n m : ℕ} (hm : m < n)
    {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hFr : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s))
    (hFzero : Tendsto F (𝓝[upperParameterPlane] (-(m:ℂ))) (𝓝 0)) :
    ∃ j : Fin (n-m), ∃ Aplus Aminus : ℝ → ℂ,
      (∀ᶠ r : ℝ in 𝓝[>] 0,
        Tendsto (upperStripRootLog F)
          (𝓝[upperParameterPlane] ((r^(n-m)-(m:ℝ):ℝ):ℂ)) (𝓝 (Aplus r)) ∧
        Tendsto (upperStripRootLog F)
          (𝓝[upperParameterPlane] ((-r^(n-m)-(m:ℝ):ℝ):ℂ)) (𝓝 (Aminus r))) ∧
      Tendsto (fun r : ℝ => (Aplus r).im) (𝓝[>] 0) (𝓝 (crossingGridPhase j)) ∧
      Tendsto (fun r : ℝ => (Aminus r).im) (𝓝[>] 0)
        (𝓝 (crossingGridPhase j+Real.pi/((n-m:ℕ):ℝ))) ∧
      (j.val+1=n-m → ∀ᶠ r : ℝ in 𝓝[>] 0,
        (upperBoundaryExtension F (((-r^(n-m)-(m:ℝ):ℝ):ℂ))).im=0 ∧
          0 < (upperBoundaryExtension F (((-r^(n-m)-(m:ℝ):ℝ):ℂ))).re) := by
  have hN : 0 < n-m := by omega
  obtain ⟨w,f,j,η,hη,hf,hf0,hw,hfr,hphase,hmatch⟩ :=
    exists_actual_singular_log_matching hm hF hFr hFzero
  have hslit : -f 0 ∈ Complex.slitPlane := by
    rw [hf0]
    exact neg_mem_slitPlane_of_power_eq_neg (crossingConstant_pos hm.le) hw
  have hlimits := singular_boundary_limits_of_log_matching hN hf hslit hη hmatch
  have hphases := crossing_log_value_phase_limits (N := n-m) hf.continuousAt hslit
  have hphase' : Complex.arg (-f 0)+Real.pi=crossingGridPhase j := by
    rw [hf0]
    exact hphase
  refine ⟨j,crossingRightLogValue (n-m) f,crossingLeftLogValue (n-m) f,
    hlimits.mono (fun _ hr => ⟨hr.1,hr.2.1⟩),?_,?_,?_⟩
  · simpa only [hphase'] using hphases.1
  · simpa only [hphase'] using hphases.2
  · intro hjmax
    have hw0 : w ≠ 0 := (crossingScaling_zero_root_simple hm
      ((crossingScaling_zero_isRoot_iff hm w).mpr hw)).1
    have hrot := crossing_rotation_mul_positive_of_maximal hN j hw0 hphase hjmax
    have hpos := crossing_germ_positive_on_negative_side hm hf hf0
      ((crossingScaling_zero_isRoot_iff hm w).mpr hw) hfr (crossingRotation_pow hN)
      hrot.1 hrot.2
    filter_upwards [hlimits,hpos] with r hr hp
    have he : upperBoundaryExtension F (((-r^(n-m)-(m:ℝ):ℝ):ℂ)) =
        crossingRotation (n-m)*(r:ℂ)*f (crossingRotation (n-m)*(r:ℂ)) :=
      extendFrom_eq (real_mem_closure_upperParameterPlane _) hr.2.2
    rwa [he]

end Laguerre
