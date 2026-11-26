import Laguerre.CrossingPhaseSigns
import Laguerre.RootModulusBoundaryFormula
import Laguerre.ResidualCrossingGerm
import Laguerre.RootBoundaryInduction
import Laguerre.SingularRootBoundaryPhases

/-!
# Actual local crossing signs for normalized root moduli

The proof combines the finite canonical-log boundary values, their exact
crossing phases, and positivity of the maximal and residual germs. All
phase data are constructed from actual Laguerre root branches.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

private structure CrossingPhasePacket (m N : ℕ) (F : ℂ → ℂ) where
  rightLog : ℝ → ℂ
  leftLog : ℝ → ℂ
  rightPhase : ℝ
  leftPhase : ℝ
  log_limits : ∀ᶠ r : ℝ in 𝓝[>] 0,
    Tendsto (upperStripRootLog F) (𝓝[upperParameterPlane] ((r^N-(m:ℝ):ℝ):ℂ))
      (𝓝 (rightLog r)) ∧
    Tendsto (upperStripRootLog F) (𝓝[upperParameterPlane] ((-r^N-(m:ℝ):ℝ):ℂ))
      (𝓝 (leftLog r))
  right_tendsto : Tendsto (fun r => (rightLog r).im) (𝓝[>] (0:ℝ)) (𝓝 rightPhase)
  left_tendsto : Tendsto (fun r => (leftLog r).im) (𝓝[>] (0:ℝ)) (𝓝 leftPhase)
  kind :
    (∃ j : Fin N, rightPhase=crossingGridPhase j ∧
      leftPhase=crossingGridPhase j+Real.pi/N ∧
      (j.val+1=N → ∀ᶠ r : ℝ in 𝓝[>] 0,
        (upperBoundaryExtension F ((-r^N-(m:ℝ):ℝ):ℂ)).im=0 ∧
        0 < (upperBoundaryExtension F ((-r^N-(m:ℝ):ℝ):ℂ)).re)) ∨
    ((rightPhase=0 ∨ rightPhase=2*Real.pi) ∧ leftPhase=rightPhase ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (upperBoundaryExtension F ((-r^N-(m:ℝ):ℝ):ℂ)).im=0 ∧
        0 < (upperBoundaryExtension F ((-r^N-(m:ℝ):ℝ):ℂ)).re)

private theorem crossing_power_tendsto_zero {N : ℕ} (hN : 0 < N) :
    Tendsto (fun r : ℝ => r^N) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
  simpa only [id_eq,zero_pow hN.ne'] using!
    ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).pow N)

private theorem crossing_power_eventually_unit {N : ℕ} (hN : 0 < N) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r^N ∧ r^N < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (crossing_power_tendsto_zero hN).eventually (Iio_mem_nhds zero_lt_one)] with r hr hpow
  exact ⟨pow_pos hr N,hpow⟩

private theorem residual_crossing_phase_packet {n m N : ℕ} (hN : 0 < N)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hroot : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s))
    {r : ℝ} (hr : 0 < r) (hwr : (H n (-(m:ℂ))).IsRoot (r:ℂ))
    (hlim : Tendsto F (𝓝[upperParameterPlane] (-(m:ℂ))) (𝓝 (r:ℂ))) :
    Nonempty (CrossingPhasePacket m N F) := by
  have hwr' : (H n ((-(m:ℝ):ℝ):ℂ)).IsRoot (r:ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_natCast] using hwr
  have hlim' : Tendsto F (𝓝[upperParameterPlane] ((-(m:ℝ):ℝ):ℂ)) (𝓝 (r:ℂ)) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_natCast] using hlim
  obtain ⟨g,B,hga,hBa,hgt,hBt,hgr,hmatch,hphase,hnear⟩ :=
    exists_positive_residual_crossing_germ (n := n) (F := F) (r := r) (t := -(m:ℝ)) hF hroot hr hwr' hlim'
  have htR : Tendsto (fun x : ℝ => x^N-(m:ℝ)) (𝓝[>] 0) (𝓝 (-(m:ℝ))) := by
    simpa only [zero_sub] using! (crossing_power_tendsto_zero hN).sub_const (m:ℝ)
  have htL : Tendsto (fun x : ℝ => -x^N-(m:ℝ)) (𝓝[>] 0) (𝓝 (-(m:ℝ))) := by
    simpa only [neg_zero,zero_sub] using! (crossing_power_tendsto_zero hN).neg.sub_const (m:ℝ)
  have hR := htR.eventually hnear
  have hL := htL.eventually hnear
  refine ⟨{
    rightLog := fun x => B ((x^N-(m:ℝ):ℝ):ℂ)
    leftLog := fun x => B ((-x^N-(m:ℝ):ℝ):ℂ)
    rightPhase := (B ((-(m:ℝ):ℝ):ℂ)).im
    leftPhase := (B ((-(m:ℝ):ℝ):ℂ)).im
    log_limits := ?_
    right_tendsto := ?_
    left_tendsto := ?_
    kind := Or.inr ⟨hphase,rfl,?_⟩ }⟩
  · filter_upwards [hR,hL] with x hxR hxL
    exact ⟨hxR.2.2.2.2,hxL.2.2.2.2⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [hR] with x hx
    exact hx.2.2.1.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [hL] with x hx
    exact hx.2.2.1.symm
  · filter_upwards [hL] with x hx
    have he : upperBoundaryExtension F ((-x^N-(m:ℝ):ℝ):ℂ)=
        g ((-x^N-(m:ℝ):ℝ):ℂ) :=
      extendFrom_eq (real_mem_closure_upperParameterPlane _) hx.2.2.2.1
    rw [he]
    exact ⟨hx.1,hx.2.1⟩

private theorem crossing_sign_of_phase_packets {n m N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {F G Q : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (hQ : AnalyticOnNhd ℂ Q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
      (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s)
    (hm : ∀ x : ℝ, 0 < x → Q x=(‖F x‖:ℂ))
    (P : CrossingPhasePacket m N F) (R : CrossingPhasePacket m N G)
    (hprevious : ∀ x ∈ Ioo (-(m:ℝ)) (1-(m:ℝ)),
      0 ≤ (upperBoundaryExtension Q x).im) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 ≤ (upperBoundaryExtension Q ((-r^N-(m:ℝ):ℝ):ℂ)).im := by
  have hformula {x : ℝ} {a b : ℂ}
      (hFa : Tendsto (upperStripRootLog F) (𝓝[upperParameterPlane] (x:ℂ)) (𝓝 a))
      (hGb : Tendsto (upperStripRootLog G) (𝓝[upperParameterPlane] (x:ℂ)) (𝓝 b)) :=
    upperBoundaryExtension_modulus_eq_of_log_limits hF hG hQ.continuousOn
      (fun s hs => (hr s hs).1) (fun s hs => (hr s hs).2.1)
      (fun s hs => (hr s hs).2.2.2) (by simpa using hm 1 zero_lt_one) hFa hGb
  have hrightFormula : ∀ᶠ r : ℝ in 𝓝[>] 0,
      upperBoundaryExtension Q ((r^N-(m:ℝ):ℝ):ℂ)=
      Complex.exp ((P.rightLog r+R.rightLog r-2*Real.pi*Complex.I)/2) := by
    filter_upwards [P.log_limits,R.log_limits] with r hp hr
    exact hformula hp.1 hr.1
  have hleftFormula : ∀ᶠ r : ℝ in 𝓝[>] 0,
      upperBoundaryExtension Q ((-r^N-(m:ℝ):ℝ):ℂ)=
      Complex.exp ((P.leftLog r+R.leftLog r-2*Real.pi*Complex.I)/2) := by
    filter_upwards [P.log_limits,R.log_limits] with r hp hr
    exact hformula hp.2 hr.2
  have hrightSign : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 ≤ (upperBoundaryExtension Q ((r^N-(m:ℝ):ℝ):ℂ)).im := by
    filter_upwards [crossing_power_eventually_unit hN] with r hr
    apply hprevious
    constructor <;> linarith [hr.1,hr.2]
  have hsin := sin_half_phase_limit_nonneg (P.right_tendsto.add R.right_tendsto)
    hrightFormula hrightSign
  have hsub : upperParameterPlane ⊆ Complex.slitPlane :=
    fun _ hs => Complex.mem_slitPlane_iff.mpr (Or.inr hs.ne')
  have hsq (x : ℝ) : (upperBoundaryExtension Q x)^2=
      upperBoundaryExtension F x*upperBoundaryExtension G x :=
    upperBoundaryExtension_modulus_sq hn
      (hF.continuousOn.mono hsub) (hG.continuousOn.mono hsub) (hQ.continuousOn.mono hsub)
      (fun s hs => ⟨(hr s (hsub hs)).1,(hr s (hsub hs)).2.1⟩)
      (fun s hs => (hr s (hsub hs)).2.2.2) x (by simp [closedUpperParameterPlane])
  have hpositive
      (hp : ∀ᶠ r : ℝ in 𝓝[>] 0,
        (upperBoundaryExtension F ((-r^N-(m:ℝ):ℝ):ℂ)).im=0 ∧
        0 < (upperBoundaryExtension F ((-r^N-(m:ℝ):ℝ):ℂ)).re)
      (hg : ∀ᶠ r : ℝ in 𝓝[>] 0,
        (upperBoundaryExtension G ((-r^N-(m:ℝ):ℝ):ℂ)).im=0 ∧
        0 < (upperBoundaryExtension G ((-r^N-(m:ℝ):ℝ):ℂ)).re) :
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 ≤ (upperBoundaryExtension Q ((-r^N-(m:ℝ):ℝ):ℂ)).im := by
    filter_upwards [hp,hg] with r hpr hgr
    exact (im_eq_zero_of_sq_eq_nonnegative_product (hsq _) hpr.1 hgr.1 hpr.2.le hgr.2.le).ge
  have hstrict (hlo : 2*Real.pi < P.leftPhase+R.leftPhase)
      (hhi : P.leftPhase+R.leftPhase < 4*Real.pi) :
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 ≤ (upperBoundaryExtension Q ((-r^N-(m:ℝ):ℝ):ℂ)).im :=
    (eventually_modulus_im_pos_of_argument_sum_limit
      (P.left_tendsto.add R.left_tendsto) hleftFormula hlo hhi).mono (fun _ h => h.le)
  rcases P.kind with ⟨j,hjR,hjL,hjpos⟩ | ⟨hb,hbL,hbpos⟩
  · rcases R.kind with ⟨k,hkR,hkL,hkpos⟩ | ⟨hc,hcL,hcpos⟩
    · by_cases hmax : j.val+1=N ∧ k.val+1=N
      · exact hpositive (hjpos hmax.1) (hkpos hmax.2)
      · have hbds := crossing_pair_left_phase_strict hN j k
          (by simpa only [hjR,hkR] using hsin) hmax
        exact hstrict (by simpa only [hjL,hkL] using hbds.1)
          (by simpa only [hjL,hkL] using hbds.2)
    · by_cases hmax : j.val+1=N
      · exact hpositive (hjpos hmax) hcpos
      · have hbds := crossing_single_left_phase_strict hN j hc
          (by simpa only [hjR] using hsin) hmax
        exact hstrict (by simpa only [hjL,hcL] using hbds.1)
          (by simpa only [hjL,hcL] using hbds.2)
  · rcases R.kind with ⟨k,hkR,hkL,hkpos⟩ | ⟨hc,hcL,hcpos⟩
    · by_cases hmax : k.val+1=N
      · exact hpositive hbpos (hkpos hmax)
      · have hbds := crossing_single_left_phase_strict hN k hb
          (by simpa only [hkR,add_comm] using hsin) hmax
        exact hstrict (by simpa only [hbL,hkL,add_comm] using hbds.1)
          (by simpa only [hbL,hkL,add_comm] using hbds.2)
    · exact hpositive hbpos hcpos

private theorem actual_crossing_phase_packet {n m : ℕ} (hm : m < n)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hFr : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s)) :
    Nonempty (CrossingPhasePacket m (n-m) F) := by
  have hn : 0 < n := by omega
  have hN : 0 < n-m := by omega
  obtain ⟨z,hz,hzlim⟩ := exists_upper_boundary_root_limit hn hF.continuousOn hFr (-(m:ℝ))
  have hz' : (H n (-(m:ℂ))).IsRoot z := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_natCast] using hz
  have hlim' : Tendsto F (𝓝[upperParameterPlane] (-(m:ℂ))) (𝓝 z) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_natCast] using hzlim
  by_cases hz0 : z=0
  · obtain ⟨j,Aplus,Aminus,hlimits,hplus,hminus,hpos⟩ :=
      exists_actual_singular_boundary_phases hm hF hFr (by simpa only [hz0] using hlim')
    exact ⟨{
      rightLog := Aplus
      leftLog := Aminus
      rightPhase := crossingGridPhase j
      leftPhase := crossingGridPhase j+Real.pi/((n-m:ℕ):ℝ)
      log_limits := hlimits
      right_tendsto := hplus
      left_tendsto := hminus
      kind := Or.inl ⟨j,rfl,rfl,hpos⟩ }⟩
  · have hnonnegative := root_nonnegative_of_negative_integer hm.le hz'
    have hre0 : z.re ≠ 0 := by
      intro he
      exact hz0 (Complex.ext he hnonnegative.1)
    have hre : 0 < z.re := lt_of_le_of_ne hnonnegative.2 hre0.symm
    have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hnonnegative.1)
    apply residual_crossing_phase_packet (n := n) (m := m) (N := n-m) hN hF hFr hre
    · rw [←he]
      exact hz'
    · rw [←he]
      exact hlim'

/-- Every normalized actual holomorphic root modulus supplies the required
local crossing signs. All singular and residual phase data are constructed
inside the proof; no boundary labels, phase signs, or matching inputs remain. -/
theorem rootModulusCrossingSignSamples (n : ℕ) : RootModulusCrossingSignSamples n := by
  intro F G Q hF hG hQ hr hmod m hm0 hmn hprevious
  have hn : 0 < n := hm0.trans hmn
  let k : ℕ := m-1
  have hkadd : k+1=m := by dsimp [k]; omega
  have hkn : k < n := by dsimp [k]; omega
  have hN : 0 < n-k := by omega
  have hkreal : (k:ℝ)+1=m := by exact_mod_cast hkadd
  have hsub : upperParameterPlane ⊆ Complex.slitPlane :=
    fun _ hs => Complex.mem_slitPlane_iff.mpr (Or.inr hs.ne')
  obtain ⟨P⟩ := actual_crossing_phase_packet hkn (hF.mono hsub)
    (fun s hs => (hr s (hsub hs)).1)
  obtain ⟨R⟩ := actual_crossing_phase_packet hkn (hG.mono hsub)
    (fun s hs => (hr s (hsub hs)).2.1)
  have hprevious' : ∀ x ∈ Ioo (-(k:ℝ)) (1-(k:ℝ)),
      0 ≤ (upperBoundaryExtension Q x).im := by
    intro x hx
    apply hprevious
    constructor <;> linarith [hx.1,hx.2]
  have hsign := crossing_sign_of_phase_packets hn hN hF hG hQ hr hmod P R hprevious'
  have hinterval : ∀ᶠ r : ℝ in 𝓝[>] 0,
      -r^(n-k)-(k:ℝ) ∈ Ioo (-(m:ℝ)) (1-(m:ℝ)) := by
    filter_upwards [crossing_power_eventually_unit hN] with r hr
    constructor <;> linarith [hr.1,hr.2]
  obtain ⟨r,hrsign,hrinterval⟩ := (hsign.and hinterval).exists
  exact ⟨-r^(n-k)-(k:ℝ),hrinterval,hrsign⟩

end Laguerre
