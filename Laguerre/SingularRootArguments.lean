import Laguerre.SingularRootMatching
import Laguerre.RootParameterGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Exact phases at the singular root crossings

The normalized root argument lies in (0,2π). A negative real power
therefore selects one unique odd phase in the regular N-gon of crossing
roots. These are the phases used by the upper-half-plane continuation.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter Set
open scoped Topology

/-- A root of a negative real power cannot lie on the nonnegative axis. -/
theorem neg_mem_slitPlane_of_power_eq_neg {N : ℕ} {c : ℝ} (hc : 0 < c)
    {w : ℂ} (hw : w^N = -(c:ℂ)) : -w ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hi : w.im=0
  · left
    have hwreal : w=(w.re:ℂ) := by
      apply Complex.ext <;> simp [hi]
    have hp : w.re^N = -c := by
      have he : (w.re:ℂ)^N = -(c:ℂ) := by rw [← hwreal]; exact hw
      simpa only [← Complex.ofReal_pow,Complex.ofReal_re,
        Complex.neg_re] using congrArg Complex.re he
    have hre : w.re < 0 := by
      by_contra he
      have hnon := pow_nonneg (le_of_not_gt he) N
      linarith
    simpa only [Complex.neg_re] using neg_pos.mpr hre
  · right
    simpa only [Complex.neg_im,neg_ne_zero] using hi

/-- The positive argument at a crossing root is a unique odd grid phase. -/
theorem exists_unique_crossing_argument_index {N : ℕ} (hN : 0 < N)
    {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w^N = -(c:ℂ)) :
    ∃! j : Fin N,
      Complex.arg (-w)+Real.pi = ((2*((j:ℕ):ℝ)+1)*Real.pi)/(N:ℝ) := by
  have hslit := neg_mem_slitPlane_of_power_eq_neg hc hw
  have hw0 : -w ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hc0 : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  let L : ℂ := Complex.log (-w)+(Real.pi:ℂ)*Complex.I
  have hLexp : Complex.exp L=w := by
    dsimp [L]
    rw [Complex.exp_add,Complex.exp_log hw0,Complex.exp_pi_mul_I]
    ring
  have harglo : 0 < Complex.arg (-w)+Real.pi := by
    linarith [Complex.neg_pi_lt_arg (-w)]
  have harghi : Complex.arg (-w)+Real.pi < 2*Real.pi := by
    have hh : Complex.arg (-w) < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi (-w)) (Complex.slitPlane_arg_ne_pi hslit)
    linarith
  have he : Complex.exp ((N:ℂ)*L)=Complex.exp (Complex.log (-(c:ℂ))) := by
    rw [Complex.exp_nat_mul,hLexp,hw,Complex.exp_log (neg_ne_zero.mpr hc0)]
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hargc : Complex.arg (-(c:ℂ))=Real.pi := Complex.arg_eq_pi_iff.mpr
    ⟨by simpa only [Complex.neg_re,Complex.ofReal_re] using neg_neg_of_pos hc,by simp⟩
  have hkim : (N:ℝ)*(Complex.arg (-w)+Real.pi) =
      Real.pi+(k:ℝ)*(2*Real.pi) := by
    have hh := congrArg Complex.im hk
    simpa [L,Complex.mul_im,Complex.add_im,Complex.log_im,
      Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,Complex.I_re,mul_zero,zero_mul,mul_one,add_zero,zero_add,
      sub_zero,hargc] using hh
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hk0 : 0 ≤ k := by
    by_contra h
    have hkneg : k ≤ -1 := by omega
    have hknegR : (k:ℝ) ≤ -1 := by exact_mod_cast hkneg
    nlinarith [mul_pos hNR harglo,Real.pi_pos]
  have hkN : k < N := by
    by_contra h
    have hkge : (N:ℤ) ≤ k := le_of_not_gt h
    have hkgeR : (N:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkge
    nlinarith [mul_lt_mul_of_pos_left harghi hNR,Real.pi_pos]
  let j : Fin N := ⟨k.toNat,by omega⟩
  have hjR : ((j:ℕ):ℝ)=(k:ℝ) := by
    change (k.toNat:ℝ)=(k:ℝ)
    exact_mod_cast Int.toNat_of_nonneg hk0
  have hj : Complex.arg (-w)+Real.pi =
      ((2*((j:ℕ):ℝ)+1)*Real.pi)/(N:ℝ) := by
    apply (eq_div_iff hNR.ne').mpr
    rw [hjR]
    nlinarith only [hkim]
  refine ⟨j,hj,?_⟩
  intro i hi
  apply Fin.ext
  have hieq : ((i:ℕ):ℝ)=((j:ℕ):ℝ) := by
    have hh := ((eq_div_iff hNR.ne').mp hi).symm.trans ((eq_div_iff hNR.ne').mp hj)
    nlinarith [Real.pi_pos]
  exact_mod_cast hieq


/-- Actual singular matching with the scaled root equation and its simple-root
local uniqueness retained for reflection across the real parameter axis. -/
theorem exists_actual_simple_singular_root_matching {n m : ℕ} (hm : m < n)
    {F : ℂ → ℂ}
    (hF : ContinuousOn F {s : ℂ | 0 < s.im})
    (hFr : ∀ s : ℂ, 0 < s.im → (H n s).IsRoot (F s))
    (hFzero : Tendsto F (𝓝[{s : ℂ | 0 < s.im}] (-(m:ℂ))) (𝓝 0)) :
    ∃ w : ℂ, ∃ f : ℂ → ℂ, ∃ η : ℝ, 0 < η ∧
      AnalyticAt ℂ f 0 ∧ f 0 = w ∧
      w^(n-m) = -(crossingConstant n m:ℂ) ∧
      (∀ᶠ ρ in 𝓝 (0:ℂ), (crossingScaling n m ρ).IsRoot (f ρ)) ∧
      (∀ᶠ a : ℂ × ℂ in 𝓝 ((0:ℂ),w),
        (crossingScaling n m a.1).IsRoot a.2 ↔ a.2=f a.1) ∧
      ∀ δ : ℂ, 0 < δ.im → ‖δ‖ < η →
        F (δ-(m:ℂ)) =
          crossingRootScale (n-m) δ * f (crossingRootScale (n-m) δ) := by
  have hN : 0 < n-m := by omega
  obtain ⟨w,hw,hquot⟩ := exists_actual_singular_root_asymptotics hm hF hFr hFzero
  have hwr := (crossingScaling_zero_isRoot_iff hm w).mpr hw
  obtain ⟨hw0,hwd⟩ := crossingScaling_zero_root_simple hm hwr
  obtain ⟨f,hf,hf0,hfr,hfu⟩ := analytic_polynomial_root_branch
    (analyticAt_crossingScaling_eval n m (0,w)) hwr hwd
  let ρ : ℂ → ℂ := crossingRootScale (n-m)
  have hρt : Tendsto ρ (𝓝[{δ : ℂ | 0 < δ.im}] 0) (𝓝 0) :=
    (tendsto_crossingRootScale_zero hN).mono_left nhdsWithin_le_nhds
  have hp := hρt.prodMk_nhds hquot
  have hmatch : ∀ᶠ δ in 𝓝[{δ : ℂ | 0 < δ.im}] (0:ℂ),
      F (δ-(m:ℂ))=ρ δ*f (ρ δ) := by
    filter_upwards [hp.eventually hfu,self_mem_nhdsWithin] with δ hu hδ
    have hδ0 : δ ≠ 0 := by intro he; have hh : 0 < δ.im := hδ; simp [he] at hh
    have hρpow : (ρ δ)^(n-m)=δ := crossingRootScale_pow hN.ne' δ
    have hρ0 : ρ δ ≠ 0 := by
      intro he
      exact hδ0 (by rw [←hρpow,he,zero_pow hN.ne'])
    have hrealparam : 0 < (δ-(m:ℂ)).im := by simpa using hδ
    have hmul : ρ δ * (F (δ-(m:ℂ))/ρ δ)=F (δ-(m:ℂ)) := by field_simp
    have hr : (crossingScaling n m (ρ δ)).IsRoot (F (δ-(m:ℂ))/ρ δ) := by
      change (crossingScaling n m (ρ δ)).eval (F (δ-(m:ℂ))/ρ δ)=0
      apply (mul_eq_zero.mp (show (ρ δ)^(n-m) *
          (crossingScaling n m (ρ δ)).eval (F (δ-(m:ℂ))/ρ δ)=0 from ?_)).resolve_left
        (pow_ne_zero _ hρ0)
      rw [crossingScaling_eval,hρpow,hmul]
      exact (hFr _ hrealparam).eq_zero
    have he := hu.mp hr
    calc
      F (δ-(m:ℂ))=ρ δ*(F (δ-(m:ℂ))/ρ δ) := hmul.symm
      _ = ρ δ*f (ρ δ) := by rw [he]
  obtain ⟨η,hη,hηmatch⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hmatch)
  exact ⟨w,f,η,hη,hf,hf0,hw,hfr,hfu,fun δ hδ hd =>
    hηmatch (by simpa only [dist_zero_right] using hd) hδ⟩


/-- The midpoint of each crossing sector stays strictly inside the canonical
argument strip. -/
theorem crossing_midpoint_argument_bounds {N : ℕ} (hN : 0 < N) (j : Fin N) :
    0 < ((2*((j:ℕ):ℝ)+1)*Real.pi)/(N:ℝ)+Real.pi/(2*(N:ℝ)) ∧
      ((2*((j:ℕ):ℝ)+1)*Real.pi)/(N:ℝ)+Real.pi/(2*(N:ℝ)) < 2*Real.pi := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hj : ((j:ℕ):ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast j.isLt
  have he : ((2*((j:ℕ):ℝ)+1)*Real.pi)/(N:ℝ)+Real.pi/(2*(N:ℝ)) =
      ((4*((j:ℕ):ℝ)+3)*Real.pi)/(2*(N:ℝ)) := by field_simp; ring
  rw [he]
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 2*(N:ℝ))).mpr
    nlinarith [Real.pi_pos]

/-- The canonical root logarithm has one exact local expression throughout
the small upper parameter disc. In particular its crossing phases have no
undetermined integral period. -/
theorem exists_actual_singular_log_matching {n m : ℕ} (hm : m < n)
    {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hFr : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s))
    (hFzero : Tendsto F (𝓝[upperParameterPlane] (-(m:ℂ))) (𝓝 0)) :
    ∃ w : ℂ, ∃ f : ℂ → ℂ, ∃ j : Fin (n-m), ∃ η : ℝ, 0 < η ∧
      AnalyticAt ℂ f 0 ∧ f 0 = w ∧
      w^(n-m) = -(crossingConstant n m:ℂ) ∧
      (∀ᶠ ρ in 𝓝 (0:ℂ), (crossingScaling n m ρ).IsRoot (f ρ)) ∧
      Complex.arg (-w)+Real.pi =
        ((2*((j:ℕ):ℝ)+1)*Real.pi)/((n-m:ℕ):ℝ) ∧
      ∀ δ : ℂ, 0 < δ.im → ‖δ‖ < η →
        F (δ-(m:ℂ)) =
          crossingRootScale (n-m) δ * f (crossingRootScale (n-m) δ) ∧
        upperStripRootLog F (δ-(m:ℂ)) =
          Complex.log δ / ((n-m:ℕ):ℂ) +
            Complex.log (-f (crossingRootScale (n-m) δ)) +
              (Real.pi:ℂ)*Complex.I := by
  classical
  have hN : 0 < n-m := by omega
  have hNR : 0 < ((n-m:ℕ):ℝ) := by exact_mod_cast hN
  obtain ⟨w,f,ε,hε,hf,hf0,hw,hfr,hfu,hmatch⟩ :=
    exists_actual_simple_singular_root_matching hm hF.continuousOn
      (fun s hs => hFr s hs) hFzero
  obtain ⟨j,hj,_⟩ := exists_unique_crossing_argument_index hN (crossingConstant_pos hm.le) hw
  have hnegw := neg_mem_slitPlane_of_power_eq_neg (crossingConstant_pos hm.le) hw
  let ρ : ℂ → ℂ := crossingRootScale (n-m)
  have hρt : Tendsto ρ (𝓝 (0:ℂ)) (𝓝 0) := tendsto_crossingRootScale_zero hN
  have hlogf : ContinuousAt (fun v => Complex.log (-f v)) 0 :=
    (continuousAt_clog (by rwa [hf0])).comp hf.continuousAt.neg
  have hfn : ∀ᶠ v in 𝓝 (0:ℂ), ContinuousAt f v ∧ -f v ∈ Complex.slitPlane := by
    apply (hf.eventually_continuousAt).and
    apply hf.continuousAt.neg.tendsto.eventually
    apply Complex.isOpen_slitPlane.mem_nhds
    change -f 0 ∈ Complex.slitPlane
    rwa [hf0]
  obtain ⟨d,hd,hdnear⟩ := Metric.eventually_nhds_iff.mp (hρt.eventually hfn)
  let η : ℝ := min ε d
  have hη : 0 < η := lt_min hε hd
  let U : Set ℂ := upperParameterPlane ∩ Metric.ball 0 η
  have hU : IsPreconnected U :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball (0:ℂ) η)).isPreconnected
  have hnorm (δ : ℂ) (hδ : δ ∈ U) : ‖δ‖ < η := by
    simpa only [Metric.mem_ball,dist_zero_right] using hδ.2
  have hnear (δ : ℂ) (hδ : δ ∈ U) :
      ContinuousAt f (ρ δ) ∧ -f (ρ δ) ∈ Complex.slitPlane :=
    hdnear (by simpa only [dist_zero_right] using (hnorm δ hδ).trans_le (min_le_right ε d))
  have hδslit (δ : ℂ) (hδ : δ ∈ U) : δ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hδ.1.ne')
  have hpupper (δ : ℂ) (hδ : δ ∈ U) : δ-(m:ℂ) ∈ upperParameterPlane := by
    change 0 < (δ-(m:ℂ)).im
    simpa [upperParameterPlane] using hδ.1
  have hρc : ContinuousOn ρ U := fun δ hδ =>
    (continuousAt_cpow_const (hδslit δ hδ)).continuousWithinAt
  have hfc : ContinuousOn (fun δ => f (ρ δ)) U := fun δ hδ =>
    (hnear δ hδ).1.comp_continuousWithinAt (hρc δ hδ)
  let K : ℂ → ℂ := fun δ =>
    Complex.log δ / ((n-m:ℕ):ℂ) + Complex.log (-f (ρ δ)) + (Real.pi:ℂ)*Complex.I
  have hlogδc : ContinuousOn Complex.log U := fun δ hδ =>
    (continuousAt_clog (hδslit δ hδ)).continuousWithinAt
  have hlogfc : ContinuousOn (fun δ => Complex.log (-f (ρ δ))) U := fun δ hδ =>
    (hfc.neg δ hδ).clog (hnear δ hδ).2
  have hKc : ContinuousOn K U :=
    ((hlogδc.div_const _).add hlogfc).add continuousOn_const
  have hKexp (δ : ℂ) (hδ : δ ∈ U) : Complex.exp (K δ)=F (δ-(m:ℂ)) := by
    have hpe : Complex.exp (Complex.log δ / ((n-m:ℕ):ℂ))=ρ δ := by
      dsimp [ρ,crossingRootScale]
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (hδslit δ hδ))]
      rfl
    dsimp [K]
    rw [Complex.exp_add,Complex.exp_add,hpe,
      Complex.exp_log (Complex.slitPlane_ne_zero (hnear δ hδ).2),Complex.exp_pi_mul_I]
    calc
      ρ δ * -f (ρ δ) * -1 = ρ δ*f (ρ δ) := by ring
      _ = F (δ-(m:ℂ)) :=
        (hmatch δ hδ.1 ((hnorm δ hδ).trans_le (min_le_left ε d))).symm
  obtain ⟨hLa,hLspec⟩ := upperStripRootLog_spec hF hFr
  have hLc : ContinuousOn (fun δ : ℂ => upperStripRootLog F (δ-(m:ℂ))) U :=
    hLa.continuousOn.comp (continuous_id.sub continuous_const).continuousOn hpupper
  have hkim (δ : ℂ) : (K δ).im =
      Complex.arg δ / ((n-m:ℕ):ℝ) + (Complex.log (-f (ρ δ))).im + Real.pi := by
    simp [K,Complex.div_natCast_im,Complex.log_im]
  let T : ℝ → ℝ := fun r =>
    (Complex.log (-f (ρ ((r:ℂ)*Complex.I)))).im+Real.pi+Real.pi/(2*((n-m:ℕ):ℝ))
  have hlin : Tendsto (fun r : ℝ => (r:ℂ)*Complex.I) (𝓝 0) (𝓝 (0:ℂ)) := by
    simpa using (Complex.continuous_ofReal.mul_const Complex.I).tendsto (0:ℝ)
  have hT : Tendsto T (𝓝 (0:ℝ))
      (𝓝 (Complex.arg (-w)+Real.pi+Real.pi/(2*((n-m:ℕ):ℝ)))) := by
    have hh := hlogf.tendsto.comp (hρt.comp hlin)
    have hi := (Complex.continuous_im.tendsto _).comp hh
    simpa only [T,hf0,Complex.log_im,Function.comp_def] using
      (hi.add (tendsto_const_nhds (x := Real.pi))).add
        (tendsto_const_nhds (x := Real.pi/(2*((n-m:ℕ):ℝ))))
  have hTbounds : 0 < Complex.arg (-w)+Real.pi+Real.pi/(2*((n-m:ℕ):ℝ)) ∧
      Complex.arg (-w)+Real.pi+Real.pi/(2*((n-m:ℕ):ℝ)) < 2*Real.pi := by
    rw [hj]
    exact crossing_midpoint_argument_bounds hN j
  obtain ⟨σ,hσ,hσT⟩ := Metric.eventually_nhds_iff.mp
    (hT.eventually (isOpen_Ioo.mem_nhds hTbounds))
  let r : ℝ := min η σ/2
  have hr : 0 < r := by dsimp [r]; exact div_pos (lt_min hη hσ) (by norm_num)
  have hrη : r < η := by
    have hh : r < min η σ := by dsimp [r]; linarith [lt_min hη hσ]
    exact hh.trans_le (min_le_left _ _)
  have hrσ : r < σ := by
    have hh : r < min η σ := by dsimp [r]; linarith [lt_min hη hσ]
    exact hh.trans_le (min_le_right _ _)
  let δ₀ : ℂ := (r:ℂ)*Complex.I
  have hδ₀ : δ₀ ∈ U := by
    constructor
    · change 0 < δ₀.im
      simpa [δ₀] using hr
    · simpa [δ₀,Metric.mem_ball,Complex.norm_real,Real.norm_of_nonneg hr.le] using hrη
  have hδarg : Complex.arg δ₀=Real.pi/2 := Complex.arg_eq_pi_div_two_iff.mpr
    ⟨by simp [δ₀],by simpa [δ₀] using hr⟩
  have hKbase : 0 < (K δ₀).im ∧ (K δ₀).im < 2*Real.pi := by
    have hh := hσT (y := r) (by simpa [Real.dist_eq,abs_of_pos hr] using hrσ)
    have he : (K δ₀).im=T r := by
      rw [hkim,hδarg]
      dsimp [T,δ₀]
      rw [div_div]
      ring
    rwa [he]
  have hbase : upperStripRootLog F (δ₀-(m:ℂ))=K δ₀ := by
    have hleft : -Real.pi < (K δ₀-(Real.pi:ℂ)*Complex.I).im := by
      simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
        Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
      linarith [hKbase.1]
    have hright : (K δ₀-(Real.pi:ℂ)*Complex.I).im ≤ Real.pi := by
      simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
        Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
      linarith [hKbase.2]
    have he : Complex.exp (K δ₀-(Real.pi:ℂ)*Complex.I)=-F (δ₀-(m:ℂ)) := by
      rw [Complex.exp_sub,hKexp δ₀ hδ₀,Complex.exp_pi_mul_I]
      norm_num [div_eq_mul_inv]
    dsimp [upperStripRootLog]
    rw [←he,Complex.log_exp hleft hright]
    ring
  have hEq := Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hU hLc hKc
    (show EqOn
      ((fun z : ℂ => (⟨Complex.exp z,Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ∘
        (fun δ : ℂ => upperStripRootLog F (δ-(m:ℂ))))
      ((fun z : ℂ => (⟨Complex.exp z,Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ∘ K) U from ?_)
    hδ₀ hbase
  · refine ⟨w,f,j,η,hη,hf,hf0,hw,hfr,hj,?_⟩
    intro δ hδ hd
    have hδU : δ ∈ U := ⟨hδ,by simpa only [Metric.mem_ball,dist_zero_right] using hd⟩
    exact ⟨hmatch δ hδ (hd.trans_le (min_le_left ε d)),hEq hδU⟩
  · intro δ hδ
    apply Subtype.ext
    change Complex.exp (upperStripRootLog F (δ-(m:ℂ)))=Complex.exp (K δ)
    rw [(hLspec _ (hpupper δ hδ)).1,hKexp δ hδ]

end Laguerre
