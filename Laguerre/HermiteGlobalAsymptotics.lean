import Laguerre.HermiteModulusReal
import Laguerre.RootModulusContinuation
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Global Hermite modulus asymptotics on the slit plane

The actual global root branches and their normalized holomorphic modulus
are identified with the local Hermite germs on a connected right half-disc.
The principal inverse square root maps every approach to infinity in the
slit plane into that domain. Consequently the complex asymptotic constant
belongs to the global modulus itself.

The construction uses the covering-space uniqueness of actual Laguerre
roots and continuity to fix the square-root sign. No global matching
condition is assumed. The final filter is `cocompact ℂ ⊓ 𝓟 slitPlane`, so the
limit includes approaches arbitrarily close to either bank of the slit.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter Set
open scoped Topology

/-- The inverse-square change of parameter maps the right half-plane
into the slit plane. -/
theorem inv_sq_mem_slitPlane_of_re_pos {v : ℂ} (hv : 0 < v.re) :
    (v⁻¹)^2 ∈ Complex.slitPlane := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hi : 0 < (v⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hv (Complex.normSq_pos.mpr hv0)
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (v⁻¹).im = 0
  · left
    simp only [pow_two, mul_re, him, mul_zero, sub_zero]
    positivity
  · right
    simp only [pow_two, mul_im]
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hi.ne') him using 1; ring

/-- A connected pullback domain has unique continuous Laguerre roots. -/
theorem continuousOn_root_branch_unique {n : ℕ} (hn : 0 < n)
    {U : Set ℂ} (hU : IsPreconnected U) {p f g : ℂ → ℂ}
    (hp : ContinuousOn p U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hreg : ∀ v ∈ U, IsRegularRootParameter n (p v))
    (hfr : ∀ v ∈ U, (H n (p v)).IsRoot (f v))
    (hgr : ∀ v ∈ U, (H n (p v)).IsRoot (g v))
    {v₀ : ℂ} (hv₀ : v₀ ∈ U) (he : f v₀ = g v₀) : EqOn f g U := by
  let := Subtype.preconnectedSpace hU
  have h := continuous_root_branch_unique (A := U) hn
    (continuousOn_iff_continuous_domRestrict.mp hp)
    (fun v => hreg v.val v.property)
    (continuousOn_iff_continuous_domRestrict.mp hf)
    (continuousOn_iff_continuous_domRestrict.mp hg)
    (fun v => hfr v.val v.property) (fun v => hgr v.val v.property)
    ⟨v₀,hv₀⟩ he
  exact fun v hv => congr_fun h ⟨v,hv⟩

/-- The connected local domain corresponding to the slit parameter plane
under the inverse-square change of variable. -/
def hermiteRightHalfDisc (ε : ℝ) : Set ℂ :=
  {v | 0 < v.re} ∩ Metric.ball 0 ε

theorem hermiteRightHalfDisc_preconnected (ε : ℝ) :
    IsPreconnected (hermiteRightHalfDisc ε) :=
  ((convex_halfSpace_re_gt 0).inter (convex_ball (0:ℂ) ε)).isPreconnected

/-- The Hermite root germ without its centering and normalization. -/
def hermiteUncentered (f : ℂ → ℂ) (v : ℂ) : ℂ :=
  f v/v-(v⁻¹)^2

/-- A local Hermite germ agrees with actual global root and modulus
branches on an entire right half-disc. -/
theorem exists_global_hermite_modulus_matching {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) :
    ∃ f F G Q : ℂ → ℂ, ∃ ε : ℝ, 0 < ε ∧
      AnalyticAt ℂ f 0 ∧ f 0 = z ∧
      AnalyticOnNhd ℂ F Complex.slitPlane ∧
      AnalyticOnNhd ℂ G Complex.slitPlane ∧
      AnalyticOnNhd ℂ Q Complex.slitPlane ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
        (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s) ∧
      (∀ s : ℝ, 0 < s → Q s = (‖F s‖:ℂ)) ∧
      (∀ v ∈ hermiteRightHalfDisc ε,
        F ((v⁻¹)^2)=hermiteUncentered f v ∧
        G ((v⁻¹)^2)=hermiteUncentered f (-v) ∧
        Q ((v⁻¹)^2)=hermiteModulusGerm f v/v^2) ∧
      Tendsto (fun v => (hermiteModulusGerm f v-1)/v^2) (𝓝[≠] (0:ℂ))
        (𝓝 ((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ)) := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n=0 := by omega
    simp [hn0] at hz
  obtain ⟨f,hf,hf0,hfr,_,_,hlim⟩ := exists_hermite_modulus_germ hz
  have hr : ∀ᶠ v in 𝓝 (0:ℂ), (hermiteScaling n v).IsRoot (f v) :=
    hfr.mono (fun _ h => h.1)
  have hloc : ∀ᶠ v in 𝓝 (0:ℂ), ContinuousAt f v ∧
      (hermiteScaling n v).IsRoot (f v) ∧
      ContinuousAt (hermiteModulusGerm f) v ∧
      (hermiteModulusGerm f v)^2=hermitePairProduct f v := by
    filter_upwards [hf.eventually_continuousAt,hr,
      (analyticAt_hermiteModulusGerm hf).eventually_continuousAt,
      hermiteModulusGerm_sq hf] with v hv hvr hvc hvs
    exact ⟨hv,hvr,hvc,hvs⟩
  obtain ⟨δ,hδ,hδloc⟩ := Metric.eventually_nhds_iff.mp hloc
  have hrloc := (hermite_uncentered_pair_conjugate hz hf hf0 hr).and
    (hermiteModulusGerm_eq_norm_real hz hf hf0 hr)
  obtain ⟨η,hη,hηloc⟩ := Metric.eventually_nhds_iff.mp hrloc
  let ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  let v₀ : ℝ := ε/2
  have hv₀ : 0 < v₀ := by dsimp [v₀]; positivity
  have hv₀ε : v₀ < ε := by dsimp [v₀]; linarith
  have hbaseδ : dist (v₀:ℂ) 0 < δ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hv₀.le] using
      (hv₀ε.trans_le (min_le_left δ η))
  have hbaseη : dist v₀ 0 < η := by
    simpa [Real.dist_eq, abs_of_nonneg hv₀.le] using
      (hv₀ε.trans_le (min_le_right δ η))
  have hv₀C : (v₀:ℂ) ≠ 0 := by exact_mod_cast hv₀.ne'
  let s₀ : ℝ := (v₀⁻¹)^2
  have hs₀ : 0 < s₀ := by dsimp [s₀]; positivity
  have hs₀C : (s₀:ℂ)=((v₀:ℂ)⁻¹)^2 := by simp [s₀]
  have hα₀ : (H n (s₀:ℂ)).IsRoot (hermiteUncentered f (v₀:ℂ)) := by
    rw [hs₀C]
    exact (hermiteScaling_isRoot_iff hv₀C).mp (hδloc hbaseδ).2.1
  obtain ⟨F,G,Q,hF,hG,hQ,hF₀,hG₀,hFGQ,hQreal⟩ :=
    exists_holomorphic_root_modulus hn hs₀ hα₀
  let U := hermiteRightHalfDisc ε
  have hU : IsPreconnected U := hermiteRightHalfDisc_preconnected ε
  have hnorm {v : ℂ} (hv : v ∈ U) : ‖v‖ < δ := by
    have h : ‖v‖ < ε := by simpa [U,hermiteRightHalfDisc,Metric.mem_ball] using hv.2
    exact h.trans_le (min_le_left δ η)
  have hzero {v : ℂ} (hv : v ∈ U) : v ≠ 0 := by
    intro h
    have hpos := hv.1
    simp [h] at hpos
  have hparam {v : ℂ} (hv : v ∈ U) : (v⁻¹)^2 ∈ Complex.slitPlane :=
    inv_sq_mem_slitPlane_of_re_pos hv.1
  have hp : ContinuousOn (fun v : ℂ => (v⁻¹)^2) U :=
    (continuousOn_id.inv₀ (fun _ hv => hzero hv)).pow 2
  have hfc : ContinuousOn f U := fun v hv =>
    (hδloc (by simpa using hnorm hv)).1.continuousWithinAt
  have hfnc : ContinuousOn (fun v => f (-v)) U := by
    intro v hv
    have hh := (hδloc (by simpa using hnorm hv : dist (-v) 0 < δ)).1
    exact (hh.comp continuousAt_id.neg).continuousWithinAt
  have hαc : ContinuousOn (hermiteUncentered f) U :=
    (hfc.div continuousOn_id (fun _ hv => hzero hv)).sub hp
  have hβc : ContinuousOn (fun v => hermiteUncentered f (-v)) U := by
    simpa only [hermiteUncentered, inv_neg, neg_sq] using!
      (hfnc.div continuousOn_id.neg (fun _ hv => neg_ne_zero.mpr (hzero hv))).sub hp
  have hqraw : ContinuousOn (hermiteModulusGerm f) U := fun v hv =>
    (hδloc (by simpa using hnorm hv)).2.2.1.continuousWithinAt
  have hqc : ContinuousOn (fun v => hermiteModulusGerm f v/v^2) U :=
    hqraw.div (continuousOn_id.pow 2) (fun _ hv => pow_ne_zero _ (hzero hv))
  have hαr (v : ℂ) (hv : v ∈ U) : (H n ((v⁻¹)^2)).IsRoot (hermiteUncentered f v) :=
    (hermiteScaling_isRoot_iff (hzero hv)).mp (hδloc (by simpa using hnorm hv)).2.1
  have hβr (v : ℂ) (hv : v ∈ U) :
      (H n ((v⁻¹)^2)).IsRoot (hermiteUncentered f (-v)) := by
    have hh := (hermiteScaling_isRoot_iff (neg_ne_zero.mpr (hzero hv))).mp
      (hδloc (by simpa using hnorm hv : dist (-v) 0 < δ)).2.1
    simpa only [hermiteUncentered, inv_neg, neg_sq] using hh
  have hv₀U : (v₀:ℂ) ∈ U := by
    refine ⟨by simpa using hv₀,?_⟩
    simpa [Metric.mem_ball,Complex.norm_real,Real.norm_of_nonneg hv₀.le] using hv₀ε
  have hFeq : EqOn (fun v => F ((v⁻¹)^2)) (hermiteUncentered f) U :=
    continuousOn_root_branch_unique hn hU hp
      (hF.continuousOn.comp hp (fun _ hv => hparam hv)) hαc
      (fun _ hv => isRegularRootParameter_of_mem_slitPlane n (hparam hv))
      (fun _ hv => (hFGQ _ (hparam hv)).1) hαr hv₀U (by rwa [← hs₀C])
  have hGeq : EqOn (fun v => G ((v⁻¹)^2)) (fun v => hermiteUncentered f (-v)) U := by
    apply continuousOn_root_branch_unique hn hU hp
      (hG.continuousOn.comp hp (fun _ hv => hparam hv)) hβc
      (fun _ hv => isRegularRootParameter_of_mem_slitPlane n (hparam hv))
      (fun _ hv => (hFGQ _ (hparam hv)).2.1) hβr hv₀U
    change G (((v₀:ℂ)⁻¹)^2) = _
    rw [← hs₀C,hG₀]
    exact (hηloc hbaseη).1.symm
  have hqbase : Q (((v₀:ℂ)⁻¹)^2)=hermiteModulusGerm f (v₀:ℂ)/(v₀:ℂ)^2 := by
    rw [← hs₀C,hQreal s₀ hs₀,hF₀]
    have hQ₀ := (hηloc hbaseη).2
    have he : hermiteUncentered f (v₀:ℂ) =
        -(1-(v₀:ℂ)*f (v₀:ℂ))/(v₀:ℂ)^2 := by
      dsimp [hermiteUncentered]
      field_simp
      ring
    rw [hQ₀,he,norm_div,norm_neg,norm_pow,Complex.norm_real]
    simp only [Real.norm_eq_abs,sq_abs,ofReal_div,ofReal_pow]
  have hQeq : EqOn (fun v => Q ((v⁻¹)^2))
      (fun v => hermiteModulusGerm f v/v^2) U := by
    apply hU.eq_of_sq_eq (hQ.continuousOn.comp hp (fun _ hv => hparam hv)) hqc
      (fun v hv => ?_) (fun {v} hv => ?_) hv₀U hqbase
    · change (Q ((v⁻¹)^2))^2=(hermiteModulusGerm f v/v^2)^2
      have hFv : F ((v⁻¹)^2)=hermiteUncentered f v := hFeq hv
      have hGv : G ((v⁻¹)^2)=hermiteUncentered f (-v) := hGeq hv
      rw [(hFGQ _ (hparam hv)).2.2.2,hFv,hGv,div_pow,
        (hδloc (by simpa using hnorm hv)).2.2.2,
        hermitePairProduct_uncentered f (hzero hv)]
      dsimp [hermiteUncentered]
      field_simp
    · exact div_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (hzero hv))
  exact ⟨f,F,G,Q,ε,hε,hf,hf0,hF,hG,hQ,hFGQ,hQreal,
    fun v hv => ⟨hFeq hv,hGeq hv,hQeq hv⟩,hlim⟩

/-- The principal inverse square root, used only to parametrize the
slit plane near infinity. -/
def hermiteInverseScale (s : ℂ) : ℂ := (s^(2⁻¹:ℂ))⁻¹

theorem hermiteInverseScale_parameter (s : ℂ) :
    ((hermiteInverseScale s)⁻¹)^2=s := by
  simp only [hermiteInverseScale, inv_inv]
  exact Complex.cpow_nat_inv_pow s (by norm_num : (2:ℕ) ≠ 0)

theorem hermiteInverseScale_re_pos {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    0 < (hermiteInverseScale s).re := by
  have hsum : 0 < ‖s‖+s.re := by
    rcases Complex.mem_slitPlane_iff.mp hs with h | h
    · linarith [norm_nonneg s]
    · have hn := Complex.abs_re_lt_norm.mpr h
      linarith [neg_abs_le s.re]
  have hre : 0 < (s^(2⁻¹:ℂ)).re := by
    rw [Complex.cpow_inv_two_re]
    exact Real.sqrt_pos.mpr (by positivity)
  have hz : s^(2⁻¹:ℂ) ≠ 0 := by intro h; simp [h] at hre
  rw [hermiteInverseScale, Complex.inv_re]
  exact div_pos hre (Complex.normSq_pos.mpr hz)

/-- The principal inverse square root approaches zero through the right
half-plane along every unbounded approach in the slit plane. -/
theorem tendsto_hermiteInverseScale :
    Tendsto hermiteInverseScale (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝[{v : ℂ | 0 < v.re}] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply Tendsto.mono_left ?_ inf_le_left
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)).comp
        (tendsto_norm_cocompact_atTop (E := ℂ)))
    have he (s : ℂ) : ‖s^(2⁻¹:ℂ)‖=‖s‖^(2⁻¹:ℝ) := by
      simpa using Complex.norm_cpow_inv_nat s 2
    simpa only [hermiteInverseScale, norm_inv, he, Function.comp_def] using ht
  · filter_upwards [show ∀ᶠ s in cocompact ℂ ⊓ 𝓟 Complex.slitPlane,
        s ∈ Complex.slitPlane from Filter.Eventually.filter_mono inf_le_right (by simp)] with s hs
    exact hermiteInverseScale_re_pos hs

/-- Global holomorphic continuation of the actual root modulus has the
manuscript's Hermite constant along every complex approach to infinity
inside the slit plane. No global root or square-root branch is postulated. -/
theorem exists_holomorphic_root_modulus_complex_infty {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) :
    ∃ F G Q : ℂ → ℂ,
      AnalyticOnNhd ℂ F Complex.slitPlane ∧
      AnalyticOnNhd ℂ G Complex.slitPlane ∧
      AnalyticOnNhd ℂ Q Complex.slitPlane ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
        (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s) ∧
      (∀ s : ℝ, 0 < s → Q s = (‖F s‖:ℂ)) ∧
      Tendsto (fun s => Q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
        (𝓝 ((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ)) := by
  obtain ⟨f,F,G,Q,ε,hε,_,_,hF,hG,hQ,hr,hreal,hmatch,hlim⟩ :=
    exists_global_hermite_modulus_matching hz
  refine ⟨F,G,Q,hF,hG,hQ,hr,hreal,?_⟩
  have hsub : {v : ℂ | 0 < v.re} ⊆ {(0:ℂ)}ᶜ := by
    intro v hv
    change v ≠ 0
    intro h
    simp [h] at hv
  have hl := hlim.mono_left (nhdsWithin_mono (0:ℂ) hsub)
  have hglobal : Tendsto (fun v : ℂ => Q ((v⁻¹)^2)-(v⁻¹)^2)
      (𝓝[{v : ℂ | 0 < v.re}] 0)
      (𝓝 ((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ)) := by
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ v : ℂ in 𝓝 0, v ∈ Metric.ball 0 ε from
        Metric.ball_mem_nhds (0:ℂ) hε).filter_mono nhdsWithin_le_nhds] with v hv hb
    have hve : v ∈ hermiteRightHalfDisc ε := ⟨hv,hb⟩
    have hv0 : v ≠ 0 := hsub hv
    rw [(hmatch v hve).2.2]
    field_simp
  simpa only [Function.comp_def,hermiteInverseScale_parameter] using
    hglobal.comp tendsto_hermiteInverseScale

end Laguerre
