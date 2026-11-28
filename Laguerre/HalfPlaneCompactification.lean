import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Compactifying a continuous upper-half-plane function

A finite limit at infinity in the open upper half-plane also controls
its continuous boundary extension. The Cayley pullback, filled at its
single pole by that limit, is therefore continuous on the closed unit
disk and holomorphic in its interior. This supplies the analytic input
to the disk Poisson formula without a representing-measure hypothesis.
-/

noncomputable section
namespace Laguerre
open Complex Set Filter Metric
open scoped Topology

/-- Continuity up to the real axis transfers the uniform interior limit
at infinity to the entire closed upper half-plane. -/
theorem tendsto_closed_upperHalfPlane_of_continuousOn {f : ℂ → ℂ} {a : ℂ}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hlim : Tendsto f (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 a)) :
    Tendsto f (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := (Metric.tendsto_nhds.mp hlim) (ε/2) (half_pos hε)
  rw [eventually_inf_principal] at he ⊢
  obtain ⟨R,hR⟩ := closedBall_compl_subset_of_mem_cocompact he (0 : ℂ)
  filter_upwards [(isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with z hz hzim
  have hzR : R < ‖z‖ := by simpa using hz
  have hzcl : z ∈ closure {w : ℂ | R < ‖w‖ ∧ 0 < w.im} := by
    apply (isOpen_lt continuous_const continuous_norm).inter_closure
    refine ⟨hzR, ?_⟩
    change z ∈ closure {w : ℂ | 0 < w.im}
    simpa only [Complex.closure_setOfPred_lt_im, Set.mem_ofPred_eq] using hzim
  have hsub : closure {w : ℂ | R < ‖w‖ ∧ 0 < w.im} ⊆ {w : ℂ | 0 ≤ w.im} := by
    apply closure_minimal
    · intro w hw
      exact hw.2.le
    · exact isClosed_le continuous_const Complex.continuous_im
  have hb : dist (f z) a ≤ ε/2 := by
    apply le_on_closure (s := {w : ℂ | R < ‖w‖ ∧ 0 < w.im})
      (f := fun w => dist (f w) a) (g := fun _ => ε/2) _
      (by simpa only [dist_eq_norm, Pi.sub_apply] using ((hf.mono hsub).sub continuousOn_const).norm) continuousOn_const hzcl
    intro w hw
    exact (hR (by simpa using hw.1) hw.2).le
  exact hb.trans_lt (by linarith)

/-- The Cayley map from the unit disk to the upper half-plane. -/
def upperCayley (z : ℂ) : ℂ := I*(1+z)/(1-z)

@[simp] theorem upperCayley_zero : upperCayley 0=I := by simp [upperCayley]

theorem upperCayley_im (z : ℂ) :
    (upperCayley z).im = (1-Complex.normSq z)/Complex.normSq (1-z) := by
  simp only [upperCayley,div_im,mul_re,mul_im,I_re,I_im,one_re,one_im,
    add_re,add_im,sub_re,sub_im,zero_mul,one_mul,zero_add,zero_sub,Complex.normSq_apply]
  ring

theorem upperCayley_im_nonneg {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    0 ≤ (upperCayley z).im := by
  rw [upperCayley_im]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have hnorm : ‖z‖ ≤ 1 := by simpa using hz
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

theorem upperCayley_im_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (upperCayley z).im := by
  have hnorm : ‖z‖ < 1 := by simpa using hz
  have hne : 1-z ≠ 0 := by
    intro h
    have he : z=1 := (sub_eq_zero.mp h).symm
    simp [he] at hnorm
  rw [upperCayley_im]
  apply div_pos _ (Complex.normSq_pos.mpr hne)
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

theorem continuousAt_upperCayley {z : ℂ} (hz : z≠1) : ContinuousAt upperCayley z := by
  unfold upperCayley
  fun_prop (disch := exact sub_ne_zero.mpr hz.symm)

theorem differentiableAt_upperCayley {z : ℂ} (hz : z≠1) :
    DifferentiableAt ℂ upperCayley z := by
  unfold upperCayley
  fun_prop (disch := exact sub_ne_zero.mpr hz.symm)

theorem upperCayley_eq_inv {z : ℂ} (hz : z≠1) :
    upperCayley z = 2*I*(1-z)⁻¹-I := by
  unfold upperCayley
  field_simp
  ring

/-- The pole of the Cayley map tends to infinity from every direction. -/
theorem tendsto_upperCayley_one : Tendsto upperCayley (𝓝[≠] (1 : ℂ)) (cocompact ℂ) := by
  have hsub : Tendsto (fun z : ℂ => 1-z) (𝓝[≠] (1 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds.sub tendsto_id :
        Tendsto (fun z : ℂ => 1-z) (𝓝 (1 : ℂ)) (𝓝 (1-1))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_ne_zero.mpr (Ne.symm hz)
  have hinv : Tendsto (fun z : ℂ => (1-z)⁻¹) (𝓝[≠] (1 : ℂ)) (cocompact ℂ) := by
    simpa only [←Metric.cobounded_eq_cocompact,Function.comp_def] using Filter.tendsto_inv₀_nhdsNE_zero.comp hsub
  have hmul : Tendsto (fun z : ℂ => 2*I*(1-z)⁻¹) (𝓝[≠] (1 : ℂ)) (cocompact ℂ) :=
    (Filter.tendsto_cocompact_mul_left₀ (by simp : (2 : ℂ)*I≠0)).comp hinv
  have hfinal : Tendsto (fun z : ℂ => 2*I*(1-z)⁻¹-I) (𝓝[≠] (1 : ℂ)) (cocompact ℂ) :=
    (Homeomorph.subRight I).isClosedEmbedding.tendsto_cocompact.comp hmul
  apply hfinal.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (upperCayley_eq_inv hz).symm

/-- The filled Cayley pullback. Its value at `1` is the infinity limit. -/
def upperCayleyExtension (f : ℂ → ℂ) (a : ℂ) (z : ℂ) : ℂ :=
  if z=1 then a else f (upperCayley z)

@[simp] theorem upperCayleyExtension_one (f : ℂ → ℂ) (a : ℂ) :
    upperCayleyExtension f a 1=a := by simp [upperCayleyExtension]

@[simp] theorem upperCayleyExtension_zero (f : ℂ → ℂ) (a : ℂ) :
    upperCayleyExtension f a 0=f I := by simp [upperCayleyExtension]

/-- The Cayley pullback has a continuous extension on the closed disk,
including the point corresponding to infinity. -/
theorem continuousOn_upperCayleyExtension {f : ℂ → ℂ} {a : ℂ}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hlim : Tendsto f (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 a)) :
    ContinuousOn (upperCayleyExtension f a) (closedBall (0 : ℂ) 1) := by
  have hclosed := tendsto_closed_upperHalfPlane_of_continuousOn hf hlim
  intro z hz
  by_cases he : z=1
  · subst z
    rw [←continuousWithinAt_sdiff_self]
    change Tendsto (upperCayleyExtension f a)
      (𝓝[closedBall (0 : ℂ) 1 \ {1}] 1) (𝓝 (upperCayleyExtension f a 1))
    rw [upperCayleyExtension_one]
    have hmap : Tendsto upperCayley (𝓝[closedBall (0 : ℂ) 1 \ {1}] 1)
        (cocompact ℂ ⊓ 𝓟 {w : ℂ | 0≤w.im}) := by
      apply tendsto_inf.mpr
      constructor
      · exact tendsto_upperCayley_one.mono_left
          (nhdsWithin_mono _ (fun _ h => h.2))
      · apply tendsto_principal.mpr
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact upperCayley_im_nonneg hw.1
    apply (hclosed.comp hmap).congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [upperCayleyExtension,if_neg (show w≠1 from hw.2),Function.comp_def]
  · have hc : ContinuousWithinAt (fun w => f (upperCayley w)) (closedBall (0 : ℂ) 1) z :=
      (hf _ (upperCayley_im_nonneg hz)).comp
        (continuousAt_upperCayley he).continuousWithinAt
        (fun w hw => upperCayley_im_nonneg hw)
    apply hc.congr_of_eventuallyEq
    filter_upwards [(eventually_ne_nhds he).filter_mono nhdsWithin_le_nhds] with w hw
    simp only [upperCayleyExtension,if_neg hw]
    simp only [upperCayleyExtension,if_neg he]

/-- Holomorphic upper-half-plane functions with a finite limit at infinity
become `DiffContOnCl` functions on the unit disk. -/
theorem diffContOnCl_upperCayleyExtension {f : ℂ → ℂ} {a : ℂ}
    (hf : DiffContOnCl ℂ f {z : ℂ | 0 < z.im})
    (hlim : Tendsto f (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 a)) :
    DiffContOnCl ℂ (upperCayleyExtension f a) (ball (0 : ℂ) 1) := by
  have hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im} := by
    simpa only [Complex.closure_setOfPred_lt_im] using hf.continuousOn
  constructor
  · intro z hz
    have hne : z≠1 := by
      intro he
      simp [he] at hz
    have hc : DifferentiableAt ℂ (fun w => f (upperCayley w)) z :=
      (hf.differentiableOn.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (upperCayley_im_pos hz))).comp z (differentiableAt_upperCayley hne)
    apply (hc.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_ne_nhds hne] with w hw
    simp only [upperCayleyExtension,if_neg hw]
  · rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    exact continuousOn_upperCayleyExtension hcont hlim

end Laguerre
