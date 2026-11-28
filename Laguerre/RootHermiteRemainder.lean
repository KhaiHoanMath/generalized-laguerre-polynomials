import Laguerre.HermiteGlobalCoverage
import Laguerre.HermiteScalingLimit
import Laguerre.RootModulusConsequences

/-!
# The actual root's bounded Hermite remainder

Every continuous positive-axis root branch with limiting Hermite zero
`w` satisfies `f(s) = -s + w*sqrt(s) + O(1)`. The root is matched to an
analytic Hermite germ, whose difference quotient has a finite limit.
The scaling limit identifies the same `w` already used in the mass
formula. No asymptotic remainder is assumed.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter Asymptotics
open scoped Topology

/-- The centered remainder of an analytic Hermite germ has a finite
complex limit, namely the derivative of the germ at zero. -/
theorem hermiteBranchAtInfinity_remainder_tendsto {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) :
    Tendsto (fun s : ℝ => hermiteBranchAtInfinity g s+(s : ℂ)-g 0*(Real.sqrt s : ℂ))
      atTop (𝓝 (deriv g 0)) := by
  have hder : HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g 0) 0 := by
    simpa only [Complex.ofReal_zero] using
      hg.differentiableAt.hasDerivAt.comp_ofReal (z:=(0 : ℝ))
  have hu : Tendsto (fun s : ℝ => (Real.sqrt s)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop
  have hslope := hder.tendsto_slope_zero_right.comp hu
  simpa [hermiteBranchAtInfinity,Function.comp_def,Complex.real_smul,mul_sub,mul_comm]
    using hslope

/-- Actual germ matching transfers its finite remainder limit to the
global root branch, hence gives the paper's bounded remainder. -/
theorem root_remainder_of_hermite_matching {g F : ℂ → ℂ} {ε : ℝ}
    (hε : 0<ε) (hg : AnalyticAt ℂ g 0)
    (hmatch : ∀ v ∈ hermiteRightHalfDisc ε,
      F ((v⁻¹)^2)=hermiteUncentered g v) :
    (fun s : ℝ => F s+(s : ℂ)-g 0*(Real.sqrt s : ℂ))
      =O[atTop] (fun _ : ℝ => (1 : ℂ)) := by
  have hv : Tendsto (fun s : ℝ => (((Real.sqrt s)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).ofReal
  apply (hermiteBranchAtInfinity_remainder_tendsto hg).isBigO_one ℂ |>.congr' ?_
    (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0 : ℝ),hv.eventually (Metric.ball_mem_nhds _ hε)]
    with s hs hball
  have hsq : (Real.sqrt s : ℂ)^2=(s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
  have hvmem : (((Real.sqrt s)⁻¹ : ℝ) : ℂ)∈hermiteRightHalfDisc ε :=
    ⟨by simpa using inv_pos.mpr (Real.sqrt_pos.mpr hs),hball⟩
  have hF := hmatch _ hvmem
  simp only [Complex.ofReal_inv,inv_inv,hsq] at hF
  rw [hF]
  simp only [hermiteBranchAtInfinity,hermiteUncentered,Complex.ofReal_inv,
    inv_inv,hsq,div_inv_eq_mul]
  ring

/-- The finite Hermite coverage construction retains an analytic germ
through any prescribed root in the slit plane. -/
theorem exists_hermite_germ_through_root {n : ℕ} (hn : 0<n)
    {s₀ z₀ : ℂ} (hs₀ : s₀∈Complex.slitPlane) (hz₀ : (H n s₀).IsRoot z₀) :
    ∃ g F : ℂ → ℂ, ∃ ε : ℝ, 0<ε ∧ AnalyticAt ℂ g 0 ∧
      AnalyticOnNhd ℂ F Complex.slitPlane ∧ F s₀=z₀ ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s)) ∧
      (∀ v ∈ hermiteRightHalfDisc ε, F ((v⁻¹)^2)=hermiteUncentered g v) := by
  classical
  obtain ⟨z,hzinj,hz⟩ := hermite_root_enumeration n
  choose g F G Q ε hε hg hg0 hF hG hQ hr hreal hmatch hlim using
    (fun i : Fin n => exists_global_hermite_modulus_matching (hz i))
  have hFinj : Function.Injective (fun i => F i s₀) := by
    intro i j he
    by_contra hij
    have hzero : g i 0≠g j 0 := by
      rw [hg0 i,hg0 j]
      exact fun h => hij (hzinj h)
    exact global_hermite_roots_ne_of_germ_ne hn (hε i) (hε j)
      (hg i).continuousAt (hg j).continuousAt hzero
      (hF i).continuousOn (hF j).continuousOn
      (fun s hs => (hr i s hs).1) (fun s hs => (hr j s hs).1)
      (fun v hv => (hmatch i v hv).1) (fun v hv => (hmatch j v hv).1)
      s₀ hs₀ he
  let R := (H n s₀).rootSet ℂ
  have hmem (i : Fin n) : F i s₀∈R := by
    apply (Polynomial.mem_rootSet_of_ne (monic_H n s₀).ne_zero).mpr
    simpa using (hr i s₀ hs₀).1.eq_zero
  let φ : Fin n → R := fun i => ⟨F i s₀,hmem i⟩
  have hφ : Function.Injective φ := fun i j he => hFinj (congrArg Subtype.val he)
  have hcard : Fintype.card R=n := by
    rw [Polynomial.card_rootSet_eq_natDegree
      (separable_H_of_regular_parameter (isRegularRootParameter_of_mem_slitPlane n hs₀))
      (IsAlgClosed.splits _),natDegree_H]
  have hsurj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ,by rw [Fintype.card_fin,hcard]⟩).2
  have hzmem : z₀∈R := by
    apply (Polynomial.mem_rootSet_of_ne (monic_H n s₀).ne_zero).mpr
    simpa using hz₀.eq_zero
  obtain ⟨i,hi⟩ := hsurj ⟨z₀,hzmem⟩
  exact ⟨g i,F i,ε i,hε i,hg i,hF i,congrArg Subtype.val hi,
    fun s hs => (hr i s hs).1,fun v hv => (hmatch i v hv).1⟩

/-- Every continuous actual root branch has the paper's `O(1)` Hermite
remainder for the very same zero specified by its scaling limit. -/
theorem root_hermite_remainder_of_scaling_limit {n : ℕ} (hn : 0<n)
    {f : ℝ → ℂ} {w : ℂ} (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0<s → (H n (s : ℂ)).IsRoot (f s))
    (hscale : Tendsto (fun s : ℝ => (f s+(s : ℂ))/(Real.sqrt s : ℂ))
      atTop (𝓝 w)) :
    (fun s : ℝ => f s+(s : ℂ)-w*(Real.sqrt s : ℂ))
      =O[atTop] (fun _ : ℝ => (1 : ℂ)) := by
  obtain ⟨g,F,ε,hε,hg,hF,hbase,hFr,hmatch⟩ :=
    exists_hermite_germ_through_root hn
      (Complex.ofReal_mem_slitPlane.mpr (by norm_num : (0 : ℝ)<1)) (hr 1 (by norm_num))
  have he := continuous_root_eq_analytic_branch hn hf hr hF hFr
    (by norm_num : (0 : ℝ)<1) hbase
  have hlimit : Tendsto (fun s : ℝ => (f s+(s : ℂ))/(Real.sqrt s : ℂ))
      atTop (𝓝 (g 0)) := by
    apply (root_scaling_limit_of_hermite_matching hε hg.continuousAt hmatch).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [he s hs]
  have hzero : g 0=w := tendsto_nhds_unique hlimit hscale
  have hrem := root_remainder_of_hermite_matching hε hg hmatch
  rw [hzero] at hrem
  apply hrem.congr' ?_ (Eventually.of_forall (fun _ => rfl))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [he s hs]

end Laguerre
