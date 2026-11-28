import Laguerre.RootBoundarySupport
import Laguerre.RootRepSingular
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# A finite candidate measure from the actual modulus boundary

The resolved polynomial `crossingScaling n 0 ρ` is monic of fixed degree
with continuous coefficients. Its Cauchy root bound is bounded on the
closed unit disk. Choosing `ρ^n=-t` therefore bounds every actual root of
`H n (-t)` by `C*t^(1/n)`, uniformly for `0≤t≤1`.

The continued modulus satisfies the same estimate by its square identity.
Its reflected boundary imaginary part divided by `π*t` is consequently
integrable at zero, since `1/n-1>-1`. Boundary continuity handles the rest
of `[0,n-1]`. The resulting candidate measure is finite, absolutely
continuous, and has no atoms.

This module does not prove that its transform is the modulus excess or
identify its total mass. The definition uses `ENNReal.ofReal`, as usual;
the existing normalized boundary-sign theorem supplies nonnegativity for
the actual normalized modulus. The later `RootModulusDensity` module
identifies this candidate with the constructed Bernstein measure and
proves its transform and exact mass.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset Set Filter Complex MeasureTheory Metric
open scoped Topology

/-- Resolving the fiber at zero preserves monicity and the full degree
at every value of the ramified coordinate. -/
theorem crossingScaling_origin_monic_degree (n : ℕ) (ρ : ℂ) :
    (crossingScaling n 0 ρ).Monic ∧ (crossingScaling n 0 ρ).natDegree=n := by
  have hdeg : (crossingScaling n 0 ρ).natDegree≤n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp [coeff_crossingScaling,Nat.choose_eq_zero_of_lt hk]
  have hc : (crossingScaling n 0 ρ).coeff n=1 := by simp [coeff_crossingScaling]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hdeg hc,
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (hc ▸ one_ne_zero)⟩

/-- Every coefficient of the resolved family is continuous. -/
theorem continuous_crossingScaling_origin_coeff (n j : ℕ) :
    Continuous (fun ρ : ℂ => (crossingScaling n 0 ρ).coeff j) := by
  simp only [coeff_crossingScaling,Nat.sub_zero]
  by_cases hj : j<n
  · simp only [if_pos hj]
    apply continuous_const.mul
    apply Continuous.mul _ (continuous_id.pow j)
    unfold crossingCofactor
    fun_prop
  · by_cases he : j=n
    · subst j
      simpa using (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
    · have hn : n<j := by omega
      simpa [Nat.choose_eq_zero_of_lt hn] using
        (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))

/-- Fixed monic degree makes the Cauchy root bound continuous. -/
theorem continuous_crossingScaling_origin_bound (n : ℕ) :
    Continuous (fun ρ : ℂ => ((crossingScaling n 0 ρ).cauchyBound : ℝ)) := by
  have he (ρ : ℂ) : (crossingScaling n 0 ρ).cauchyBound=
      (range n).sup (fun j => ‖(crossingScaling n 0 ρ).coeff j‖₊)+1 := by
    simp [cauchyBound,(crossingScaling_origin_monic_degree n ρ).1.leadingCoeff,
      (crossingScaling_origin_monic_degree n ρ).2]
  simp_rw [he]
  exact NNReal.continuous_coe.comp ((Continuous.finset_sup_apply fun j _ =>
    (continuous_crossingScaling_origin_coeff n j).nnnorm).add continuous_const)

/-- Every root at a small negative parameter satisfies the same Hölder
bound, without a chosen branch or ramified asymptotic premise. -/
theorem exists_origin_root_holder_bound {n : ℕ} (hn : 0<n) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0≤t → t≤1 → ∀ z : ℂ,
      (H n (-(t : ℂ))).IsRoot z → ‖z‖≤C*t^((n : ℝ)⁻¹) := by
  let B : ℂ → ℝ := fun ρ => ((crossingScaling n 0 ρ).cauchyBound : ℝ)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
    (continuous_crossingScaling_origin_bound n).continuousOn
  have hC0 : B 0≤C := hC (mem_image_of_mem _ (by simp))
  have hB0 : 1≤B 0 := by exact_mod_cast one_le_cauchyBound (crossingScaling n 0 0)
  have hCpos : 0<C := by linarith
  refine ⟨C,hCpos,?_⟩
  intro t ht ht1 z hz
  by_cases ht0 : t=0
  · subst t
    have hz0 : z=0 := by
      simp only [Complex.ofReal_zero,neg_zero,H_param_zero,IsRoot.def,eval_pow,eval_X] at hz
      exact eq_zero_of_pow_eq_zero hz
    rw [hz0,norm_zero]
    positivity
  obtain ⟨ρ,hρ⟩ := IsAlgClosed.exists_pow_nat_eq (-(t : ℂ)) (n:=n) hn
  have hnp : ‖ρ‖^n=t := by
    have hh := congrArg norm hρ
    simpa only [norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ht] using hh
  have hnorm : ‖ρ‖=t^((n : ℝ)⁻¹) := by
    rw [←hnp,Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne']
  have hρ0 : ρ≠0 := by
    intro he
    simp only [he,zero_pow hn.ne'] at hρ
    exact ht0 (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hρ.symm))
  have hρmem : ρ∈closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,hnorm]
    exact Real.rpow_le_one ht ht1 (by positivity)
  have hscaled : (crossingScaling n 0 ρ).IsRoot (z/ρ) := by
    have he := crossingScaling_eval n 0 ρ (z/ρ)
    rw [Nat.sub_zero,Nat.cast_zero,sub_zero,mul_div_cancel₀ _ hρ0] at he
    have hz' : (H n (ρ^n)).eval z=0 := by rw [hρ]; exact hz.eq_zero
    rw [hz'] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hρ0)
  have hbound : ‖z/ρ‖≤C := by
    have hr : ‖z/ρ‖<B ρ := by
      exact_mod_cast hscaled.norm_lt_cauchyBound (crossingScaling_origin_monic_degree n ρ).1.ne_zero
    exact hr.le.trans (hC (mem_image_of_mem _ hρmem))
  calc
    ‖z‖ = ‖ρ‖*‖z/ρ‖ := by rw [←norm_mul,mul_div_cancel₀ _ hρ0]
    _ ≤ ‖ρ‖*C := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = C*t^((n : ℝ)⁻¹) := by rw [hnorm]; ring

/-- The boundary square identity transfers the root Hölder bound to
every actual continued square root of two root branches. -/
theorem exists_upper_modulus_holder_bound {n : ℕ} (hn : 0<n)
    {f g q : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hg : ContinuousOn g rootUpperHalfPlane) (hq : ContinuousOn q rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hgr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (g s))
    (hsq : ∀ s ∈ rootUpperHalfPlane, (q s)^2=f s*g s) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0≤t → t≤1 →
      ‖upperRootExtension q (-(t : ℂ))‖≤C*t^((n : ℝ)⁻¹) := by
  obtain ⟨C,hC,hbound⟩ := exists_origin_root_holder_bound hn
  refine ⟨C,hC,?_⟩
  intro t ht ht1
  have hclosed : -(t : ℂ) ∈ rootClosedUpperHalfPlane := by simp [rootClosedUpperHalfPlane]
  have hrootf := (continuousOn_upperRootExtension hn hf hfr).2.2 (-(t : ℂ)) hclosed
  have hrootg := (continuousOn_upperRootExtension hn hg hgr).2.2 (-(t : ℂ)) hclosed
  have hfb := hbound t ht ht1 _ hrootf
  have hgb := hbound t ht ht1 _ hrootg
  have hb := congrArg norm ((continuousOn_upperModulusExtension hn hf hg hq hfr hgr hsq).2.2
    (-(t : ℂ)) hclosed)
  simp only [norm_pow,norm_mul] at hb
  have hnon : 0≤C*t^((n : ℝ)⁻¹) := mul_nonneg hC.le (Real.rpow_nonneg ht _)
  have hprod := mul_le_mul hfb hgb (norm_nonneg _) hnon
  rw [←hb,←sq] at hprod
  exact (sq_le_sq₀ (norm_nonneg _) hnon).mp hprod

/-- The boundary density suggested by the Stieltjes inversion formula.
Its value at zero is defined by the field convention for division by zero. -/
def rootModulusBoundaryDensity (q : ℂ → ℂ) (t : ℝ) : ℝ :=
  (upperRootExtension q (-(t : ℂ))).im/(Real.pi*t)

/-- The actual boundary density is integrable, including its potentially
singular endpoint at zero. This does not use a representation identity. -/
theorem integrableOn_rootModulusBoundaryDensity {n : ℕ} (hn : 0<n)
    {f g q : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hg : ContinuousOn g rootUpperHalfPlane) (hq : ContinuousOn q rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hgr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (g s))
    (hsq : ∀ s ∈ rootUpperHalfPlane, (q s)^2=f s*g s) :
    IntegrableOn (rootModulusBoundaryDensity q) (Icc 0 ((n : ℝ)-1)) := by
  obtain ⟨C,hC,hbound⟩ := exists_upper_modulus_holder_bound hn hf hg hq hfr hgr hsq
  have hcont := continuous_upper_modulus_boundary_im hn hf hg hq hfr hgr hsq
  have hmeas : Measurable (rootModulusBoundaryDensity q) :=
    hcont.measurable.div (measurable_const.mul measurable_id)
  have hpow : IntegrableOn (fun t : ℝ => t^((n : ℝ)⁻¹-1)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ)<1)).mpr
      (by
        have hn' : (0 : ℝ)<n := by exact_mod_cast hn
        have hni := inv_pos.mpr hn'
        linarith)
  have hnear : IntegrableOn (rootModulusBoundaryDensity q) (Ioo 0 1) := by
    apply (hpow.const_mul (C/Real.pi)).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hden : 0<Real.pi*t := mul_pos Real.pi_pos ht.1
    calc
      ‖rootModulusBoundaryDensity q t‖
          = |(upperRootExtension q (-(t : ℂ))).im|/(Real.pi*t) := by
            simp [rootModulusBoundaryDensity,Real.norm_eq_abs,
              abs_of_pos Real.pi_pos,abs_of_pos ht.1]
      _ ≤ ‖upperRootExtension q (-(t : ℂ))‖/(Real.pi*t) :=
        div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) hden.le
      _ ≤ (C*t^((n : ℝ)⁻¹))/(Real.pi*t) :=
        div_le_div_of_nonneg_right (hbound t ht.1.le ht.2.le) hden.le
      _ = (C/Real.pi)*t^((n : ℝ)⁻¹-1) := by
        rw [Real.rpow_sub ht.1,Real.rpow_one]
        ring
  have hfirst : IntegrableOn (rootModulusBoundaryDensity q) (Icc 0 1) :=
    hnear.congr_set_ae Ioo_ae_eq_Icc.symm
  have hlast : IntegrableOn (rootModulusBoundaryDensity q) (Icc 1 ((n : ℝ)-1)) := by
    apply ContinuousOn.integrableOn_Icc
    exact hcont.continuousOn.div (continuousOn_const.mul continuousOn_id) (fun t ht =>
      mul_ne_zero Real.pi_ne_zero (by linarith [ht.1]))
  apply (hfirst.union hlast).mono_set
  intro t ht
  by_cases ht1 : t≤1
  · exact Or.inl ⟨ht.1,ht1⟩
  · exact Or.inr ⟨(lt_of_not_ge ht1).le,ht.2⟩

attribute [local instance] Measure.Subtype.measureSpace

/-- A candidate measure formed from the actual reflected boundary datum.
No representation identity is asserted by this definition. -/
def rootBoundaryCandidateMeasure (n : ℕ) (q : ℂ → ℂ) : Measure (Icc (0 : ℝ) ((n : ℝ)-1)) :=
  volume.withDensity (fun t : Icc (0 : ℝ) ((n : ℝ)-1) =>
    ENNReal.ofReal (rootModulusBoundaryDensity q t))

theorem rootBoundaryCandidateMeasure_absolutelyContinuous (n : ℕ) (q : ℂ → ℂ) :
    rootBoundaryCandidateMeasure n q ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem rootBoundaryCandidateMeasure_noAtoms (n : ℕ) (q : ℂ → ℂ) :
    NullSingletonClass (rootBoundaryCandidateMeasure n q) := by
  refine ⟨fun t => ?_⟩
  apply rootBoundaryCandidateMeasure_absolutelyContinuous n q
  change (volume.comap (Subtype.val : Icc (0 : ℝ) ((n : ℝ)-1) → ℝ)) {t}=0
  apply le_antisymm _ bot_le
  calc
    _ ≤ volume (Subtype.val '' ({t} : Set (Icc (0 : ℝ) ((n : ℝ)-1)))) :=
      Measure.comap_apply_le _ _ (measurableSet_singleton t).nullMeasurableSet
    _ = 0 := by simp

/-- The boundary-density candidate is a finite measure for every actual
continued modulus. No mass or transform formula is asserted here. -/
theorem rootBoundaryCandidateMeasure_isFinite {n : ℕ} (hn : 0<n)
    {f g q : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hg : ContinuousOn g rootUpperHalfPlane) (hq : ContinuousOn q rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hgr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (g s))
    (hsq : ∀ s ∈ rootUpperHalfPlane, (q s)^2=f s*g s) :
    IsFiniteMeasure (rootBoundaryCandidateMeasure n q) := by
  have hi := integrableOn_rootModulusBoundaryDensity hn hf hg hq hfr hgr hsq
  have hi' : Integrable (fun t : Icc (0 : ℝ) ((n : ℝ)-1) => rootModulusBoundaryDensity q t) volume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hi
  apply isFiniteMeasure_withDensity
  have hnorm : (∫⁻ t : Icc (0 : ℝ) ((n : ℝ)-1), ENNReal.ofReal ‖rootModulusBoundaryDensity q t‖) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hi'.norm.aestronglyMeasurable
      (ae_of_all _ (fun _ => norm_nonneg _))).mpr hi'.norm
  apply ne_of_lt
  apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr hnorm)
  apply lintegral_mono
  intro t
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.norm_eq_abs] using le_abs_self (rootModulusBoundaryDensity q t)

end Laguerre
