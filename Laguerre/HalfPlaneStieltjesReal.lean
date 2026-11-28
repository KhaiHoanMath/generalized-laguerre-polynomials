import Laguerre.HalfPlaneStieltjes

/-!
# Positive-axis Stieltjes formula and normalization at infinity

The finite measure constructed from the boundary gives a resolvent
formula first above the real axis. Dominated convergence transports
that formula to every positive real point and identifies the additive
constant with the given limit at infinity.
-/

noncomputable section
namespace Laguerre.UpperBoundaryData
open Complex Set Filter Metric Real MeasureTheory
open scoped Topology
variable {L : ℝ} (D : Laguerre.UpperBoundaryData L)

theorem stieltjes_positive_constant {s : ℝ} (hs : 0<s) :
    (D.f s).re=D.constant-∫ t, 1/(s+(t : ℝ)) ∂D.measure := by
  let r : ℕ → ℝ := fun k => (1/2)^k
  let w : ℕ → ℂ := fun k => (s : ℂ)+(r k : ℂ)*I
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hw (k : ℕ) : 0<(w k).im := by
    simp only [w,add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,mul_zero,
      add_zero,zero_add]
    exact pow_pos (by norm_num : (0 : ℝ)<1/2) k
  have hwl : Tendsto w atTop (𝓝 (s : ℂ)) := by
    simpa only [w,Complex.ofReal_zero,zero_mul,add_zero] using
      tendsto_const_nhds.add (hr.ofReal.mul_const I)
  have hc : ContinuousOn D.f {z : ℂ | 0≤z.im} := by
    simpa only [Complex.closure_setOfPred_lt_im] using D.holomorphic.continuousOn
  have hfl : Tendsto (fun k => D.f (w k)) atTop (𝓝 (D.f s)) := by
    apply (hc (s : ℂ) (by simp)).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hwl,Eventually.of_forall (fun k => (hw k).le)⟩
  have hil : Tendsto (fun k => ∫ t, 1/(w k+(t : ℝ)) ∂D.measure) atTop
      (𝓝 (∫ t, 1/((s : ℂ)+(t : ℝ)) ∂D.measure)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1/s)
    · intro k
      exact (continuous_resolvent (hw k)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      apply ae_of_all
      intro t
      have hl : s≤‖w k+((t : ℝ) : ℂ)‖ := by
        have hh := Complex.abs_re_le_norm (w k+((t : ℝ) : ℂ))
        have he : (w k+((t : ℝ) : ℂ)).re=s+(t : ℝ) := by simp [w]
        rw [he,abs_of_nonneg (by linarith [t.property.1])] at hh
        exact (le_add_of_nonneg_right t.property.1).trans hh
      rw [norm_div,norm_one]
      exact one_div_le_one_div_of_le hs hl
    · apply ae_of_all
      intro t
      have hne : (s : ℂ)+((t : ℝ) : ℂ)≠0 := by
        exact_mod_cast (add_pos_of_pos_of_nonneg hs t.property.1).ne'
      exact tendsto_const_nhds.div (hwl.add_const ((t : ℝ) : ℂ)) hne
  have hother : Tendsto (fun k => D.f (w k)) atTop
      (𝓝 ((D.constant : ℂ)-∫ t, 1/((s : ℂ)+(t : ℝ)) ∂D.measure)) := by
    apply (tendsto_const_nhds.sub hil).congr
    intro k
    exact (D.stieltjes_upper (hw k)).symm
  have heq := tendsto_nhds_unique hfl hother
  have hre : (∫ t, 1/((s : ℂ)+(t : ℝ)) ∂D.measure) =
      ((∫ t, 1/(s+(t : ℝ)) ∂D.measure : ℝ) : ℂ) := by
    simp only [←Complex.ofReal_add,←Complex.ofReal_one,←Complex.ofReal_div]
    exact integral_complex_ofReal
  rw [hre] at heq
  simpa only [sub_re,ofReal_re] using congrArg Complex.re heq

/-- The additive constant in the constructed Stieltjes formula equals
the prescribed finite limit at infinity. -/
theorem constant_eq_limit : D.constant=D.limit := by
  let s : ℕ → ℝ := fun k => (k : ℝ)+1
  have hs (k : ℕ) : 0<s k := by dsimp [s]; positivity
  have hs1 (k : ℕ) : 1≤s k := by
    dsimp [s]
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hst : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp [s]; linarith) tendsto_natCast_atTop_atTop
  have hc : ContinuousOn D.f {z : ℂ | 0≤z.im} := by
    simpa only [Complex.closure_setOfPred_lt_im] using D.holomorphic.continuousOn
  have hcast : Tendsto (fun k => (s k : ℂ)) atTop (cocompact ℂ) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ)
    simpa only [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs _)] using hst
  have hcl : Tendsto (fun k => (s k : ℂ)) atTop
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0≤z.im}) := by
    apply tendsto_inf.mpr
    exact ⟨hcast,tendsto_principal.mpr (Eventually.of_forall (fun _ => by simp))⟩
  have hfl : Tendsto (fun k => (D.f (s k)).re) atTop (𝓝 D.limit) := by
    have hh := (tendsto_closed_upperHalfPlane_of_continuousOn hc D.infinity).comp hcl
    exact (Complex.continuous_re.tendsto (D.limit : ℂ)).comp hh
  have hil : Tendsto (fun k => ∫ t, 1/(s k+(t : ℝ)) ∂D.measure) atTop (𝓝 (0 : ℝ)) := by
    have hh : Tendsto (fun k => ∫ t, 1/(s k+(t : ℝ)) ∂D.measure) atTop
        (𝓝 (∫ _t : Icc (0 : ℝ) L, (0 : ℝ) ∂D.measure)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      · intro k
        exact (continuous_const.div (continuous_const.add continuous_subtype_val)
          (fun t => (add_pos_of_pos_of_nonneg (hs k) t.property.1).ne')).aestronglyMeasurable
      · exact integrable_const _
      · intro k
        apply ae_of_all
        intro t
        have hp : 0<s k+(t : ℝ) := add_pos_of_pos_of_nonneg (hs k) t.property.1
        rw [Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hp)]
        exact (div_le_one hp).mpr (by linarith [hs1 k,t.property.1])
      · apply ae_of_all
        intro t
        have hden : Tendsto (fun k => s k+(t : ℝ)) atTop atTop :=
          tendsto_atTop_mono (fun _ => le_add_of_nonneg_right t.property.1) hst
        simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hden
    simpa only [integral_zero] using hh
  have hother : Tendsto (fun k => (D.f (s k)).re) atTop (𝓝 D.constant) := by
    have hh := (tendsto_const_nhds (x:=D.constant)).sub hil
    simp only [sub_zero] at hh
    apply hh.congr
    intro k
    exact (D.stieltjes_positive_constant (hs k)).symm
  exact tendsto_nhds_unique hother hfl

/-- A finite positive Stieltjes measure constructed from the actual
boundary data, with both constants and endpoint support identified. -/
theorem stieltjes_positive {s : ℝ} (hs : 0<s) :
    (D.f s).re=D.limit-∫ t, 1/(s+(t : ℝ)) ∂D.measure := by
  rw [D.stieltjes_positive_constant hs,D.constant_eq_limit]

end Laguerre.UpperBoundaryData
