import Laguerre.RootRepresentation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.Deriv

/-!
# Derivatives and total mass of the Bernstein representation

These results apply to every finite positive measure on a compact nonnegative
interval. They prove the analytic consequences of the root-modulus
representation without assuming differentiability of the transform. Existence
of the representing measure for the Laguerre roots is a separate assertion.
-/

namespace Laguerre

open MeasureTheory Set Filter
open scoped Topology ContDiff

/-- The positive integral occurring in the derivatives of the Bernstein excess. -/
noncomputable def bernsteinMoment {L : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    (k : ℕ) (s : ℝ) : ℝ :=
  ∫ t, (t : ℝ) / (s + (t : ℝ))^(k+1) ∂μ

private theorem continuous_moment_kernel {L s : ℝ} (hs : 0 < s) (k : ℕ) :
    Continuous (fun t : Icc (0 : ℝ) L => (t : ℝ)/(s+(t : ℝ))^(k+1)) := by
  exact continuous_subtype_val.div
    ((continuous_const.add continuous_subtype_val).pow _)
    (fun t => pow_ne_zero _ (add_pos_of_pos_of_nonneg hs t.prop.1).ne')

theorem integrable_bernsteinMoment_kernel {L s : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] (hs : 0 < s) (k : ℕ) :
    Integrable (fun t : Icc (0 : ℝ) L => (t : ℝ)/(s+(t : ℝ))^(k+1)) μ :=
  (continuous_moment_kernel hs k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem hasDerivAt_moment_kernel {L x : ℝ} (hx : 0 < x)
    (k : ℕ) (t : Icc (0 : ℝ) L) :
    HasDerivAt (fun s : ℝ => (t : ℝ)/(s+(t : ℝ))^(k+1))
      (-((k+1 : ℕ) : ℝ) * (t : ℝ)/(x+(t : ℝ))^(k+2)) x := by
  have hd : x + (t : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hx t.prop.1).ne'
  apply ((hasDerivAt_const x (t : ℝ)).div
    (((hasDerivAt_id x).add_const (t : ℝ)).pow (k+1)) (pow_ne_zero _ hd)).congr_deriv
  dsimp
  simp only [zero_mul, mul_one, zero_sub]
  field_simp [hd, pow_succ]
  ring

/-- Differentiation under the integral, with an explicit compact-uniform bound. -/
theorem hasDerivAt_bernsteinMoment {L s : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] (hs : 0 < s) (k : ℕ) :
    HasDerivAt (bernsteinMoment μ k)
      (-((k+1 : ℕ) : ℝ) * bernsteinMoment μ (k+1) s) s := by
  let F := fun x : ℝ => fun t : Icc (0 : ℝ) L => (t : ℝ)/(x+(t : ℝ))^(k+1)
  let F' := fun x : ℝ => fun t : Icc (0 : ℝ) L =>
    -((k+1 : ℕ) : ℝ) * (t : ℝ)/(x+(t : ℝ))^(k+2)
  have hnh : Ioi (s/2) ∈ 𝓝 s := Ioi_mem_nhds (by linarith)
  have hmeas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (F x) μ := by
    filter_upwards [hnh] with x hx
    exact (continuous_moment_kernel (by change s/2 < x at hx; linarith) k).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' s) μ := by
    have hh := (continuous_moment_kernel (L := L) hs (k+1)).const_mul (-((k+1 : ℕ) : ℝ))
    simpa only [F', mul_div_assoc, Nat.add_assoc, Nat.reduceAdd] using hh.aestronglyMeasurable
  have hbound : ∀ᵐ t : Icc (0 : ℝ) L ∂μ, ∀ x ∈ Ioi (s/2),
      ‖F' x t‖ ≤ ((k+1 : ℕ) : ℝ) * max L 0 / (s/2)^(k+2) := by
    apply ae_of_all
    intro t x hx
    have hx' : 0 < x := by change s/2 < x at hx; linarith
    have hden : 0 < x+(t : ℝ) := add_pos_of_pos_of_nonneg hx' t.prop.1
    have hle : s/2 ≤ x+(t : ℝ) := by change s/2 < x at hx; linarith [t.prop.1]
    simp only [F', Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_nonneg (show (0 : ℝ) ≤ (k+1 : ℕ) by positivity), abs_of_nonneg t.prop.1,
      abs_of_pos (pow_pos hden _)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (t.prop.2.trans (le_max_left ..)) (by positivity))
      (by positivity)
      (pow_le_pow_left₀ (by positivity) hle _)
  have hdiff : ∀ᵐ t : Icc (0 : ℝ) L ∂μ, ∀ x ∈ Ioi (s/2),
      HasDerivAt (F · t) (F' x t) x := by
    apply ae_of_all
    intro t x hx
    exact hasDerivAt_moment_kernel (by change s/2 < x at hx; linarith) k t
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnh hmeas
    (integrable_bernsteinMoment_kernel μ hs k) hmeas' hbound
    (integrable_const _) hdiff).2
  change HasDerivAt (fun x => ∫ t, (t : ℝ)/(x+(t : ℝ))^(k+1) ∂μ) _ s
  simpa only [F, F', bernsteinMoment, mul_div_assoc, integral_const_mul,
    Nat.add_assoc, Nat.reduceAdd] using hd

/-- The transform is total mass minus its first resolvent moment. -/
theorem bernsteinExcess_eq_mass_sub {L s : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] (hs : 0 < s) :
    bernsteinExcess μ s = (μ univ).toReal - bernsteinMoment μ 0 s := by
  unfold bernsteinExcess bernsteinMoment
  have hmass : (∫ _t : Icc (0 : ℝ) L, (1 : ℝ) ∂μ) = (μ univ).toReal := by
    simp [Measure.real_def]
  rw [← hmass, ← integral_sub (integrable_const _)
    (integrable_bernsteinMoment_kernel μ hs 0)]
  apply integral_congr_ae (ae_of_all _ fun t => ?_)
  have hd : s + (t : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hs t.prop.1).ne'
  simp only [zero_add, pow_one]
  field_simp
  ring

/-- The first derivative of the Bernstein excess is the positive moment. -/
theorem hasDerivAt_bernsteinExcess {L s : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] (hs : 0 < s) :
    HasDerivAt (bernsteinExcess μ) (bernsteinMoment μ 1 s) s := by
  have h := (hasDerivAt_const s ((μ univ).toReal)).sub
    (hasDerivAt_bernsteinMoment μ hs 0)
  simp only [zero_add, Nat.cast_one, neg_mul, one_mul, zero_sub, neg_neg] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact bernsteinExcess_eq_mass_sub μ hx

/-- Every positive-order derivative has its exact integral formula. -/
theorem iteratedDeriv_bernsteinExcess {L : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] (r : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv (r+1) (bernsteinExcess μ) s =
      (-1 : ℝ)^r * ((r+1).factorial : ℝ) * bernsteinMoment μ (r+1) s := by
  induction r generalizing s with
  | zero => simpa only [zero_add, iteratedDeriv_one, pow_zero, Nat.factorial_one,
      Nat.cast_one, one_mul] using (hasDerivAt_bernsteinExcess μ hs).deriv
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have h := (hasDerivAt_bernsteinMoment μ hs (r+1)).const_mul
      ((-1 : ℝ)^r * ((r+1).factorial : ℝ))
    have hh : HasDerivAt (iteratedDeriv (r+1) (bernsteinExcess μ))
        (((-1 : ℝ)^r * ((r+1).factorial : ℝ)) *
          (-((r+1+1 : ℕ) : ℝ) * bernsteinMoment μ (r+1+1) s)) s := by
      apply h.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hs] with x hx
      exact ih hx
    rw [hh.deriv, pow_succ, Nat.factorial_succ (r+1), Nat.cast_mul]
    ring

/-- Each resolvent moment is smooth throughout the positive axis. -/
theorem contDiffOn_bernsteinMoment {L : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] (k : ℕ) :
    ContDiffOn ℝ ∞ (bernsteinMoment μ k) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro d
  induction d generalizing k with
  | zero =>
    apply contDiffOn_zero.mpr
    exact fun s hs => (hasDerivAt_bernsteinMoment μ hs k).continuousAt.continuousWithinAt
  | succ d ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun s hs => (hasDerivAt_bernsteinMoment μ hs k).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    apply (contDiffOn_const.mul (ih (k+1))).congr
    intro s hs
    exact (hasDerivAt_bernsteinMoment μ hs k).deriv

/-- Smoothness follows from dominated differentiation, with no regularity
assumption on the density or any assumed derivative of the transform. -/
theorem contDiffOn_bernsteinExcess {L : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] : ContDiffOn ℝ ∞ (bernsteinExcess μ) (Ioi 0) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
  refine ⟨fun s hs => (hasDerivAt_bernsteinExcess μ hs).differentiableAt.differentiableWithinAt, ?_⟩
  apply (contDiffOn_bernsteinMoment μ 1).congr
  intro s hs
  exact (hasDerivAt_bernsteinExcess μ hs).deriv

theorem bernsteinMoment_nonneg {L s : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    (hs : 0 < s) (k : ℕ) : 0 ≤ bernsteinMoment μ k s := by
  exact integral_nonneg fun t => div_nonneg t.prop.1
    (pow_nonneg (add_nonneg hs.le t.prop.1) _)

/-- A positive amount of mass away from zero makes every moment positive. -/
theorem bernsteinMoment_pos {L s : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] (hs : 0 < s)
    (hmass : 0 < μ {t | 0 < (t : ℝ)}) (k : ℕ) :
    0 < bernsteinMoment μ k s := by
  apply (integral_pos_iff_support_of_nonneg
    (fun t => div_nonneg t.prop.1 (pow_nonneg (add_nonneg hs.le t.prop.1) _))
    (integrable_bernsteinMoment_kernel μ hs k)).mpr
  apply hmass.trans_le
  apply measure_mono
  intro t ht
  exact (div_pos ht (pow_pos (add_pos_of_pos_of_nonneg hs t.prop.1) _)).ne'

/-- The excess is strictly below its limiting mass when there is mass at
positive `t`; this sharpens the annular upper bound from a representation. -/
theorem bernsteinExcess_lt_mass {L s : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] (hs : 0 < s)
    (hmass : 0 < μ {t | 0 < (t : ℝ)}) :
    bernsteinExcess μ s < (μ univ).toReal := by
  rw [bernsteinExcess_eq_mass_sub μ hs]
  linarith [bernsteinMoment_pos μ hs hmass 0]

/-- Every nonzero finite measure gives a strictly positive excess. -/
theorem bernsteinExcess_pos {L s : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] (hs : 0 < s) (hμ : μ ≠ 0) : 0 < bernsteinExcess μ s := by
  have hi : Integrable (fun t : Icc (0 : ℝ) L => s/(s+(t : ℝ))) μ :=
    (continuous_const.div (continuous_const.add continuous_subtype_val)
      (fun t => (add_pos_of_pos_of_nonneg hs t.prop.1).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg
    (fun t => div_nonneg hs.le (add_nonneg hs.le t.prop.1)) hi).mpr
  have hsupport : Function.support (fun t : Icc (0 : ℝ) L => s/(s+(t : ℝ))) = univ := by
    ext t
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (div_pos hs (add_pos_of_pos_of_nonneg hs t.prop.1)).ne'
  rw [hsupport]
  exact Measure.measure_univ_pos.mpr hμ

/-- Strict alternating derivative signs, as in Corollary 2.6. -/
theorem strict_derivative_signs_bernsteinExcess {L s : ℝ}
    (μ : Measure (Icc (0 : ℝ) L)) [IsFiniteMeasure μ] (hs : 0 < s)
    (hmass : 0 < μ {t | 0 < (t : ℝ)}) (r : ℕ) :
    0 < (-1 : ℝ)^r * iteratedDeriv (r+1) (bernsteinExcess μ) s := by
  rw [iteratedDeriv_bernsteinExcess μ r hs]
  have hsign : (-1 : ℝ)^r * (-1 : ℝ)^r = 1 := by
    rw [← mul_pow]
    simp
  have hfact : 0 < ((r+1).factorial : ℝ) := by positivity
  simpa only [← mul_assoc, hsign, one_mul] using
    mul_pos hfact (bernsteinMoment_pos μ hs hmass (r+1))

/-- Positive mass away from zero gives strict increase on the positive axis. -/
theorem strictMonoOn_bernsteinExcess {L : ℝ}
    (μ : Measure (Icc (0 : ℝ) L)) [IsFiniteMeasure μ]
    (hmass : 0 < μ {t | 0 < (t : ℝ)}) :
    StrictMonoOn (bernsteinExcess μ) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun s hs => (hasDerivAt_bernsteinExcess μ hs).continuousAt.continuousWithinAt)
  intro s hs
  have hs' : 0 < s := interior_subset hs
  rw [(hasDerivAt_bernsteinExcess μ hs').deriv]
  exact bernsteinMoment_pos μ hs' hmass 1

/-- The same hypothesis gives strict concavity on the positive axis. -/
theorem strictConcaveOn_bernsteinExcess {L : ℝ}
    (μ : Measure (Icc (0 : ℝ) L)) [IsFiniteMeasure μ]
    (hmass : 0 < μ {t | 0 < (t : ℝ)}) :
    StrictConcaveOn ℝ (Ioi 0) (bernsteinExcess μ) := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi 0)
    (fun s hs => (hasDerivAt_bernsteinExcess μ hs).continuousAt.continuousWithinAt)
  intro s hs
  have h := strict_derivative_signs_bernsteinExcess μ hs hmass 1
  simpa only [pow_one, neg_one_mul, iteratedDeriv_eq_iterate, neg_pos] using h

/-- At infinity the excess tends to the total mass of the representing measure. -/
theorem tendsto_bernsteinExcess_atTop {L : ℝ} (μ : Measure (Icc (0 : ℝ) L))
    [IsFiniteMeasure μ] :
    Tendsto (bernsteinExcess μ) atTop (𝓝 ((μ univ).toReal)) := by
  have hmeas : ∀ᶠ s : ℝ in atTop,
      AEStronglyMeasurable (fun t : Icc (0 : ℝ) L => s/(s+(t : ℝ))) μ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (continuous_const.div (continuous_const.add continuous_subtype_val)
      (fun t => (add_pos_of_pos_of_nonneg hs t.prop.1).ne')).aestronglyMeasurable
  have hbound : ∀ᶠ s : ℝ in atTop, ∀ᵐ t : Icc (0 : ℝ) L ∂μ,
      ‖s/(s+(t : ℝ))‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    apply ae_of_all
    intro t
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hs
      (add_pos_of_pos_of_nonneg hs t.prop.1))]
    exact (div_le_one (add_pos_of_pos_of_nonneg hs t.prop.1)).mpr
      (le_add_of_nonneg_right t.prop.1)
  have hlim : ∀ᵐ t : Icc (0 : ℝ) L ∂μ,
      Tendsto (fun s : ℝ => s/(s+(t : ℝ))) atTop (𝓝 (1 : ℝ)) := by
    apply ae_of_all
    intro t
    have ht : Tendsto (fun s : ℝ => s+(t : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right t.prop.1) tendsto_id
    have hl : Tendsto (fun s : ℝ => 1-(t : ℝ)/(s+(t : ℝ))) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.const_div_atTop (t : ℝ))
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hd : s+(t : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg hs t.prop.1).ne'
    field_simp
    ring
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    hmeas hbound (integrable_const _) hlim
  change Tendsto (fun s => ∫ t, s/(s+(t : ℝ)) ∂μ) atTop (𝓝 ((μ univ).toReal))
  simpa only [bernsteinExcess, integral_const, smul_eq_mul, mul_one,
    Measure.real_def] using h

/-- A modulus asymptotic identifies the mass once the representation has
been constructed. This is the limit step in the limiting-excess corollary. -/
theorem bernstein_mass_of_modulus_asymptotic {L θ : ℝ}
    (μ : Measure (Icc (0 : ℝ) L)) [IsFiniteMeasure μ] (q : ℝ → ℝ)
    (hrep : ∀ s > 0, q s = s + bernsteinExcess μ s)
    (hasymp : Tendsto (fun s => q s-s) atTop (𝓝 θ)) :
    (μ univ).toReal = θ := by
  apply tendsto_nhds_unique (tendsto_bernsteinExcess_atTop μ)
  apply hasymp.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [hrep s hs]
  ring

/-- With no atom at zero, the excess tends to zero as the parameter tends
to zero through positive values. Absolute continuity implies this hypothesis. -/
theorem tendsto_bernsteinExcess_zero {L : ℝ}
    (μ : Measure (Icc (0 : ℝ) L)) [IsFiniteMeasure μ]
    (hzero : μ {t | (t : ℝ) = 0} = 0) :
    Tendsto (bernsteinExcess μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpos : ∀ᵐ t : Icc (0 : ℝ) L ∂μ, 0 < (t : ℝ) := by
    rw [ae_iff]
    apply measure_mono_null ?_ hzero
    intro t ht
    exact le_antisymm (le_of_not_gt ht) t.prop.1
  have hmeas : ∀ᶠ s : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (fun t : Icc (0 : ℝ) L => s/(s+(t : ℝ))) μ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (continuous_const.div (continuous_const.add continuous_subtype_val)
      (fun t => (add_pos_of_pos_of_nonneg hs t.prop.1).ne')).aestronglyMeasurable
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᵐ t : Icc (0 : ℝ) L ∂μ,
      ‖s/(s+(t : ℝ))‖ ≤ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply ae_of_all
    intro t
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hs
      (add_pos_of_pos_of_nonneg hs t.prop.1))]
    exact (div_le_one (add_pos_of_pos_of_nonneg hs t.prop.1)).mpr
      (le_add_of_nonneg_right t.prop.1)
  have hlim : ∀ᵐ t : Icc (0 : ℝ) L ∂μ,
      Tendsto (fun s : ℝ => s/(s+(t : ℝ))) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [hpos] with t ht
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    convert hid.div (hid.add_const (t : ℝ))
      (by simpa only [zero_add] using ht.ne') using 1
    · rfl
    · simp only [zero_div]
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    hmeas hbound (integrable_const _) hlim
  change Tendsto (fun s => ∫ t, s/(s+(t : ℝ)) ∂μ) (𝓝[>] 0) (𝓝 (0 : ℝ))
  simpa only [integral_zero] using h

end Laguerre
