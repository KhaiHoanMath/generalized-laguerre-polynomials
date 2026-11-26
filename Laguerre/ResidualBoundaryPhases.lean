import Laguerre.RootParameterGeometry
import Laguerre.RootLogBoundary

/-!
# Canonical phases of positive residual roots

Finite boundary values of the canonical logarithm have imaginary part
zero or 2π at positive residual roots. Continuity preserves this choice
on each connected interval of positive residual roots.
-/

namespace Laguerre
open Set Filter Complex Polynomial
open scoped Topology

/-- The only logarithm phases of a positive real number in the closed
canonical strip are its two endpoints. -/
theorem im_eq_zero_or_two_pi_of_exp_positive {ℓ : ℂ} {r : ℝ} (hr : 0 < r)
    (he : Complex.exp ℓ = (r:ℂ)) (hlo : 0 ≤ ℓ.im) (hhi : ℓ.im ≤ 2*Real.pi) :
    ℓ.im = 0 ∨ ℓ.im = 2*Real.pi := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (he.trans (Complex.exp_log (Complex.ofReal_ne_zero.mpr hr.ne')).symm)
  have him : ℓ.im = (k:ℝ)*(2*Real.pi) := by
    rw [hk,← Complex.ofReal_log hr.le]
    simp
  rw [him] at hlo hhi
  have hp : 0 < 2*Real.pi := by positivity
  have hk0 : 0 ≤ (k:ℝ) := by simpa using (div_le_iff₀ hp).mpr hlo
  have hk1 : (k:ℝ) ≤ 1 := by simpa only [div_self hp.ne'] using (le_div_iff₀ hp).mpr hhi
  have hk0' : 0 ≤ k := by exact_mod_cast hk0
  have hk1' : k ≤ 1 := by exact_mod_cast hk1
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl <;> simp [him]

/-- A boundary limit of the canonical root logarithm remains in its
closed strip. -/
theorem upperStripRootLog_boundary_im_bounds {n : ℕ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hroot : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s))
    {t : ℝ} {ℓ : ℂ}
    (hlim : Tendsto (upperStripRootLog F) (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 ℓ)) :
    0 ≤ ℓ.im ∧ ℓ.im ≤ 2*Real.pi := by
  have : (𝓝[upperParameterPlane] (t:ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (real_mem_closure_upperParameterPlane t)
  have him : Tendsto (fun s => (upperStripRootLog F s).im)
      (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 ℓ.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hlim
  have hs := (upperStripRootLog_spec hF hroot).2
  constructor
  · apply ge_of_tendsto him
    filter_upwards [self_mem_nhdsWithin] with s hsu
    exact (hs s hsu).2.1.le
  · apply le_of_tendsto him
    filter_upwards [self_mem_nhdsWithin] with s hsu
    exact (hs s hsu).2.2.le

/-- Every positive residual boundary root has a finite canonical-log
boundary phase equal to zero or 2π. -/
theorem exists_positive_residual_boundary_phase {n : ℕ} {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hroot : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s))
    {t r : ℝ} (hr : 0 < r)
    (hlim : Tendsto F (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (r:ℂ))) :
    ∃ ℓ : ℂ, Complex.exp ℓ = (r:ℂ) ∧
      Tendsto (upperStripRootLog F) (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 ℓ) ∧
      (ℓ.im = 0 ∨ ℓ.im = 2*Real.pi) := by
  obtain ⟨hL,hLe⟩ := upperStripRootLog_spec hF hroot
  obtain ⟨ℓ,hℓ,hLlim⟩ := exists_boundary_log_limit hL.continuousOn
    (fun s hs => (hLe s hs).1) hlim (Complex.ofReal_ne_zero.mpr hr.ne')
  obtain ⟨hlo,hhi⟩ := upperStripRootLog_boundary_im_bounds hF hroot hLlim
  exact ⟨ℓ,hℓ,hLlim,im_eq_zero_or_two_pi_of_exp_positive hr hℓ hlo hhi⟩

/-- A continuous phase taking only the two canonical endpoint values is
constant on every connected set. -/
theorem phase_constant_of_zero_or_two_pi {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {B : X → ℂ} (hB : ContinuousOn B S)
    (hphase : ∀ x ∈ S, (B x).im = 0 ∨ (B x).im = 2*Real.pi)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : (B a).im = (B b).im := by
  have him : ContinuousOn (fun x => (B x).im) S :=
    Complex.continuous_im.comp_continuousOn hB
  have impossible {x y : X} (hx : x ∈ S) (hy : y ∈ S)
      (h0 : (B x).im = 0) (h2 : (B y).im = 2*Real.pi) : False := by
    obtain ⟨z,hz,hze⟩ := hS.intermediate_value hx hy him
      (show Real.pi ∈ Icc (B x).im (B y).im by rw [h0,h2]; constructor <;> linarith [Real.pi_pos])
    rcases hphase z hz with hz0 | hz2 <;> linarith [Real.pi_pos]
  rcases hphase a ha with ha0 | ha2 <;> rcases hphase b hb with hb0 | hb2
  · rw [ha0,hb0]
  · exact (impossible ha hb ha0 hb2).elim
  · exact (impossible hb ha hb0 ha2).elim
  · rw [ha2,hb2]

/-- On a connected interval of positive residual boundary roots, the
canonical endpoint phase persists without changing sheets. -/
theorem phase_constant_of_positive_exp {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {B : X → ℂ} (hB : ContinuousOn B S)
    (hbounds : ∀ x ∈ S, 0 ≤ (B x).im ∧ (B x).im ≤ 2*Real.pi)
    (hexp : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ Complex.exp (B x) = (r:ℂ))
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : (B a).im = (B b).im := by
  apply phase_constant_of_zero_or_two_pi hS hB ?_ ha hb
  intro x hx
  obtain ⟨r,hr,he⟩ := hexp x hx
  exact im_eq_zero_or_two_pi_of_exp_positive hr he (hbounds x hx).1 (hbounds x hx).2

end Laguerre
