import Laguerre.ResidualCrossingGerm
import Laguerre.RootBoundaryGap

/-!
# Crossings with two positive residual roots

Actual positive residual germs make the square of the modulus positive
on both real sides of a crossing. The continuous upper boundary modulus
is therefore real there, supplying the required nonnegative sign sample.
-/

namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

/-- If both limiting roots are positive residual roots, the actual
modulus boundary is real throughout a neighborhood of the crossing.
The conclusion holds on both real sides, without a prior sign assumption. -/
theorem eventually_modulus_boundary_im_zero_of_positive_residuals {n : ℕ} (hn : 0 < n)
    {F G Q : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hG : AnalyticOnNhd ℂ G upperParameterPlane)
    (hQ : ContinuousOn Q upperParameterPlane)
    (hroots : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s) ∧ (H n s).IsRoot (G s))
    (hsquare : ∀ s ∈ upperParameterPlane, (Q s)^2 = F s*G s)
    {t r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hwr₁ : (H n (t:ℂ)).IsRoot (r₁:ℂ)) (hwr₂ : (H n (t:ℂ)).IsRoot (r₂:ℂ))
    (hFlim : Tendsto F (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (r₁:ℂ)))
    (hGlim : Tendsto G (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (r₂:ℂ))) :
    ∀ᶠ x : ℝ in 𝓝 t, (upperBoundaryExtension Q (x:ℂ)).im = 0 := by
  obtain ⟨f,_,_,_,_,_,_,_,_,hf⟩ := exists_positive_residual_crossing_germ hF
    (fun s hs => (hroots s hs).1) hr₁ hwr₁ hFlim
  obtain ⟨g,_,_,_,_,_,_,_,_,hg⟩ := exists_positive_residual_crossing_germ hG
    (fun s hs => (hroots s hs).2) hr₂ hwr₂ hGlim
  filter_upwards [hf,hg] with x hfx hgx
  have hFvalue : upperBoundaryExtension F (x:ℂ) = f (x:ℂ) :=
    extendFrom_eq (real_mem_closure_upperParameterPlane x) hfx.2.2.2.1
  have hGvalue : upperBoundaryExtension G (x:ℂ) = g (x:ℂ) :=
    extendFrom_eq (real_mem_closure_upperParameterPlane x) hgx.2.2.2.1
  have hsquarex := upperBoundaryExtension_modulus_sq hn hF.continuousOn hG.continuousOn hQ
    hroots hsquare (x:ℂ) (show (x:ℂ) ∈ closedUpperParameterPlane by change 0 ≤ (x:ℂ).im; simp)
  rw [hFvalue,hGvalue] at hsquarex
  exact im_eq_zero_of_sq_eq_nonnegative_product hsquarex hfx.1 hgx.1 hfx.2.1.le hgx.2.1.le

/-- The both-residual crossing case supplies a real boundary value in the
immediately preceding unit interval. -/
theorem exists_left_modulus_boundary_im_zero_of_positive_residuals {n : ℕ} (hn : 0 < n)
    {F G Q : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F upperParameterPlane)
    (hG : AnalyticOnNhd ℂ G upperParameterPlane)
    (hQ : ContinuousOn Q upperParameterPlane)
    (hroots : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s) ∧ (H n s).IsRoot (G s))
    (hsquare : ∀ s ∈ upperParameterPlane, (Q s)^2 = F s*G s)
    {t r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hwr₁ : (H n (t:ℂ)).IsRoot (r₁:ℂ)) (hwr₂ : (H n (t:ℂ)).IsRoot (r₂:ℂ))
    (hFlim : Tendsto F (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (r₁:ℂ)))
    (hGlim : Tendsto G (𝓝[upperParameterPlane] (t:ℂ)) (𝓝 (r₂:ℂ))) :
    ∃ x ∈ Ioo (t-1) t, (upperBoundaryExtension Q (x:ℂ)).im = 0 := by
  have hnear := eventually_modulus_boundary_im_zero_of_positive_residuals hn hF hG hQ
    hroots hsquare hr₁ hr₂ hwr₁ hwr₂ hFlim hGlim
  have hx : ∀ᶠ x : ℝ in 𝓝[<] t,
      t-1 < x ∧ x < t ∧ (upperBoundaryExtension Q (x:ℂ)).im = 0 := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ x : ℝ in 𝓝 t, t-1 < x from Ioi_mem_nhds (by linarith)).filter_mono
        nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hzero hlo hhi
    exact ⟨hlo,hhi,hzero⟩
  obtain ⟨x,hlo,hhi,hzero⟩ := hx.exists
  exact ⟨x,⟨hlo,hhi⟩,hzero⟩

end Laguerre
