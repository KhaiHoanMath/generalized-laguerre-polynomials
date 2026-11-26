import Laguerre.RootParameterGeometry

/-!
# The canonical-log formula at regular boundary points

Finite limits of the canonical logarithms determine the actual modulus
boundary value. The limiting square-root sign is fixed by the proved
positive normalization of the global modulus.
-/

noncomputable section
namespace Laguerre
open Complex Filter Set Polynomial
open scoped Topology

/-- The exact canonical-log formula passes to every finite logarithmic
boundary value. The root values may be arbitrarily close to a crossing. -/
theorem upperBoundaryExtension_modulus_eq_of_log_limits {n : ℕ} {F G Q : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (hQ : ContinuousOn Q Complex.slitPlane)
    (hFr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s))
    (hGr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (G s))
    (hsq : ∀ s ∈ Complex.slitPlane, (Q s)^2 = F s*G s)
    (hQone : Q 1 = (‖F 1‖:ℂ))
    {x : ℝ} {a b : ℂ}
    (hFa : Tendsto (upperStripRootLog F) (𝓝[upperParameterPlane] (x:ℂ)) (𝓝 a))
    (hGb : Tendsto (upperStripRootLog G) (𝓝[upperParameterPlane] (x:ℂ)) (𝓝 b)) :
    upperBoundaryExtension Q (x:ℂ) =
      Complex.exp ((a+b-2*Real.pi*Complex.I)/2) := by
  apply extendFrom_eq (real_mem_closure_upperParameterPlane x)
  have ht := Complex.continuous_exp.continuousAt.tendsto.comp
    (((hFa.add hGb).sub_const (2*Real.pi*Complex.I)).div_const (2:ℂ))
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hslit : s ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (show 0 < s.im from hs).ne')
  exact (root_modulus_eq_upperStripRootLogs hF hG hQ hFr hGr hsq hQone s hslit).symm

end Laguerre
