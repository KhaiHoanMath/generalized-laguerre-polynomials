import Laguerre.NegativeIntervals
import Laguerre.RootBoundaryModulus

/-!
# The sharp real tail of actual modulus boundary values

At and beyond the final singular parameter `1-n`, every polynomial
root is nonnegative real. Consequently any continued square root of
two actual root branches has real boundary values on that entire tail.
This supplies the sharp support endpoint needed for a future representing
measure construction; it does not itself construct that measure.
-/

namespace Laguerre
open Polynomial Complex

/-- The closed final parameter tail has only nonnegative real roots,
including possible zero roots at the last singular fiber. -/
theorem root_nonnegative_of_parameter_le_one_sub_degree {n : ℕ} {s : ℝ}
    (hs : s ≤ 1-(n : ℝ)) {z : ℂ} (hz : (H n (s : ℂ)).IsRoot z) :
    z.im = 0 ∧ 0 ≤ z.re := by
  by_cases hn : 2 ≤ n
  · have hex : ∃ t : ℝ, 0 ≤ t ∧ z = (t : ℂ) := by
      by_contra h
      push Not at h
      have hbound := (annulus_off_nonnegative_axis n hn s h hz).2
      linarith [norm_nonneg z]
    obtain ⟨t, ht, rfl⟩ := hex
    exact ⟨by simp, by simpa using ht⟩
  · have hcases : n=0 ∨ n=1 := by omega
    rcases hcases with rfl | rfl
    · simp [Polynomial.IsRoot.def] at hz
    · have he : z+(s : ℂ)=0 := by simpa [Polynomial.IsRoot.def] using hz
      rw [eq_neg_of_add_eq_zero_left he]
      constructor
      · simp
      · simp only [neg_re, ofReal_re]
        norm_num at hs
        linarith

/-- Actual modulus boundary values have zero imaginary part at every
parameter `t≤1-n`. The endpoint is included without a regularity premise. -/
theorem upper_modulus_im_eq_zero_on_sharp_tail {n : ℕ} (hn : 0<n)
    {f g q : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hg : ContinuousOn g rootUpperHalfPlane) (hq : ContinuousOn q rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hgr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (g s))
    (hsq : ∀ s ∈ rootUpperHalfPlane, (q s)^2=f s*g s)
    {t : ℝ} (ht : t ≤ 1-(n : ℝ)) : (upperRootExtension q t).im=0 := by
  have hreal : (t : ℂ) ∈ rootClosedUpperHalfPlane := by simp [rootClosedUpperHalfPlane]
  have hrootf := (continuousOn_upperRootExtension hn hf hfr).2.2 t hreal
  have hrootg := (continuousOn_upperRootExtension hn hg hgr).2.2 t hreal
  have hi := root_nonnegative_of_parameter_le_one_sub_degree ht hrootf
  have hj := root_nonnegative_of_parameter_le_one_sub_degree ht hrootg
  have hboundary := (continuousOn_upperModulusExtension hn hf hg hq hfr hgr hsq).2.2 t hreal
  apply Complex.sq_nonneg_iff.mp
  rw [hboundary]
  apply Complex.nonneg_iff.mpr
  simp only [Complex.mul_re, Complex.mul_im, hi.1, hj.1, mul_zero,
    zero_mul, add_zero, sub_zero]
  exact ⟨mul_nonneg hi.2 hj.2, True.intro⟩

/-- The reflected boundary imaginary part is continuous, including every
singular parameter. This is the boundary datum for the Poisson route. -/
theorem continuous_upper_modulus_boundary_im {n : ℕ} (hn : 0<n)
    {f g q : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hg : ContinuousOn g rootUpperHalfPlane) (hq : ContinuousOn q rootUpperHalfPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hgr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (g s))
    (hsq : ∀ s ∈ rootUpperHalfPlane, (q s)^2=f s*g s) :
    Continuous (fun t : ℝ => (upperRootExtension q (-(t : ℂ))).im) := by
  have hc := (continuousOn_upperModulusExtension hn hf hg hq hfr hgr hsq).1
  exact Complex.continuous_im.comp (hc.comp_continuous Complex.continuous_ofReal.neg
    (fun t => by simp [rootClosedUpperHalfPlane]))

/-- The reflected imaginary boundary datum vanishes outside the exact
compact interval `[0,n−1]`. This is a support statement for a continuous
function, not a construction of the representing measure. -/
theorem upper_modulus_boundary_im_support_subset {n : ℕ} (hn : 0<n)
    {f g q : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hg : ContinuousOn g rootUpperHalfPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hfr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hgr : ∀ s ∈ rootUpperHalfPlane, (H n s).IsRoot (g s))
    (hsq : ∀ s ∈ rootUpperHalfPlane, (q s)^2=f s*g s)
    (hreal : ∀ x : ℝ, 0<x → (q x).im=0) :
    Function.support (fun t : ℝ => (upperRootExtension q (-(t : ℂ))).im) ⊆
      Set.Icc 0 ((n : ℝ)-1) := by
  intro t ht
  change (upperRootExtension q (-(t : ℂ))).im≠0 at ht
  constructor
  · by_contra hneg
    have htneg : 0 < -t := by linarith
    have hmem : ((-t : ℝ) : ℂ) ∈ closure rootUpperHalfPlane := by
      simp [closure_rootUpperHalfPlane, rootClosedUpperHalfPlane]
    have he : upperRootExtension q ((-t : ℝ) : ℂ)=q ((-t : ℝ) : ℂ) :=
      extendFrom_eq hmem (hq _ (Complex.ofReal_mem_slitPlane.mpr htneg)).continuousAt.continuousWithinAt
    apply ht
    have hz : (upperRootExtension q ((-t : ℝ) : ℂ)).im=0 := by
      rw [he]
      exact hreal (-t) htneg
    simpa only [Complex.ofReal_neg] using hz
  · by_contra hlarge
    have htail : -t ≤ 1-(n : ℝ) := by linarith
    have hz := upper_modulus_im_eq_zero_on_sharp_tail hn hf hg
      (hq.continuousOn.mono rootUpperHalfPlane_subset_slitPlane) hfr hgr hsq htail
    exact ht (by simpa only [Complex.ofReal_neg] using hz)

end Laguerre
