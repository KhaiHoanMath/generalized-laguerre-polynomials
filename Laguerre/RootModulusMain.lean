import Laguerre.RootModulusMeasure
import Laguerre.RootModulusConsequences
import Laguerre.HermiteProbabilists
import Laguerre.RootHermiteRemainder

/-!
# Theorem 1.3: the complete root-modulus statement

Every continuous choice of an actual root on the positive real parameter
axis has a unique finite positive absolutely continuous representing
measure on `[0,n-1]`. Its mass is the exact Hermite constant. The modulus
excess is smooth, strictly increasing, strictly concave, and has strict
alternating derivative signs in every positive order.

The Hermite polynomial used internally has generating series
`exp(T*w+w²/2)`, so its roots are purely imaginary. The paper's absolute
Hermite zero is `|w.im|`, whose square is `w.im²` in the mass formula.
The statement identifies it as a root of Mathlib's `Polynomial.hermite`.
No measure, boundary reconstruction, logarithmic estimate, or asymptotic
statement is supplied as a hypothesis of the theorem below.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter MeasureTheory
open scoped Topology ContDiff
attribute [local instance] Measure.Subtype.measureSpace

/-- The complete root-modulus assertion of Theorem 1.3, for an arbitrary
continuous positive-axis root branch in every degree at least two. -/
theorem root_modulus_theorem {n : ℕ} (hn : 2≤n)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0<s → (H n (s : ℂ)).IsRoot (f s)) :
    ∃ w : ℂ, ∃ μ : Measure (Icc (0 : ℝ) ((n : ℝ)-1)),
      aeval w (Hermite.hermite n)=0 ∧ w.re=0 ∧
      aeval |w.im| (Polynomial.hermite n)=0 ∧
      Tendsto (fun s : ℝ => (f s+(s : ℂ))/(Real.sqrt s : ℂ)) atTop (𝓝 w) ∧
      (fun s : ℝ => f s+(s : ℂ)-w*(Real.sqrt s : ℂ))
        =O[atTop] (fun _ => (1 : ℂ)) ∧
      IsFiniteMeasure μ ∧ μ ≪ volume ∧
      μ {t | (t : ℝ)=0}=0 ∧
      μ univ=ENNReal.ofReal (((n : ℝ)-1)/3+w.im^2/6) ∧
      (∀ s : ℝ, 0<s → ‖f s‖=s+bernsteinExcess μ s) ∧
      (∀ ν : Measure (Icc (0 : ℝ) ((n : ℝ)-1)), IsFiniteMeasure ν →
        (∀ s : ℝ, 0<s → ‖f s‖=s+bernsteinExcess ν s) → ν=μ) ∧
      ContDiffOn ℝ ∞ (fun s : ℝ => ‖f s‖-s) (Ioi 0) ∧
      (∀ s : ℝ, 0<s → ∀ r : ℕ,
        0<(-1 : ℝ)^r*iteratedDeriv (r+1) (fun s : ℝ => ‖f s‖-s) s) ∧
      StrictMonoOn (fun s : ℝ => ‖f s‖-s) (Ioi 0) ∧
      StrictConcaveOn ℝ (Ioi 0) (fun s : ℝ => ‖f s‖-s) := by
  obtain ⟨w,g,hw,hg,hbase,hgr,hscale,μ,hfinite,hac,hzero,hmass,hform,hunique⟩ :=
    exists_root_branch_absolutelyContinuous_bernstein_measure hn
      (by norm_num : (0 : ℝ)<1) (hr 1 (by norm_num))
  have := hfinite
  have he := continuous_root_eq_analytic_branch (by omega : 0<n) hf hr hg hgr
    (by norm_num : (0 : ℝ)<1) hbase
  have hscaleF : Tendsto (fun s : ℝ => (f s+(s : ℂ))/(Real.sqrt s : ℂ))
      atTop (𝓝 w) := by
    apply hscale.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [he s hs]
  have hrep (s : ℝ) (hs : 0<s) : ‖f s‖-s=bernsteinExcess μ s := by
    rw [he s hs]
    exact hform s hs
  have hwre : w.re=0 := Hermite.re_eq_zero_of_hermite_root hw
  have hθ : 0<((n : ℝ)-1)/3+w.im^2/6 := by
    have hn' : (2 : ℝ)≤n := by exact_mod_cast hn
    nlinarith [sq_nonneg w.im]
  have hmasspos : 0<μ univ := by
    rw [hmass]
    exact ENNReal.ofReal_pos.mpr hθ
  have haway := positive_mass_away_from_zero_of_zero_atom μ hmasspos hzero
  obtain ⟨hsmooth,hsigns,hmono,hconcave⟩ :=
    strict_bernstein_consequences_of_representation μ hrep haway
  have hremainder := root_hermite_remainder_of_scaling_limit
    (by omega : 0<n) hf hr hscaleF
  refine ⟨w,μ,hw,hwre,probabilists_hermite_abs_im_root hw,hscaleF,hremainder,hfinite,hac,hzero,
    hmass,?_,?_,hsmooth,hsigns,hmono,hconcave⟩
  · intro s hs
    linarith [hrep s hs]
  · intro ν hν hνrep
    apply hunique ν hν
    intro s hs
    rw [←he s hs]
    linarith [hνrep s hs]

end Laguerre
