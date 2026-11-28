import Laguerre.OrderedModulusCandidate
import Laguerre.RootModulusExactSupport
import Laguerre.RootModulusMain

/-!
# Root-modulus theorem with explicit density and exact support

The normalized ordered family has the explicit boundary-density measure,
the exact Hermite mass, support `[0,n-1-min(i,n-1-i)]`, and both strict
mass bounds. The statement also includes uniqueness, smoothness, all
strict derivative signs, and the actual Hermite scaling and remainder.
Every continuous actual root branch belongs to this ordered family.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter MeasureTheory
open scoped Topology ContDiff
attribute [local instance] Measure.Subtype.measureSpace

namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)
include B

/-- The complete root-modulus theorem for each ordered label, including
the explicit density, exact branch-specific support, and sharp mass
bounds. The Hermite zero is tied to the same actual root by its scaling
limit and `O(1)` remainder. No representation, asymptotic, or support
hypothesis is supplied. -/
theorem sharp_root_modulus_theorem (hn : 2≤n) (i : Fin n) :
    ∃ w : ℂ, aeval w (Hermite.hermite n)=0 ∧ w.re=0 ∧
      aeval |w.im| (Polynomial.hermite n)=0 ∧
      Tendsto (fun s : ℝ => (B.root i s+(s:ℂ))/(Real.sqrt s:ℂ)) atTop (𝓝 w) ∧
      (fun s : ℝ => B.root i s+(s:ℂ)-w*(Real.sqrt s:ℂ))
        =O[atTop] (fun _ => (1:ℂ)) ∧
      IsFiniteMeasure (rootBoundaryCandidateMeasure n (B.modulus i)) ∧
      rootBoundaryCandidateMeasure n (B.modulus i) ≪ volume ∧
      rootBoundaryCandidateMeasure n (B.modulus i) univ=
        ENNReal.ofReal (((n:ℝ)-1)/3+w.im^2/6) ∧
      (Measure.map (fun t : Icc (0:ℝ) ((n:ℝ)-1) => (t:ℝ))
        (rootBoundaryCandidateMeasure n (B.modulus i))).support=
          Icc 0 (supportLength i:ℝ) ∧
      (∀ s : ℝ, 0<s → ‖B.root i s‖=s+
        bernsteinExcess (rootBoundaryCandidateMeasure n (B.modulus i)) s) ∧
      (∀ s : ℝ, 0<s →
        (((n:ℝ)-1)/3+w.im^2/6)*s/(s+(supportLength i:ℝ)) < ‖B.root i s‖-s ∧
        ‖B.root i s‖-s < ((n:ℝ)-1)/3+w.im^2/6) ∧
      (∀ ν : Measure (Icc (0:ℝ) ((n:ℝ)-1)), IsFiniteMeasure ν →
        (∀ s : ℝ, 0<s → ‖B.root i s‖=s+bernsteinExcess ν s) →
        ν=rootBoundaryCandidateMeasure n (B.modulus i)) ∧
      ContDiffOn ℝ ∞ (fun s : ℝ => ‖B.root i s‖-s) (Ioi 0) ∧
      (∀ s : ℝ, 0<s → ∀ r : ℕ,
        0<(-1:ℝ)^r*iteratedDeriv (r+1) (fun s : ℝ => ‖B.root i s‖-s) s) ∧
      StrictMonoOn (fun s : ℝ => ‖B.root i s‖-s) (Ioi 0) ∧
      StrictConcaveOn ℝ (Ioi 0) (fun s : ℝ => ‖B.root i s‖-s) := by
  obtain ⟨w,hw,hwre,hwprob,hscale,hfinite,hac,hmass,hrep⟩ := B.exists_candidate_spec hn i
  let : IsFiniteMeasure (rootBoundaryCandidateMeasure n (B.modulus i)) := hfinite
  have hcont : ContinuousOn (fun s : ℝ => B.root i s) (Ioi 0) :=
    (B.root_analytic i).continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hs => Complex.ofReal_mem_slitPlane.mpr hs)
  have hroot (s : ℝ) (hs : 0<s) : (H n (s:ℂ)).IsRoot (B.root i s) :=
    B.isRoot i s (Complex.ofReal_mem_slitPlane.mpr hs)
  have hrem := root_hermite_remainder_of_scaling_limit (by omega : 0<n) hcont hroot hscale
  have hθ : 0<((n:ℝ)-1)/3+w.im^2/6 := by
    have hnR : (2:ℝ)≤n := by exact_mod_cast hn
    nlinarith [sq_nonneg w.im]
  have haway : 0<rootBoundaryCandidateMeasure n (B.modulus i) {t | 0<(t:ℝ)} := by
    have he : {t : Icc (0:ℝ) ((n:ℝ)-1) | 0<(t:ℝ)}
        =ᵐ[rootBoundaryCandidateMeasure n (B.modulus i)] Set.univ := by
      filter_upwards [B.candidate_coordinate_interior_ae hn i] with t ht
      exact propext ⟨fun _ => True.intro,fun _ => ht.1⟩
    rw [measure_congr he]
    exact B.candidate_mass_pos hn i
  obtain ⟨hsmooth,hsigns,hmono,hconcave⟩ :=
    strict_bernstein_consequences_of_representation
      (rootBoundaryCandidateMeasure n (B.modulus i)) hrep haway
  refine ⟨w,hw,hwre,hwprob,hscale,hrem,hfinite,hac,hmass,
    B.candidate_map_support hn i,?_,?_,?_,hsmooth,hsigns,hmono,hconcave⟩
  · intro s hs
    linarith [hrep s hs]
  · intro s hs
    have h := B.candidate_strict_bernstein_bounds hn i hs
    rw [hmass,ENNReal.toReal_ofReal hθ.le,←hrep s hs] at h
    exact h
  · intro ν hν hνrep
    let : IsFiniteMeasure ν := hν
    apply measure_eq_of_bernsteinExcess_eq
    intro s hs
    linarith [hνrep s hs,hrep s hs]

end OrderedRootLogFamily

/-- Every continuous actual positive-axis root branch is exactly one
of the ordered analytic branches. Thus the indexed sharp theorem covers
every branch appearing in the manuscript. -/
theorem exists_ordered_root_branch_eq {n : ℕ} (hn : 2≤n)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0<s → (H n (s:ℂ)).IsRoot (f s)) :
    ∃ B : OrderedRootLogFamily n, ∃ i : Fin n,
      ∀ s : ℝ, 0<s → f s=B.root i s := by
  obtain ⟨B⟩ := exists_orderedRootLogFamily hn
  obtain ⟨i,hi⟩ := B.fiber_surjective 1 Complex.one_mem_slitPlane (f 1)
    (by simpa only [Complex.ofReal_one] using hr 1 (by norm_num))
  refine ⟨B,i,?_⟩
  apply continuous_root_eq_analytic_branch (by omega) hf hr (B.root_analytic i) (B.isRoot i)
    (by norm_num : (0:ℝ)<1)
  simpa only [Complex.ofReal_one] using hi


end Laguerre
