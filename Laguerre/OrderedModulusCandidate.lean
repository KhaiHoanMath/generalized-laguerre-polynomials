import Laguerre.RootBoundarySign
import Laguerre.RootModulusDensity
import Laguerre.HermiteProbabilists

/-!
# Hermite mass and representation for each ordered root

Global uniqueness identifies a fixed ordered root and its normalized
modulus with the Hermite branch through the same root at parameter one.
The density candidate therefore has the actual Hermite mass and
Bernstein transform, with no asymptotic or representation hypothesis.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter MeasureTheory
open scoped Topology
attribute [local instance] Measure.Subtype.measureSpace

namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)
include B

/-- The modulus attached to a fixed ordered label has the actual Hermite
asymptotics, with the same Hermite root as its positive-axis root scaling. -/
theorem exists_modulus_hermite_asymptotics (hn : 2≤n) (i : Fin n) :
    ∃ w : ℂ, aeval w (Hermite.hermite n)=0 ∧
      Tendsto (fun s : ℝ => (B.root i s+(s:ℂ))/(Real.sqrt s:ℂ)) atTop (𝓝 w) ∧
      Tendsto (fun s => B.modulus i s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
        (𝓝 ((((n:ℝ)-1)/3+w.im^2/6:ℝ):ℂ)) := by
  obtain ⟨w,F,G,Q,hw,hF,hG,hQ,hbase,hr,hreal,hlim,_,hscale⟩ :=
    exists_root_modulus_through_with_hermite_asymptotics_and_scaling
      (by norm_num : (0:ℝ)<1)
      (by simpa only [Complex.ofReal_one] using B.isRoot i 1 Complex.one_mem_slitPlane)
  have hFbase : F 1=B.root i 1 := by simpa only [Complex.ofReal_one] using hbase
  have hfeq : EqOn (B.root i) F Complex.slitPlane :=
    global_root_branch_unique (by omega) Complex.isOpen_slitPlane isSimplyConnected_slitPlane
      (fun s hs => isRegularRootParameter_of_mem_slitPlane n hs)
      (B.root_analytic i).continuousOn hF.continuousOn (B.isRoot i)
      (fun s hs => (hr s hs).1) Complex.one_mem_slitPlane hFbase.symm
  have hQone : Q 1=(‖F 1‖:ℂ) := by simpa only [Complex.ofReal_one] using hreal 1 (by norm_num)
  have hFzero : F 1≠0 := by rw [hFbase]; exact B.root_ne_zero i Complex.one_mem_slitPlane
  have hGone : G 1=starRingEnd ℂ (F 1) := by
    apply mul_left_cancel₀ hFzero
    rw [←(hr 1 Complex.one_mem_slitPlane).2.2.2,hQone,Complex.mul_conj']
  have hGbase : B.root (Fin.rev i) 1=G 1 := by
    rw [hGone,hFbase]
    simpa only [Complex.ofReal_one] using B.positive_conjugate hn i (s:=1) (by norm_num)
  have hgeq : EqOn (B.root (Fin.rev i)) G Complex.slitPlane :=
    global_root_branch_unique (by omega) Complex.isOpen_slitPlane isSimplyConnected_slitPlane
      (fun s hs => isRegularRootParameter_of_mem_slitPlane n hs)
      (B.root_analytic (Fin.rev i)).continuousOn hG.continuousOn (B.isRoot (Fin.rev i))
      (fun s hs => (hr s hs).2.1) Complex.one_mem_slitPlane hGbase
  have hsq : EqOn (Q^2) ((B.modulus i)^2) Complex.slitPlane := by
    intro s hs
    change (Q s)^2=(B.modulus i s)^2
    rw [(hr s hs).2.2.2,B.modulus_square i hs,hfeq hs,hgeq hs]
  have hQbase : Q 1=B.modulus i 1 := by
    rw [hQone,hFbase]
    simpa only [Complex.ofReal_one] using
      (B.modulus_positive_axis hn i (s:=1) (by norm_num)).symm
  have hQeq : EqOn Q (B.modulus i) Complex.slitPlane :=
    isSimplyConnected_slitPlane.isPathConnected.isConnected.isPreconnected.eq_of_sq_eq
      hQ.continuousOn (B.modulus_analytic i).continuousOn hsq
      (fun {s} _ => B.modulus_ne_zero i s) Complex.one_mem_slitPlane hQbase
  refine ⟨w,hw,?_,?_⟩
  · apply hscale.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [hfeq (Complex.ofReal_mem_slitPlane.mpr hs)]
  · apply hlim.congr'
    filter_upwards [(show ∀ᶠ s : ℂ in cocompact ℂ ⊓ 𝓟 Complex.slitPlane,
        s∈Complex.slitPlane from
      eventually_inf_principal.mpr (Eventually.of_forall (fun _ ht => ht)))] with s hs
    rw [hQeq hs]

/-- The explicit boundary density of each ordered root has its actual
Hermite mass and represents the positive-axis root-modulus excess.
No asymptotic or representability premise is supplied. -/
theorem exists_candidate_spec (hn : 2≤n) (i : Fin n) :
    ∃ w : ℂ, aeval w (Hermite.hermite n)=0 ∧ w.re=0 ∧
      aeval |w.im| (Polynomial.hermite n)=0 ∧
      Tendsto (fun s : ℝ => (B.root i s+(s:ℂ))/(Real.sqrt s:ℂ)) atTop (𝓝 w) ∧
      IsFiniteMeasure (rootBoundaryCandidateMeasure n (B.modulus i)) ∧
      rootBoundaryCandidateMeasure n (B.modulus i) ≪ volume ∧
      rootBoundaryCandidateMeasure n (B.modulus i) univ=
        ENNReal.ofReal (((n:ℝ)-1)/3+w.im^2/6) ∧
      ∀ s : ℝ, 0<s → ‖B.root i s‖-s=
        bernsteinExcess (rootBoundaryCandidateMeasure n (B.modulus i)) s := by
  obtain ⟨w,hw,hscale,hlim⟩ := B.exists_modulus_hermite_asymptotics hn i
  have hr (s : ℂ) (hs : s∈Complex.slitPlane) :
      (H n s).IsRoot (B.root i s) ∧ (H n s).IsRoot (B.root (Fin.rev i) s) ∧
      B.modulus i s≠0 ∧ (B.modulus i s)^2=B.root i s*B.root (Fin.rev i) s :=
    ⟨B.isRoot i s hs,B.isRoot (Fin.rev i) s hs,B.modulus_ne_zero i s,B.modulus_square i hs⟩
  obtain ⟨hfinite,hmass,hrep⟩ := actualRootModulus_candidate_spec hn
    (B.root_analytic i) (B.root_analytic (Fin.rev i)) (B.modulus_analytic i)
    hr (fun _ hs => B.modulus_positive_axis hn i hs) hlim
  refine ⟨w,hw,Hermite.re_eq_zero_of_hermite_root hw,probabilists_hermite_abs_im_root hw,
    hscale,hfinite,rootBoundaryCandidateMeasure_absolutelyContinuous _ _,hmass,?_⟩
  intro s hs
  simpa only [B.modulus_positive_axis hn i hs,Complex.ofReal_re] using hrep s hs

end OrderedRootLogFamily
end Laguerre
