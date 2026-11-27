import Laguerre.RootRepGlobal
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Continuation for a fixed-degree monic analytic polynomial family

This generalizes the proper-covering argument for the original Laguerre
family to the polynomial family regularized at the Hermite limit. Every
root extends on a simply connected open set of simple fibers. The inputs
are coefficient continuity, joint analyticity, and the fixed monic degree;
no global branch is assumed.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset Set Filter Complex
open scoped Topology NNReal

/-- A globally analytic monic polynomial family of a fixed degree. -/
structure AnalyticMonicPolynomialFamily (n : ℕ) where
  polynomial : ℂ → ℂ[X]
  monic_degree : ∀ s, (polynomial s).IsMonicOfDegree n
  continuous_coeff : ∀ k, Continuous (fun s => (polynomial s).coeff k)
  analytic_eval : ∀ w : ℂ × ℂ,
    AnalyticAt ℂ (fun a : ℂ × ℂ => (polynomial a.1).eval a.2) w

namespace AnalyticMonicPolynomialFamily
variable {n : ℕ} (P : AnalyticMonicPolynomialFamily n)

def valueMap (w : ℂ × ℂ) : ℂ × ℂ := (w.1, (P.polynomial w.1).eval w.2)

def IsRegular (s : ℂ) : Prop :=
  ∀ z, (P.polynomial s).IsRoot z → (derivative (P.polynomial s)).eval z ≠ 0

def regularZeroValues : Set (ℂ × ℂ) := {y | y.2 = 0 ∧ P.IsRegular y.1}

private theorem fiber_monic_degree (hn : 0 < n) (y : ℂ × ℂ) :
    (P.polynomial y.1 - C y.2).IsMonicOfDegree n :=
  (P.monic_degree y.1).sub (by simpa only [natDegree_C] using hn)

def fiberBound (y : ℂ × ℂ) : ℝ≥0 := (P.polynomial y.1 - C y.2).cauchyBound

theorem continuous_fiberBound (hn : 0 < n) : Continuous P.fiberBound := by
  have he (y : ℂ × ℂ) : P.fiberBound y =
      (range n).sup (fun k => ‖(P.polynomial y.1 - C y.2).coeff k‖₊) + 1 := by
    simp [fiberBound, cauchyBound, (P.fiber_monic_degree hn y).natDegree_eq,
      (P.fiber_monic_degree hn y).monic.leadingCoeff]
  change Continuous (fun y => P.fiberBound y)
  simp_rw [he]
  apply (Continuous.finset_sup_apply fun k _ => ?_).add continuous_const
  apply Continuous.nnnorm
  simp only [coeff_sub, coeff_C]
  apply ((P.continuous_coeff k).comp continuous_fst).sub
  by_cases hk : k = 0
  · simp only [hk, ite_true]; exact continuous_snd
  · simp only [hk, ite_false]; exact continuous_const

theorem continuous_valueMap : Continuous P.valueMap :=
  continuous_iff_continuousAt.mpr fun w =>
    (analyticAt_fst.prod (P.analytic_eval w)).continuousAt

/-- Properness follows from the continuous Cauchy bound on every fiber. -/
theorem isProperMap_valueMap (hn : 0 < n) : IsProperMap P.valueMap := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨P.continuous_valueMap, ?_⟩
  intro K hK
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hK.isClosed.preimage P.continuous_valueMap, ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hK.bddAbove_image (P.continuous_fiberBound hn).continuousOn
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max R (M : ℝ), ?_⟩
  intro w hw
  have hfst : ‖w.1‖ ≤ R := (norm_fst_le (P.valueMap w)).trans (hR _ hw)
  have hroot : (P.polynomial w.1 - C ((P.polynomial w.1).eval w.2)).IsRoot w.2 := by
    simp [IsRoot.def]
  have hnorm := hroot.norm_lt_cauchyBound
    (P.fiber_monic_degree hn (P.valueMap w)).monic.ne_zero
  change ‖w.2‖₊ < P.fiberBound (P.valueMap w) at hnorm
  have hsnd : ‖w.2‖₊ ≤ M := hnorm.le.trans (hM ⟨_, hw, rfl⟩)
  rw [Prod.norm_def]
  exact max_le (hfst.trans (le_max_left _ _))
    ((show ‖w.2‖ ≤ (M : ℝ) from hsnd).trans (le_max_right _ _))

theorem finite_valueMap_fiber (hn : 0 < n) (y : ℂ × ℂ) :
    (P.valueMap ⁻¹' {y}).Finite := by
  apply ((finite_singleton y.1).prod
    (finite_setOfPred_isRoot (P.fiber_monic_degree hn y).monic.ne_zero)).subset
  rintro ⟨s,z⟩ h
  change P.valueMap (s,z) = y at h
  have hs := congrArg Prod.fst h
  have hz := congrArg Prod.snd h
  change s = y.1 at hs
  change (P.polynomial s).eval z = y.2 at hz
  refine ⟨hs, ?_⟩
  change (P.polynomial y.1 - C y.2).eval z = 0
  simp only [eval_sub, eval_C]
  rw [← hs, hz, sub_self]

theorem isCoveringMapOn_valueMap (hn : 0 < n) :
    IsCoveringMapOn P.valueMap P.regularZeroValues := by
  apply (P.isProperMap_valueMap hn).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => P.finite_valueMap_fiber hn y)
  intro w hw
  have hroot : (P.polynomial w.1).IsRoot w.2 := hw.1
  have hd := hw.2 w.2 hroot
  obtain ⟨e, he, hw, _⟩ := polynomialValueMap_local_inverse (P.analytic_eval w) hd
  exact ⟨e, hw, he.symm⟩

/-- A simple root has a global analytic branch on a simply connected
open set of simple fibers of the actual polynomial family. -/
theorem exists_analytic_root (hn : 0 < n)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hregular : ∀ s ∈ U, P.IsRegular s)
    {s₀ z₀ : ℂ} (hs₀ : s₀ ∈ U) (hz₀ : (P.polynomial s₀).IsRoot z₀) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ f s₀ = z₀ ∧
      ∀ s ∈ U, (P.polynomial s).IsRoot (f s) := by
  classical
  have := hUc.simplyConnectedSpace
  have := hUo.locallyPathConnectedSpace
  let g : C(U, ℂ × ℂ) := ⟨fun s => (s.val, 0), by fun_prop⟩
  have he : P.valueMap (s₀,z₀) = g ⟨s₀,hs₀⟩ := Prod.ext rfl hz₀.eq_zero
  obtain ⟨F, ⟨hF₀, hFlift⟩, _⟩ :=
    (P.isCoveringMapOn_valueMap hn).existsUnique_continuousMap_lifts g he
      (fun s => ⟨rfl, hregular s.val s.property⟩)
  let f : ℂ → ℂ := fun s => if hs : s ∈ U then (F ⟨s,hs⟩).2 else 0
  have hf (s : U) : f s.val = (F s).2 := by simp [f]
  have hcont : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_snd.comp F.continuous using 1
    ext s
    exact hf s
  have hroots (s : ℂ) (hs : s ∈ U) : (P.polynomial s).IsRoot (f s) := by
    have heq := congr_fun hFlift (⟨s,hs⟩ : U)
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    change (F ⟨s,hs⟩).1 = s at hfst
    change (P.polynomial (F ⟨s,hs⟩).1).eval (F ⟨s,hs⟩).2 = 0 at hsnd
    change (P.polynomial s).eval (f s) = 0
    rwa [hfst, ← hf ⟨s,hs⟩] at hsnd
  refine ⟨f, ?_, ?_, hroots⟩
  · intro s hs
    obtain ⟨g, hga, _, _, hgu⟩ := analytic_polynomial_root_branch
      (P.analytic_eval (s, f s)) (hroots s hs) (hregular s hs (f s) (hroots s hs))
    have hp : ContinuousAt (fun t : ℂ => (t,f t)) s :=
      continuousAt_id.prodMk (hcont.continuousAt (hUo.mem_nhds hs))
    apply hga.congr
    filter_upwards [hUo.mem_nhds hs, hp.tendsto.eventually hgu] with t ht htu
    exact (htu.mp (hroots t ht)).symm
  · rw [hf ⟨s₀,hs₀⟩]
    exact congrArg Prod.snd hF₀

/-- Distinct initial roots remain distinct throughout a regular domain. -/
theorem analytic_roots_eq_of_eq (hn : 0 < n)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hregular : ∀ s ∈ U, P.IsRegular s)
    {f g : ℂ → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfr : ∀ s ∈ U, (P.polynomial s).IsRoot (f s))
    (hgr : ∀ s ∈ U, (P.polynomial s).IsRoot (g s))
    {s₀ : ℂ} (hs₀ : s₀ ∈ U) (h₀ : f s₀ = g s₀) : EqOn f g U := by
  have := hUc.simplyConnectedSpace
  have := hUo.locallyPathConnectedSpace
  let p : C(U, ℂ × ℂ) := ⟨fun s => (s.val, 0), by fun_prop⟩
  let F : C(U, ℂ × ℂ) := ⟨fun s => (s.val, f s.val),
    continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp hf)⟩
  let G : C(U, ℂ × ℂ) := ⟨fun s => (s.val, g s.val),
    continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp hg)⟩
  have he : P.valueMap (s₀, f s₀) = p ⟨s₀, hs₀⟩ := Prod.ext rfl (hfr s₀ hs₀).eq_zero
  obtain ⟨L, _, hL⟩ :=
    (P.isCoveringMapOn_valueMap hn).existsUnique_continuousMap_lifts p he
      (fun s => ⟨rfl, hregular s.val s.property⟩)
  have hF : F = L := hL F ⟨rfl, funext fun s =>
    Prod.ext rfl (hfr s.val s.property).eq_zero⟩
  have hG : G = L := hL G ⟨Prod.ext rfl h₀.symm, funext fun s =>
    Prod.ext rfl (hgr s.val s.property).eq_zero⟩
  intro s hs
  exact congrArg (fun q : C(U, ℂ × ℂ) => (q ⟨s,hs⟩).2) (hF.trans hG.symm)

end AnalyticMonicPolynomialFamily
end Laguerre
