import Laguerre.Discriminant
import Laguerre.GaloisSign
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic

/-!
# Local analytic continuation of the Laguerre roots

Away from the finite set of crossing parameters there is a nonvanishing
analytic branch through each root. We apply the analytic inverse function
theorem to the two-variable map `(s,z) ↦ (s,H_{n,s}(z))`. Its second
partial derivative is invertible precisely at a simple root.
-/

namespace Laguerre

open Polynomial Finset Set Filter Complex
open scoped Topology

/-- None of the possibly vanishing factors of the constant term occurs. -/
def IsRegularRootParameter (n : ℕ) (s : ℂ) : Prop :=
  ∀ j : ℕ, j < n → s + (j : ℂ) ≠ 0

theorem isRegularRootParameter_of_im_ne_zero (n : ℕ) {s : ℂ} (hs : s.im ≠ 0) :
    IsRegularRootParameter n s := by
  intro j _ he
  apply hs
  simpa using congrArg Complex.im he

theorem root_ne_zero_of_regular_parameter {n : ℕ} {s z : ℂ}
    (hs : IsRegularRootParameter n s) (hz : (H n s).IsRoot z) : z ≠ 0 := by
  rintro rfl
  have hr : ∀ k ≤ n, rising s k ≠ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [rising_succ]
      exact mul_ne_zero (ih (by omega)) (hs k (by omega))
  exact hr n le_rfl (by simpa using hz.eq_zero)

theorem separable_H_of_regular_parameter {n : ℕ} {s : ℂ}
    (hs : IsRegularRootParameter n s) : (H n s).Separable := by
  cases n with
  | zero => simp
  | succ m =>
    apply (GaloisSign.discr_ne_zero_iff_separable _ (monic_H ..) (by simp)).mp
    rw [discr_H]
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
    · apply prod_ne_zero_iff.mpr
      intro j _
      exact pow_ne_zero _ (by exact_mod_cast (Nat.succ_ne_zero j))
    · apply prod_ne_zero_iff.mpr
      intro j hj
      exact pow_ne_zero _ (hs j (by have := mem_range.mp hj; omega))

private theorem analyticAt_eval_H (n : ℕ) (a : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => (H n w.1).eval w.2) a := by
  have hr (k : ℕ) : AnalyticAt ℂ (fun w : ℂ × ℂ => rising w.1 k) a := by
    induction k with
    | zero => simpa using (analyticAt_const (𝕜 := ℂ) (x := a) (v := (1:ℂ)))
    | succ k ih =>
      simp only [rising_succ]
      exact ih.mul (analyticAt_fst.add analyticAt_const)
  simp only [eval_H]
  exact (range (n+1)).analyticAt_fun_sum fun j _ =>
    (analyticAt_const.mul (hr _)).mul (analyticAt_snd.pow _)

/-- Simultaneously record the parameter and the value of the polynomial. -/
noncomputable def rootValueMap (n : ℕ) (w : ℂ × ℂ) : ℂ × ℂ :=
  (w.1,(H n w.1).eval w.2)

theorem analyticAt_rootValueMap (n : ℕ) (w : ℂ × ℂ) :
    AnalyticAt ℂ (rootValueMap n) w := analyticAt_fst.prod (analyticAt_eval_H n w)

/-- The parameter–value map is an analytic local isomorphism wherever the
derivative in the root coordinate is nonzero. -/
theorem polynomialValueMap_local_inverse {P : ℂ → ℂ[X]} {s z : ℂ}
    (ha : AnalyticAt ℂ (fun w : ℂ × ℂ => (P w.1).eval w.2) (s,z))
    (hd : (derivative (P s)).eval z ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      (e : (ℂ × ℂ) → ℂ × ℂ) = (fun w : ℂ × ℂ => (w.1,(P w.1).eval w.2)) ∧ (s,z) ∈ e.source ∧
        AnalyticAt ℂ e.symm ((fun w : ℂ × ℂ => (w.1,(P w.1).eval w.2)) (s,z)) := by
  let F := fun w : ℂ × ℂ => (P w.1).eval w.2
  let G := (fun w : ℂ × ℂ => (w.1,(P w.1).eval w.2))
  let D := fderiv ℂ F (s,z)
  let A := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod D
  have hF : AnalyticAt ℂ F (s,z) := ha
  have hG : AnalyticAt ℂ G (s,z) := analyticAt_fst.prod hF
  have hGA : HasStrictFDerivAt G A (s,z) := hasStrictFDerivAt_fst.prodMk hF.hasStrictFDerivAt
  have hD (y : ℂ) : D (0,y) = y * (derivative (P s)).eval z := by
    have hslice : HasFDerivAt (fun v : ℂ => (s,v))
        (ContinuousLinearMap.inr ℂ ℂ ℂ) z :=
      (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
    have hf := hF.hasStrictFDerivAt.hasFDerivAt.comp z hslice
    have hp := ((P s).hasDerivAt z).hasFDerivAt
    have he := hf.unique hp
    exact congrArg (fun T : ℂ →L[ℂ] ℂ => T y) he
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    obtain ⟨x,y⟩ := w
    have hx := congrArg Prod.fst hw
    change x = 0 at hx
    subst x
    have hy := congrArg Prod.snd hw
    change D (0,y) = 0 at hy
    rw [hD, mul_eq_zero] at hy
    simp [hy.resolve_right hd]
  let E : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr
      (LinearMap.surjective_of_injective (f := A.toLinearMap) hinj))
  have hGE : HasStrictFDerivAt G (E : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (s,z) := hGA
  let e := hGE.toOpenPartialHomeomorph G
  have hs0 : (s,z) ∈ e.source := hGE.mem_toOpenPartialHomeomorph_source
  exact ⟨e, rfl, hs0, e.analyticAt_symm' hs0 hG hGE.hasFDerivAt.fderiv⟩

/-- The analytic implicit branch at a simple root, with a neighborhood in the
two-dimensional space on which the branch parametrizes the entire zero set. -/
theorem analytic_polynomial_root_branch {P : ℂ → ℂ[X]} {s z : ℂ}
    (hA : AnalyticAt ℂ (fun w : ℂ × ℂ => (P w.1).eval w.2) (s,z))
    (hz : (P s).IsRoot z)
    (hd : (derivative (P s)).eval z ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f s ∧ f s = z ∧
      (∀ᶠ t in 𝓝 s, (P t).IsRoot (f t)) ∧
      ∀ᶠ w : ℂ × ℂ in 𝓝 (s,z), (P w.1).IsRoot w.2 ↔ w.2 = f w.1 := by
  let F := fun w : ℂ × ℂ => (P w.1).eval w.2
  obtain ⟨e, he, hs0, ha⟩ := polynomialValueMap_local_inverse hA hd
  have hgz : (fun w : ℂ × ℂ => (w.1,(P w.1).eval w.2)) (s,z) = (s,0) := Prod.ext rfl hz.eq_zero
  rw [hgz] at ha
  have ht0 : (s,0) ∈ e.target := by rw [← hgz, ← he]; exact e.map_source hs0
  let f := fun t : ℂ => (e.symm (t,0)).2
  have hpair : AnalyticAt ℂ (fun t : ℂ => (t,(0 : ℂ))) s :=
    analyticAt_id.prod analyticAt_const
  have h0 : e.symm (s,0) = (s,z) := by rw [← hgz, ← he]; exact e.left_inv hs0
  refine ⟨f, analyticAt_snd.comp (ha.comp_of_eq hpair rfl), congrArg Prod.snd h0, ?_, ?_⟩
  · filter_upwards [hpair.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht0)] with t ht
    have hh := e.right_inv ht
    rw [he] at hh
    change ((e.symm (t,0)).1, F (e.symm (t,0))) = (t,0) at hh
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    change (e.symm (t,0)).1 = t at h1
    change (P (e.symm (t,0)).1).eval (e.symm (t,0)).2 = 0 at h2
    rwa [h1] at h2
  · have heq : ∀ᶠ t in 𝓝 s, (t,(0:ℂ)) ∈ e.target :=
      hpair.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht0)
    have hnear := (continuous_fst.continuousAt (x := (s,z))).preimage_mem_nhds heq
    filter_upwards [e.open_source.mem_nhds hs0, hnear] with w hw ht
    constructor
    · intro hwz
      have hw' : e w = (w.1,0) := by rw [he]; exact Prod.ext rfl hwz.eq_zero
      have hh := e.left_inv hw
      rw [hw'] at hh
      exact (congrArg Prod.snd hh).symm
    · intro hy
      have hh := e.right_inv ht
      rw [he] at hh
      change ((e.symm (w.1,0)).1, F (e.symm (w.1,0))) = (w.1,0) at hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      change (e.symm (w.1,0)).1 = w.1 at h1
      change (P (e.symm (w.1,0)).1).eval (e.symm (w.1,0)).2 = 0 at h2
      change (P w.1).eval w.2 = 0
      change w.2 = (e.symm (w.1,0)).2 at hy
      rwa [h1, ← hy] at h2

/-- The analytic implicit branch at a simple root, with a neighborhood in the
two-dimensional space on which the branch parametrizes the entire zero set. -/
theorem analytic_root_branch_of_simple {n : ℕ} {s z : ℂ} (hz : (H n s).IsRoot z)
    (hd : (derivative (H n s)).eval z ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f s ∧ f s = z ∧
      (∀ᶠ t in 𝓝 s, (H n t).IsRoot (f t)) ∧
      ∀ᶠ w : ℂ × ℂ in 𝓝 (s,z), (H n w.1).IsRoot w.2 ↔ w.2 = f w.1 :=
  analytic_polynomial_root_branch (analyticAt_eval_H n _) hz hd

/-- Every root at a regular parameter belongs to a locally unique,
nonvanishing holomorphic root branch. -/
theorem analytic_root_branch {n : ℕ} {s z : ℂ} (hs : IsRegularRootParameter n s)
    (hz : (H n s).IsRoot z) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f s ∧ f s = z ∧
      (∀ᶠ t in 𝓝 s, (H n t).IsRoot (f t) ∧ f t ≠ 0) ∧
      ∀ᶠ w : ℂ × ℂ in 𝓝 (s,z), (H n w.1).IsRoot w.2 ↔ w.2 = f w.1 := by
  have hsep := separable_H_of_regular_parameter hs
  have hd := hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using hz.eq_zero)
  obtain ⟨f,ha,hf,hr,hu⟩ := analytic_root_branch_of_simple hz (by simpa using hd)
  refine ⟨f,ha,hf,?_,hu⟩
  exact hr.and (ha.continuousAt.eventually_ne (hf ▸ root_ne_zero_of_regular_parameter hs hz))

end Laguerre
