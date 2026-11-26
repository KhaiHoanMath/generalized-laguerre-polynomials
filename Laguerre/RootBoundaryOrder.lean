import Laguerre.RootBoundary
import Laguerre.RootBoundaryRays

/-!
# Preservation of logarithmic boundary order

On a connected set of regular real parameters, a branch that is not
positive at one point never becomes positive. A continuous logarithm with
imaginary part initially in `(0,2π)` remains in that interval. The complete
ray-separation theorem then prevents two distinct branches from exchanging
the order of their logarithmic arguments. These statements apply directly
to the analytic boundary extensions of the global root branches.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex

/-- A branch off the positive real axis at one regular real parameter
remains off that axis on every connected regular real parameter domain. -/
theorem continuous_real_parameter_root_branch_not_positive
    {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {n : ℕ} (hn : 0<n)
    {p : A → ℝ} {f : A → ℂ} (hp : Continuous p)
    (hregular : ∀ a, IsRegularRootParameter n (p a:ℂ))
    (hf : Continuous f) (hfr : ∀ a, (H n (p a:ℂ)).IsRoot (f a))
    (a₀ : A) (h₀ : ¬((f a₀).im=0 ∧ 0<(f a₀).re)) :
    ∀ a, ¬((f a).im=0 ∧ 0<(f a).re) := by
  intro a ha
  exact h₀ (continuous_real_parameter_root_branch_positive hn hp hregular hf hfr
    a ha.1 ha.2 a₀)

/-- Logarithmic arguments equal to either endpoint `0` or `2π` exponentiate
to a strictly positive real value. -/
theorem exp_positive_of_im_eq_endpoint {L : ℂ} (hL : L.im=0 ∨ L.im=2*Real.pi) :
    (Complex.exp L).im=0 ∧ 0<(Complex.exp L).re := by
  rcases hL with hL | hL
  · simp only [Complex.exp_re,Complex.exp_im,hL,Real.sin_zero,Real.cos_zero,mul_zero,mul_one]
    exact ⟨trivial,Real.exp_pos _⟩
  · simp only [Complex.exp_re,Complex.exp_im,hL,Real.sin_two_pi,Real.cos_two_pi,mul_zero,mul_one]
    exact ⟨trivial,Real.exp_pos _⟩

/-- A continuous logarithm of a function avoiding the positive real axis
cannot leave the argument interval `(0,2π)`. -/
theorem continuous_log_im_mem_Ioo {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {L : A → ℂ} (hL : Continuous L)
    (hoff : ∀ a, ¬((Complex.exp (L a)).im=0 ∧ 0<(Complex.exp (L a)).re))
    (a₀ : A) (h₀ : (L a₀).im ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ∀ a, (L a).im ∈ Ioo (0:ℝ) (2*Real.pi) := by
  have hc : Continuous (fun a => (L a).im) := Complex.continuous_im.comp hL
  intro a
  constructor
  · by_contra h
    obtain ⟨b,hb⟩ := intermediate_value_univ a a₀ hc
      (show (0:ℝ)∈Icc (L a).im (L a₀).im from ⟨le_of_not_gt h,h₀.1.le⟩)
    exact hoff b (exp_positive_of_im_eq_endpoint (Or.inl hb))
  · by_contra h
    obtain ⟨b,hb⟩ := intermediate_value_univ a₀ a hc
      (show 2*Real.pi∈Icc (L a₀).im (L a).im from ⟨h₀.2.le,le_of_not_gt h⟩)
    exact hoff b (exp_positive_of_im_eq_endpoint (Or.inr hb))

/-- The logarithmic arguments of actual regular root branches preserve
their normalization on a connected real parameter domain. -/
theorem real_root_log_im_mem_Ioo {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {n : ℕ} (hn : 0<n) {p : A → ℝ} {f L : A → ℂ}
    (hp : Continuous p) (hregular : ∀ a, IsRegularRootParameter n (p a:ℂ))
    (hf : Continuous f) (hL : Continuous L)
    (hfr : ∀ a, (H n (p a:ℂ)).IsRoot (f a)) (hexp : ∀ a, Complex.exp (L a)=f a)
    (a₀ : A) (hoff : ¬((f a₀).im=0 ∧ 0<(f a₀).re))
    (h₀ : (L a₀).im ∈ Ioo (0:ℝ) (2*Real.pi)) :
    ∀ a, (L a).im ∈ Ioo (0:ℝ) (2*Real.pi) := by
  apply continuous_log_im_mem_Ioo hL _ a₀ h₀
  intro a
  rw [hexp a]
  exact continuous_real_parameter_root_branch_not_positive hn hp hregular hf hfr a₀ hoff a

/-- Distinct Laguerre roots outside the positive real axis cannot have
logarithms with the same imaginary part. -/
theorem root_logs_im_ne {n : ℕ} (hn : 2≤n) {s : ℝ} {L M : ℂ}
    (hL : (H n (s:ℂ)).IsRoot (Complex.exp L))
    (hM : (H n (s:ℂ)).IsRoot (Complex.exp M))
    (hoff : ¬((Complex.exp L).im=0 ∧ 0<(Complex.exp L).re))
    (hne : Complex.exp L≠Complex.exp M) : L.im≠M.im := by
  intro him
  have hdir : (Complex.exp L).im≠0 ∨ (Complex.exp L).re<0 := by
    by_cases hi : (Complex.exp L).im≠0
    · exact Or.inl hi
    · have hi0 := not_ne_iff.mp hi
      have hle : (Complex.exp L).re ≤ 0 := le_of_not_gt (fun h => hoff ⟨hi0,h⟩)
      have hr0 : (Complex.exp L).re≠0 := by
        intro hr
        exact Complex.exp_ne_zero L (Complex.ext hr hi0)
      exact Or.inr (lt_of_le_of_ne hle hr0)
  let r : ℝ := Real.exp (M.re-L.re)
  have hr : 0<r := Real.exp_pos _
  have hfactor : Complex.exp M=Complex.exp L*(r:ℂ) := by
    have he : M=L+((M.re-L.re:ℝ):ℂ) := Complex.ext (by simp) (by simpa using him.symm)
    rw [he,Complex.exp_add,←Complex.ofReal_exp]
  have heq : (1:ℝ)=r := roots_on_off_positive_ray_unique n hn s hdir
    (by norm_num) hr (by simpa using hL) (by simpa only [←hfactor] using hM)
  apply hne
  rw [hfactor,←heq]
  simp

/-- Distinct actual root branches do not exchange their logarithmic
argument order along a connected regular real parameter domain. -/
theorem real_root_log_im_order {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {n : ℕ} (hn : 2≤n) {p : A → ℝ} {f g L M : A → ℂ}
    (hp : Continuous p) (hregular : ∀ a, IsRegularRootParameter n (p a:ℂ))
    (hf : Continuous f) (hg : Continuous g) (hL : Continuous L) (hM : Continuous M)
    (hfr : ∀ a, (H n (p a:ℂ)).IsRoot (f a))
    (hgr : ∀ a, (H n (p a:ℂ)).IsRoot (g a))
    (hexpL : ∀ a, Complex.exp (L a)=f a) (hexpM : ∀ a, Complex.exp (M a)=g a)
    (a₀ : A) (hoff : ¬((f a₀).im=0 ∧ 0<(f a₀).re))
    (hne : f a₀≠g a₀) (horder : (L a₀).im<(M a₀).im) :
    ∀ a, (L a).im<(M a).im := by
  have hn0 : 0<n := by omega
  have hneq (a : A) : f a≠g a := by
    intro he
    exact hne (congr_fun (continuous_root_branch_unique hn0
      (Complex.continuous_ofReal.comp hp) hregular hf hg hfr hgr a he) a₀)
  have hnoeq (a : A) : (L a).im≠(M a).im := by
    apply root_logs_im_ne hn
    · rw [hexpL a]; exact hfr a
    · rw [hexpM a]; exact hgr a
    · rw [hexpL a]
      exact continuous_real_parameter_root_branch_not_positive hn0 hp hregular hf hfr a₀ hoff a
    · rw [hexpL a,hexpM a]; exact hneq a
  have hc : Continuous (fun a => (M a).im-(L a).im) :=
    (Complex.continuous_im.comp hM).sub (Complex.continuous_im.comp hL)
  intro a
  by_contra h
  obtain ⟨b,hb⟩ := intermediate_value_univ a a₀ hc
    (show (0:ℝ)∈Icc ((M a).im-(L a).im) ((M a₀).im-(L a₀).im) from
      ⟨sub_nonpos.mpr (le_of_not_gt h),(sub_pos.mpr horder).le⟩)
  exact hnoeq b (sub_eq_zero.mp hb).symm

end Laguerre
