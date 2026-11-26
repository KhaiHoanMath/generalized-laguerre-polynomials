import Laguerre.RootRepGlobal
import Laguerre.NegativeFibers

/-!
# Real continuation and preservation of root signs

Uniqueness of lifts through the actual Laguerre root covering holds over
any connected parameter space. For a real parameter family, conjugation
therefore fixes a branch which is real at one point. Since regular roots
never vanish, the intermediate value theorem preserves its sign.
-/

namespace Laguerre

open Polynomial Set Complex

/-- Continuous root branches which agree at one point agree on every
connected source of regular parameters. -/
theorem continuous_root_branch_unique {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {n : ℕ} (hn : 0 < n) {p f g : A → ℂ}
    (hp : Continuous p) (hregular : ∀ a, IsRegularRootParameter n (p a))
    (hf : Continuous f) (hg : Continuous g)
    (hfr : ∀ a, (H n (p a)).IsRoot (f a))
    (hgr : ∀ a, (H n (p a)).IsRoot (g a))
    (a₀ : A) (h₀ : f a₀ = g a₀) : f = g := by
  let E := (rootValueMap n) ⁻¹' regularZeroValues n
  let F : A → E := fun a => ⟨(p a, f a), (hfr a).eq_zero, hregular a⟩
  let G : A → E := fun a => ⟨(p a, g a), (hgr a).eq_zero, hregular a⟩
  have hF : Continuous F := (hp.prodMk hf).subtype_mk _
  have hG : Continuous G := (hp.prodMk hg).subtype_mk _
  have he : (regularZeroValues n).restrictPreimage (rootValueMap n) ∘ F =
      (regularZeroValues n).restrictPreimage (rootValueMap n) ∘ G := by
    funext a
    apply Subtype.ext
    exact Prod.ext rfl ((hfr a).eq_zero.trans (hgr a).eq_zero.symm)
  have hbase : F a₀ = G a₀ := Subtype.ext (Prod.ext rfl h₀)
  have heq := (isCoveringMapOn_rootValueMap hn).isCoveringMap_restrictPreimage.eq_of_comp_eq
    hF hG he a₀ hbase
  funext a
  exact congrArg (fun q : E => q.val.2) (congr_fun heq a)

/-- Conjugation preserves the roots when the parameter is real. -/
theorem conjugate_root_of_real_parameter {n : ℕ} {s : ℝ} {z : ℂ}
    (hz : (H n (s : ℂ)).IsRoot z) :
    (H n (s : ℂ)).IsRoot (starRingEnd ℂ z) := by
  simpa only [map_H, Complex.conj_ofReal] using hz.map (f := starRingEnd ℂ)

/-- A continuous root over connected real regular parameters remains
real if it is real at one base point. -/
theorem continuous_real_parameter_root_branch_real {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {n : ℕ} (hn : 0 < n) {p : A → ℝ} {f : A → ℂ}
    (hp : Continuous p) (hregular : ∀ a, IsRegularRootParameter n (p a : ℂ))
    (hf : Continuous f) (hfr : ∀ a, (H n (p a : ℂ)).IsRoot (f a))
    (a₀ : A) (h₀ : (f a₀).im = 0) : ∀ a, (f a).im = 0 := by
  have he : (fun a => starRingEnd ℂ (f a)) = f :=
    continuous_root_branch_unique hn (Complex.continuous_ofReal.comp hp) hregular
      (Complex.continuous_conj.comp hf) hf
      (fun a => conjugate_root_of_real_parameter (hfr a)) hfr a₀
      (Complex.conj_eq_iff_im.mpr h₀)
  intro a
  exact Complex.conj_eq_iff_im.mp (congr_fun he a)

/-- A positive real root branch stays positive over a connected family
of regular real parameters. -/
theorem continuous_real_parameter_root_branch_positive {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {n : ℕ} (hn : 0 < n) {p : A → ℝ} {f : A → ℂ}
    (hp : Continuous p) (hregular : ∀ a, IsRegularRootParameter n (p a : ℂ))
    (hf : Continuous f) (hfr : ∀ a, (H n (p a : ℂ)).IsRoot (f a))
    (a₀ : A) (h₀ : (f a₀).im = 0) (hpos : 0 < (f a₀).re) :
    ∀ a, (f a).im = 0 ∧ 0 < (f a).re := by
  have hreal := continuous_real_parameter_root_branch_real hn hp hregular hf hfr a₀ h₀
  intro a
  refine ⟨hreal a, ?_⟩
  by_contra h
  have hle : (f a).re ≤ 0 := le_of_not_gt h
  obtain ⟨b, hb⟩ := intermediate_value_univ a a₀ (Complex.continuous_re.comp hf)
    (show (0 : ℝ) ∈ Icc (f a).re (f a₀).re from ⟨hle, hpos.le⟩)
  have hz : f b = 0 := Complex.ext hb (hreal b)
  exact root_ne_zero_of_regular_parameter (hregular b) (hfr b) hz

/-- A negative real root branch stays negative over a connected family
of regular real parameters. -/
theorem continuous_real_parameter_root_branch_negative {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {n : ℕ} (hn : 0 < n) {p : A → ℝ} {f : A → ℂ}
    (hp : Continuous p) (hregular : ∀ a, IsRegularRootParameter n (p a : ℂ))
    (hf : Continuous f) (hfr : ∀ a, (H n (p a : ℂ)).IsRoot (f a))
    (a₀ : A) (h₀ : (f a₀).im = 0) (hneg : (f a₀).re < 0) :
    ∀ a, (f a).im = 0 ∧ (f a).re < 0 := by
  have hreal := continuous_real_parameter_root_branch_real hn hp hregular hf hfr a₀ h₀
  intro a
  refine ⟨hreal a, ?_⟩
  by_contra h
  have hle : 0 ≤ (f a).re := le_of_not_gt h
  obtain ⟨b, hb⟩ := intermediate_value_univ a₀ a (Complex.continuous_re.comp hf)
    (show (0 : ℝ) ∈ Icc (f a₀).re (f a).re from ⟨hneg.le, hle⟩)
  have hz : f b = 0 := Complex.ext hb (hreal b)
  exact root_ne_zero_of_regular_parameter (hregular b) (hfr b) hz

/-- Realness propagation on any connected set of regular real parameters,
including open, closed, half-open and unbounded intervals. -/
theorem continuousOn_real_root_branch_real {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} (hI : IsPreconnected I)
    (hregular : ∀ s ∈ I, IsRegularRootParameter n (s : ℂ))
    {f : ℝ → ℂ} (hf : ContinuousOn f I)
    (hfr : ∀ s ∈ I, (H n (s : ℂ)).IsRoot (f s))
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (h₀ : (f s₀).im = 0) :
    ∀ s ∈ I, (f s).im = 0 := by
  let := Subtype.preconnectedSpace hI
  have h := continuous_real_parameter_root_branch_real (A := I) hn
    continuous_subtype_val (fun s => hregular s.val s.property)
    (continuousOn_iff_continuous_domRestrict.mp hf)
    (fun s => hfr s.val s.property) ⟨s₀,hs₀⟩ h₀
  exact fun s hs => h ⟨s,hs⟩

/-- Positivity propagation on any connected set of regular real parameters. -/
theorem continuousOn_real_root_branch_positive {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} (hI : IsPreconnected I)
    (hregular : ∀ s ∈ I, IsRegularRootParameter n (s : ℂ))
    {f : ℝ → ℂ} (hf : ContinuousOn f I)
    (hfr : ∀ s ∈ I, (H n (s : ℂ)).IsRoot (f s))
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (h₀ : (f s₀).im = 0) (hpos : 0 < (f s₀).re) :
    ∀ s ∈ I, (f s).im = 0 ∧ 0 < (f s).re := by
  let := Subtype.preconnectedSpace hI
  have h := continuous_real_parameter_root_branch_positive (A := I) hn
    continuous_subtype_val (fun s => hregular s.val s.property)
    (continuousOn_iff_continuous_domRestrict.mp hf)
    (fun s => hfr s.val s.property) ⟨s₀,hs₀⟩ h₀ hpos
  exact fun s hs => h ⟨s,hs⟩

/-- Negativity propagation on any connected set of regular real parameters. -/
theorem continuousOn_real_root_branch_negative {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} (hI : IsPreconnected I)
    (hregular : ∀ s ∈ I, IsRegularRootParameter n (s : ℂ))
    {f : ℝ → ℂ} (hf : ContinuousOn f I)
    (hfr : ∀ s ∈ I, (H n (s : ℂ)).IsRoot (f s))
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (h₀ : (f s₀).im = 0) (hneg : (f s₀).re < 0) :
    ∀ s ∈ I, (f s).im = 0 ∧ (f s).re < 0 := by
  let := Subtype.preconnectedSpace hI
  have h := continuous_real_parameter_root_branch_negative (A := I) hn
    continuous_subtype_val (fun s => hregular s.val s.property)
    (continuousOn_iff_continuous_domRestrict.mp hf)
    (fun s => hfr s.val s.property) ⟨s₀,hs₀⟩ h₀ hneg
  exact fun s hs => h ⟨s,hs⟩

/-- Starting to the left of minus the degree fixes the positive sign of
every continuous root branch on its connected regular real domain. -/
theorem continuousOn_real_root_branch_positive_of_left_base {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} (hI : IsPreconnected I)
    (hregular : ∀ s ∈ I, IsRegularRootParameter n (s : ℂ))
    {f : ℝ → ℂ} (hf : ContinuousOn f I)
    (hfr : ∀ s ∈ I, (H n (s : ℂ)).IsRoot (f s))
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hleft : s₀ ≤ -(n : ℝ)) :
    ∀ s ∈ I, (f s).im = 0 ∧ 0 < (f s).re := by
  obtain ⟨hreal,hpos⟩ := root_positive_of_parameter_le_neg_degree hleft (hfr s₀ hs₀)
  exact continuousOn_real_root_branch_positive hn hI hregular hf hfr hs₀ hreal hpos

end Laguerre
