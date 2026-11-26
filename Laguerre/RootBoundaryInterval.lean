import Laguerre.RootBoundaryGap
import Laguerre.RootRaySeparation

/-!
# Constancy of the modulus boundary sign on regular intervals

Ray separation implies that a positive real product of two nonreal roots
comes from a conjugate pair. Uniqueness of root continuation then shows
that a continuous root modulus which is real once remains real throughout
a connected family of regular real parameters. Its imaginary part therefore
is either identically zero or never zero, and one boundary sign sample
suffices for an entire interval.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology ComplexConjugate

/-- A continuous nonvanishing complex function with real square stays real
on a connected domain if it is real at one point. -/
theorem continuous_real_of_sq_real {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {q : A → ℂ} (hq : Continuous q)
    (hne : ∀ a, q a ≠ 0) (hsq : ∀ a, ((q a)^2).im=0)
    (a₀ : A) (hbase : (q a₀).im=0) : ∀ a, (q a).im=0 := by
  have he : EqOn q (fun a => conj (q a)) univ := by
    apply isPreconnected_univ.eq_of_sq_eq hq.continuousOn
      (Complex.continuous_conj.comp hq).continuousOn
      (fun a _ => ?_) (fun {a} _ => ?_) (mem_univ a₀)
      (Complex.conj_eq_iff_im.mpr hbase).symm
    · change (q a)^2=(conj (q a))^2
      rw [←map_pow]
      exact (Complex.conj_eq_iff_im.mpr (hsq a)).symm
    · exact (_root_.map_ne_zero (starRingEnd ℂ)).mpr (hne a)
  intro a
  exact Complex.conj_eq_iff_im.mp (he (mem_univ a)).symm

/-- A positive real product of nonreal Laguerre roots must pair conjugates.
The radial uniqueness theorem supplies the algebraic identification. -/
theorem roots_conjugate_of_positive_product {n : ℕ} (hn : 2 ≤ n) {s a : ℝ}
    {f g : ℂ} (hf : (H n (s:ℂ)).IsRoot f) (hg : (H n (s:ℂ)).IsRoot g)
    (hfi : f.im ≠ 0) (ha : 0 < a) (hprod : f*g=(a:ℂ)) : g=conj f := by
  have hf0 : f ≠ 0 := by intro he; simp [he] at hfi
  have hnorm : 0 < normSq f := Complex.normSq_pos.mpr hf0
  let r : ℝ := a/normSq f
  have hr : 0 < r := div_pos ha hnorm
  have hgr : g=conj f*(r:ℂ) := by
    apply (mul_left_cancel₀ hf0)
    rw [←mul_assoc,Complex.mul_conj]
    change f*g=(normSq f:ℂ)*(a/normSq f:ℝ)
    rw [←Complex.ofReal_mul,mul_div_cancel₀ _ hnorm.ne']
    exact hprod
  have hconj : (conj f).im ≠ 0 := by simpa using neg_ne_zero.mpr hfi
  have hrad : (1:ℝ)=r := roots_on_nonreal_ray_unique n hn s hconj zero_lt_one hr
    (by simpa using conjugate_root_of_real_parameter hf)
    (by rw [←hgr]; exact hg)
  simpa only [←hrad,Complex.ofReal_one,mul_one] using hgr

/-- Realness of a continuous root modulus propagates along every connected
family of regular real parameters. -/
theorem continuous_root_modulus_real_of_real_at_base {A : Type*}
    [TopologicalSpace A] [PreconnectedSpace A] {n : ℕ} (hn : 2 ≤ n)
    {p : A → ℝ} {f g q : A → ℂ}
    (hp : Continuous p) (hreg : ∀ a, IsRegularRootParameter n (p a : ℂ))
    (hf : Continuous f) (hg : Continuous g) (hq : Continuous q)
    (hfr : ∀ a, (H n (p a : ℂ)).IsRoot (f a))
    (hgr : ∀ a, (H n (p a : ℂ)).IsRoot (g a))
    (hsq : ∀ a, (q a)^2=f a*g a) (a₀ : A) (hbase : (q a₀).im=0) :
    ∀ a, (q a).im=0 := by
  have hn0 : 0 < n := by omega
  have hfn (a : A) : f a ≠ 0 := root_ne_zero_of_regular_parameter (hreg a) (hfr a)
  have hgn (a : A) : g a ≠ 0 := root_ne_zero_of_regular_parameter (hreg a) (hgr a)
  have hqn (a : A) : q a ≠ 0 := by
    intro he
    have hz := hsq a
    rw [he,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hz
    exact mul_ne_zero (hfn a) (hgn a) hz.symm
  apply continuous_real_of_sq_real hq hqn ?_ a₀ hbase
  by_cases hfi : (f a₀).im=0
  · have hfre : (f a₀).re ≠ 0 := by
      intro hre
      exact hfn a₀ (Complex.ext hre hfi)
    have hgi : (g a₀).im=0 := by
      have he := congrArg Complex.im (hsq a₀)
      simp only [pow_two,mul_im,hbase,hfi,mul_zero,zero_mul,add_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hfre
    have hfreal := continuous_real_parameter_root_branch_real hn0 hp hreg hf hfr a₀ hfi
    have hgreal := continuous_real_parameter_root_branch_real hn0 hp hreg hg hgr a₀ hgi
    intro a
    rw [hsq a]
    simp [mul_im,hfreal a,hgreal a]
  · have hqre : (q a₀).re ≠ 0 := by
      intro hre
      exact hqn a₀ (Complex.ext hre hbase)
    have hpval : f a₀*g a₀=(((q a₀).re)^2:ℝ) := by
      rw [←hsq a₀]
      have he : q a₀=((q a₀).re:ℂ) := Complex.ext rfl (by simpa using hbase)
      rw [he]
      simp
    have hbaseconj := roots_conjugate_of_positive_product hn (hfr a₀) (hgr a₀) hfi
      (sq_pos_of_ne_zero hqre) hpval
    have hpair : g=(fun a => conj (f a)) :=
      continuous_root_branch_unique hn0 (Complex.continuous_ofReal.comp hp) hreg
        hg (Complex.continuous_conj.comp hf) hgr
        (fun a => conjugate_root_of_real_parameter (hfr a)) a₀ hbaseconj
    intro a
    rw [hsq a,congr_fun hpair a,Complex.mul_conj]
    simp

/-- A nonnegative imaginary part at one point is nonnegative throughout
a connected regular family of actual root moduli. This implication uses
ray separation and is special to the Laguerre root family. -/
theorem continuous_root_modulus_im_nonneg_of_base {A : Type*}
    [TopologicalSpace A] [PreconnectedSpace A] {n : ℕ} (hn : 2 ≤ n)
    {p : A → ℝ} {f g q : A → ℂ}
    (hp : Continuous p) (hreg : ∀ a, IsRegularRootParameter n (p a : ℂ))
    (hf : Continuous f) (hg : Continuous g) (hq : Continuous q)
    (hfr : ∀ a, (H n (p a : ℂ)).IsRoot (f a))
    (hgr : ∀ a, (H n (p a : ℂ)).IsRoot (g a))
    (hsq : ∀ a, (q a)^2=f a*g a) (a₀ : A) (hbase : 0 ≤ (q a₀).im) :
    ∀ a, 0 ≤ (q a).im := by
  intro a
  by_contra! ha
  obtain ⟨b,hb⟩ := intermediate_value_univ a a₀ (Complex.continuous_im.comp hq)
    (show (0:ℝ) ∈ Icc (q a).im (q a₀).im from ⟨ha.le,hbase⟩)
  have hreal := continuous_root_modulus_real_of_real_at_base hn hp hreg hf hg hq hfr hgr hsq b hb
  exact ha.ne (hreal a)

/-- Set-valued version of imaginary-part sign propagation. -/
theorem continuousOn_root_modulus_im_nonneg_of_base {n : ℕ} (hn : 2 ≤ n)
    {I : Set ℝ} (hI : IsPreconnected I)
    (hreg : ∀ s ∈ I, IsRegularRootParameter n (s:ℂ))
    {f g q : ℝ → ℂ}
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (hq : ContinuousOn q I)
    (hfr : ∀ s ∈ I, (H n (s:ℂ)).IsRoot (f s))
    (hgr : ∀ s ∈ I, (H n (s:ℂ)).IsRoot (g s))
    (hsq : ∀ s ∈ I, (q s)^2=f s*g s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hbase : 0 ≤ (q s₀).im) :
    ∀ s ∈ I, 0 ≤ (q s).im := by
  let := Subtype.preconnectedSpace hI
  have h := continuous_root_modulus_im_nonneg_of_base (A := I) hn
    continuous_subtype_val (fun s => hreg s.val s.property)
    (continuousOn_iff_continuous_domRestrict.mp hf)
    (continuousOn_iff_continuous_domRestrict.mp hg)
    (continuousOn_iff_continuous_domRestrict.mp hq)
    (fun s => hfr s.val s.property) (fun s => hgr s.val s.property)
    (fun s => hsq s.val s.property) ⟨s₀,hs₀⟩ hbase
  exact fun s hs => h ⟨s,hs⟩

/-- One actual boundary sign sample suffices on each open negative interval. -/
theorem upperBoundaryExtension_modulus_im_nonneg_interval {n m : ℕ}
    (hm : 0 < m) (hmn : m < n) {F G Q : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (hQ : AnalyticOnNhd ℂ Q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
      (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-(m:ℝ)) (1-(m:ℝ)))
    (hbase : 0 ≤ (upperBoundaryExtension Q s₀).im) :
    ∀ s ∈ Ioo (-(m:ℝ)) (1-(m:ℝ)), 0 ≤ (upperBoundaryExtension Q s).im := by
  have hn : 0 < n := hm.trans hmn
  have hsub : upperParameterPlane ⊆ Complex.slitPlane :=
    fun _ hs => Complex.mem_slitPlane_iff.mpr (Or.inr hs.ne')
  have hFc := hF.continuousOn.mono hsub
  have hGc := hG.continuousOn.mono hsub
  have hQc := hQ.continuousOn.mono hsub
  have hroot (s : ℂ) (hs : s ∈ upperParameterPlane) :=
    And.intro (hr s (hsub hs)).1 (hr s (hsub hs)).2.1
  have hsq (s : ℂ) (hs : s ∈ upperParameterPlane) := (hr s (hsub hs)).2.2.2
  have hbf := continuousOn_upperBoundaryExtension_root hn hFc (fun s hs => (hroot s hs).1)
  have hbg := continuousOn_upperBoundaryExtension_root hn hGc (fun s hs => (hroot s hs).2)
  have hbq := continuousOn_upperBoundaryExtension_modulus hn hFc hGc hQc hroot hsq
  have hreal (s : ℝ) : (s:ℂ) ∈ closedUpperParameterPlane := by simp [closedUpperParameterPlane]
  exact continuousOn_root_modulus_im_nonneg_of_base (by omega) (convex_Ioo _ _).isPreconnected
    (fun s hs => isRegularRootParameter_of_negative_interval n m hs.1 hs.2)
    (hbf.1.comp Complex.continuous_ofReal.continuousOn (fun s _ => hreal s))
    (hbg.1.comp Complex.continuous_ofReal.continuousOn (fun s _ => hreal s))
    (hbq.comp Complex.continuous_ofReal.continuousOn (fun s _ => hreal s))
    (fun s _ => hbf.2 s (hreal s)) (fun s _ => hbg.2 s (hreal s))
    (fun s _ => upperBoundaryExtension_modulus_sq hn hFc hGc hQc hroot hsq s (hreal s))
    hs₀ hbase

/-- The full remaining boundary condition follows from one sign sample per
open negative interval, for every actual normalized holomorphic modulus.
The existence of such nonnegative samples is the explicit missing input. -/
theorem nonnegativeRootModulusBoundary_of_interval_samples {n : ℕ}
    (hsamples : ∀ F G Q : ℂ → ℂ,
      AnalyticOnNhd ℂ F Complex.slitPlane →
      AnalyticOnNhd ℂ G Complex.slitPlane →
      AnalyticOnNhd ℂ Q Complex.slitPlane →
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
        (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s) →
      (∀ x : ℝ, 0 < x → Q x=(‖F x‖:ℂ)) →
      ∀ m : ℕ, 0 < m → m < n → ∃ x : ℝ,
        x ∈ Ioo (-(m:ℝ)) (1-(m:ℝ)) ∧ 0 ≤ (upperBoundaryExtension Q x).im) :
    NonnegativeRootModulusBoundary n := by
  intro F G Q hF hG hQ hr hm
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n=0 := by omega
    have h := (hr 1 (by simp : (1:ℂ) ∈ Complex.slitPlane)).1
    simp [hn0,Polynomial.IsRoot.def] at h
  apply upperBoundaryExtension_im_nonneg_of_interval_signs hn hF hG hQ hr hm
  intro m hm0 hmn x hxlo hxhi
  obtain ⟨s₀,hs₀,hbase⟩ := hsamples F G Q hF hG hQ hr hm m hm0 hmn
  exact upperBoundaryExtension_modulus_im_nonneg_interval hm0 hmn hF hG hQ hr hs₀ hbase
    x ⟨hxlo,hxhi⟩

end Laguerre
