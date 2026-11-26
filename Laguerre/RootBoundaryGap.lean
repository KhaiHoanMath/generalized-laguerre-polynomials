import Laguerre.RootGapBoundary
import Laguerre.RootBoundaryLimits
import Laguerre.HermiteGlobalCoverage
import Laguerre.NegativeIntervals

/-!
# Root gaps from the actual modulus boundary sign

Hermite coverage supplies the analytic continuation and its asymptotic
constant for every actual root. Properness supplies the continuous upper
boundary extension. Thus only its imaginary-part sign is an input to this implication.
The sign is automatic on the positive axis, on the extreme negative
half-line, and at every nonpositive integral crossing.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter Set Asymptotics
open scoped Topology

/-- The boundary-sign condition, quantified over actual normalized
holomorphic root moduli. Existence, continuation, and infinity asymptotics
are supplied by the proved constructions and are not fields of this input. -/
def NonnegativeRootModulusBoundary (n : ℕ) : Prop :=
  ∀ F G Q : ℂ → ℂ,
    AnalyticOnNhd ℂ F Complex.slitPlane →
    AnalyticOnNhd ℂ G Complex.slitPlane →
    AnalyticOnNhd ℂ Q Complex.slitPlane →
    (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
      (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s) →
    (∀ x : ℝ, 0 < x → Q x=(‖F x‖:ℂ)) →
    ∀ x : ℝ, 0 ≤ (upperBoundaryExtension Q x).im

/-- The already constructed boundary extension turns the remaining sign
condition into the hypothesis of the half-plane maximum principle. -/
theorem hasNonnegativeUpperBoundary_of_actual_sign {n : ℕ} (hn : 0 < n)
    {F G Q : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (hQ : AnalyticOnNhd ℂ Q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
      (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s)
    (hsgn : ∀ x : ℝ, 0 ≤ (upperBoundaryExtension Q x).im) :
    HasNonnegativeUpperBoundary Q := by
  have hsub : upperParameterPlane ⊆ Complex.slitPlane :=
    fun _ hs => Complex.mem_slitPlane_iff.mpr (Or.inr hs.ne')
  have hFc := hF.continuousOn.mono hsub
  have hGc := hG.continuousOn.mono hsub
  have hQc := hQ.continuousOn.mono hsub
  exact ⟨upperBoundaryExtension Q,
    continuousOn_upperBoundaryExtension_modulus hn hFc hGc hQc
      (fun s hs => ⟨(hr s (hsub hs)).1,(hr s (hsub hs)).2.1⟩)
      (fun s hs => (hr s (hsub hs)).2.2.2),
    upperBoundaryExtension_eq_on hQc,hsgn⟩

/-- Every actual root at every real parameter at least one satisfies the
Schur gap if the actual moduli have nonnegative upper boundary values. -/
theorem root_gap_of_nonnegative_root_modulus_boundary {n : ℕ}
    (hboundary : NonnegativeRootModulusBoundary n) {s : ℝ} (hs : 1 ≤ s)
    {z : ℂ} (hz : (H n (s:ℂ)).IsRoot z) :
    schurConstant*((n:ℝ)+1) < ‖z‖-s+1 := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n=0 := by omega
    simp [hn0,Polynomial.IsRoot.def] at hz
  obtain ⟨ζ,F,G,Q,_,hFbase,hF,hG,hQ,hr,hm,hrem⟩ :=
    exists_global_hermite_modulus_for_positive_root hs0 hz
  have hb := hasNonnegativeUpperBoundary_of_actual_sign hn hF hG hQ hr
    (hboundary F G Q hF hG hQ hr hm)
  have hgap := root_gap_of_holomorphic_modulus_upper_boundary hQ hb
    (fun x hx => (hr x (Complex.ofReal_mem_slitPlane.mpr hx)).1) hm
    (tendsto_modulus_excess_of_remainder hrem) hs
  simpa only [hFbase] using hgap

/-- The numerical bound required by `Main`, for every real parameter at
least one. It has no small-parameter restriction or degree threshold. -/
theorem quarter_root_gap_of_nonnegative_root_modulus_boundary {n : ℕ}
    (hboundary : NonnegativeRootModulusBoundary n) {s : ℝ} (hs : 1 ≤ s)
    {z : ℂ} (hz : (H n (s:ℂ)).IsRoot z) : (n:ℝ)/4 < ‖z‖-s+1 := by
  have hgap := root_gap_of_nonnegative_root_modulus_boundary hboundary hs hz
  have hquarter := quarter_lt_schurConstant
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

/-- The precise natural-parameter input consumed by the uniform
irreducibility assembly follows from the corresponding boundary signs. -/
theorem uniform_quarter_root_gap_of_boundary (N : ℕ)
    (hboundary : ∀ n : ℕ, N ≤ n → NonnegativeRootModulusBoundary n) :
    ∀ n s : ℕ, N ≤ n → 0 < s → (s:ℝ) < (n:ℝ)^(5/2:ℝ) →
      ∀ z : ℂ, (H n (s:ℂ)).IsRoot z → (n:ℝ)/4 < ‖z‖-(s:ℝ)+1 := by
  intro n s hn hs _ z hz
  exact quarter_root_gap_of_nonnegative_root_modulus_boundary (hboundary n hn)
    (by exact_mod_cast hs) hz

/-- A square root of a product of nonnegative real complex numbers is real. -/
theorem im_eq_zero_of_sq_eq_nonnegative_product {q f g : ℂ}
    (hsq : q^2=f*g) (hfi : f.im=0) (hgi : g.im=0)
    (hfr : 0 ≤ f.re) (hgr : 0 ≤ g.re) : q.im=0 := by
  have hi : 2*q.re*q.im=0 := by
    have h := congrArg Complex.im hsq
    simp only [pow_two,mul_im,hfi,hgi,mul_zero,zero_mul,add_zero] at h
    nlinarith
  have hr : q.re^2-q.im^2=f.re*g.re := by
    simpa only [pow_two,mul_re,hfi,hgi,mul_zero,sub_zero] using congrArg Complex.re hsq
  by_contra hq
  have hprod : q.re*q.im=0 := by nlinarith
  have hzero : q.re=0 := (mul_eq_zero.mp hprod).resolve_right hq
  have hpos := mul_nonneg hfr hgr
  have him := sq_pos_of_ne_zero hq
  rw [hzero] at hr
  nlinarith

/-- Every root in a nonpositive integral crossing fiber is nonnegative
real, including the roots belonging to the zero cluster. -/
theorem root_nonnegative_of_negative_integer {n m : ℕ} (hm : m ≤ n)
    {z : ℂ} (hz : (H n (-(m:ℂ))).IsRoot z) : z.im=0 ∧ 0 ≤ z.re := by
  rw [Polynomial.IsRoot.def,H_negative_fiber n m hm,eval_mul,eval_pow,eval_X] at hz
  rcases mul_eq_zero.mp hz with hz | hz
  · have hz0 : z=0 := eq_zero_of_pow_eq_zero hz
    simp [hz0]
  · have hpos := negative_fiber_residual_root_positive hm hz
    exact ⟨hpos.1,hpos.2.le⟩

/-- Positive-real normalization fixes zero imaginary part on the positive
boundary of the upper half-plane. -/
theorem upperBoundaryExtension_modulus_im_eq_zero_positive {F Q : ℂ → ℂ}
    (hQ : AnalyticOnNhd ℂ Q Complex.slitPlane)
    (hm : ∀ x : ℝ, 0 < x → Q x=(‖F x‖:ℂ)) {x : ℝ} (hx : 0 < x) :
    (upperBoundaryExtension Q x).im=0 := by
  rw [upperBoundaryExtension_eq_of_continuousAt
    (by simp [closedUpperParameterPlane] : (x:ℂ) ∈ closedUpperParameterPlane)
    (hQ (x:ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)).continuousAt,hm x hx]
  simp

/-- The boundary imaginary part vanishes to the left of all crossing
parameters, since every limiting root there is positive real. -/
theorem upperBoundaryExtension_modulus_im_eq_zero_left {n : ℕ} (hn : 0 < n)
    {F G Q : ℂ → ℂ}
    (hF : ContinuousOn F upperParameterPlane)
    (hG : ContinuousOn G upperParameterPlane)
    (hQ : ContinuousOn Q upperParameterPlane)
    (hr : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s) ∧ (H n s).IsRoot (G s))
    (hsq : ∀ s ∈ upperParameterPlane, (Q s)^2=F s*G s)
    {x : ℝ} (hx : x < 1-(n:ℝ)) : (upperBoundaryExtension Q x).im=0 := by
  have hxc : (x:ℂ) ∈ closedUpperParameterPlane := by simp [closedUpperParameterPlane]
  have hfr := (continuousOn_upperBoundaryExtension_root hn hF
    (fun s hs => (hr s hs).1)).2 x hxc
  have hgr := (continuousOn_upperBoundaryExtension_root hn hG
    (fun s hs => (hr s hs).2)).2 x hxc
  have hfpos := root_positive_of_parameter_lt_one_sub_degree hx hfr
  have hgpos := root_positive_of_parameter_lt_one_sub_degree hx hgr
  exact im_eq_zero_of_sq_eq_nonnegative_product
    (upperBoundaryExtension_modulus_sq hn hF hG hQ hr hsq x hxc)
    hfpos.1 hgpos.1 hfpos.2.le hgpos.2.le

/-- At every nonpositive integral crossing the boundary imaginary part
vanishes. The limiting roots may be zero; no simplicity is required. -/
theorem upperBoundaryExtension_modulus_im_eq_zero_crossing {n m : ℕ}
    (hn : 0 < n) (hm : m ≤ n) {F G Q : ℂ → ℂ}
    (hF : ContinuousOn F upperParameterPlane)
    (hG : ContinuousOn G upperParameterPlane)
    (hQ : ContinuousOn Q upperParameterPlane)
    (hr : ∀ s ∈ upperParameterPlane, (H n s).IsRoot (F s) ∧ (H n s).IsRoot (G s))
    (hsq : ∀ s ∈ upperParameterPlane, (Q s)^2=F s*G s) :
    (upperBoundaryExtension Q (-(m:ℂ))).im=0 := by
  have hxc : -(m:ℂ) ∈ closedUpperParameterPlane := by simp [closedUpperParameterPlane]
  have hfr := (continuousOn_upperBoundaryExtension_root hn hF
    (fun s hs => (hr s hs).1)).2 _ hxc
  have hgr := (continuousOn_upperBoundaryExtension_root hn hG
    (fun s hs => (hr s hs).2)).2 _ hxc
  have hfpos := root_nonnegative_of_negative_integer hm hfr
  have hgpos := root_nonnegative_of_negative_integer hm hgr
  exact im_eq_zero_of_sq_eq_nonnegative_product
    (upperBoundaryExtension_modulus_sq hn hF hG hQ hr hsq _ hxc)
    hfpos.1 hgpos.1 hfpos.2 hgpos.2

/-- For an actual normalized modulus, only the open intervals between
successive negative crossing parameters require a sign argument. Every
other boundary point is handled by the proved root geometry. -/
theorem upperBoundaryExtension_im_nonneg_of_interval_signs {n : ℕ} (hn : 0 < n)
    {F G Q : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F Complex.slitPlane)
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (hQ : AnalyticOnNhd ℂ Q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
      (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s)
    (hm : ∀ x : ℝ, 0 < x → Q x=(‖F x‖:ℂ))
    (hsign : ∀ m : ℕ, 0 < m → m < n → ∀ x : ℝ,
      -(m:ℝ) < x → x < 1-(m:ℝ) → 0 ≤ (upperBoundaryExtension Q x).im) :
    ∀ x : ℝ, 0 ≤ (upperBoundaryExtension Q x).im := by
  have hsub : upperParameterPlane ⊆ Complex.slitPlane :=
    fun _ hs => Complex.mem_slitPlane_iff.mpr (Or.inr hs.ne')
  have hFc := hF.continuousOn.mono hsub
  have hGc := hG.continuousOn.mono hsub
  have hQc := hQ.continuousOn.mono hsub
  have hroot (s : ℂ) (hs : s ∈ upperParameterPlane) :=
    And.intro (hr s (hsub hs)).1 (hr s (hsub hs)).2.1
  have hsq (s : ℂ) (hs : s ∈ upperParameterPlane) := (hr s (hsub hs)).2.2.2
  intro x
  by_cases hxpos : 0 < x
  · exact (upperBoundaryExtension_modulus_im_eq_zero_positive hQ hm hxpos).ge
  have hx0 : x ≤ 0 := le_of_not_gt hxpos
  by_cases hxleft : x < 1-(n:ℝ)
  · exact (upperBoundaryExtension_modulus_im_eq_zero_left hn hFc hGc hQc hroot hsq hxleft).ge
  have hxlower : 1-(n:ℝ) ≤ x := le_of_not_gt hxleft
  let k : ℕ := ⌊-x⌋₊
  have hk : (k:ℝ) ≤ -x := Nat.floor_le (neg_nonneg.mpr hx0)
  have hkn : k ≤ n := by exact_mod_cast (show (k:ℝ) ≤ n by linarith)
  by_cases heq : x=-(k:ℝ)
  · have he := upperBoundaryExtension_modulus_im_eq_zero_crossing hn hkn
      hFc hGc hQc hroot hsq
    simpa [heq] using he.ge
  have hklt : (k:ℝ) < -x := lt_of_le_of_ne hk (by intro he; apply heq; linarith)
  have hmn : k+1 < n := by exact_mod_cast (show (k:ℝ)+1 < n by linarith)
  apply hsign (k+1) (Nat.succ_pos k) hmn x
  · have hsmall : -x < (k:ℝ)+1 := Nat.lt_floor_add_one (-x)
    push_cast
    linarith
  · push_cast
    linarith

end Laguerre
