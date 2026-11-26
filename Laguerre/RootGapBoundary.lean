import Laguerre.RootGap
import Laguerre.HermiteGlobalAsymptotics
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Root gaps from nonnegative upper boundary values

A maximum-modulus argument propagates a boundary imaginary-part inequality
into the upper half-plane. A vertical derivative then gives monotonicity
on the positive real axis. Applied to actual root moduli, this propagates
the proved Schur gap without constructing a representing measure.

The boundary extension and its sign are explicit hypotheses. They are not
inferred from the number of positive roots or from local crossing germs.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter Set Asymptotics
open scoped Topology

/-- A bounded-domain maximum principle, combined with a limit at infinity,
controls a holomorphic function on the entire upper half-plane. The function
`b` supplies the continuous boundary extension; its values below the real
axis are irrelevant. -/
theorem upper_halfPlane_norm_le_of_boundary_limit {f b : ℂ → ℂ} {l : ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hb : ContinuousOn b {z : ℂ | 0 ≤ z.im})
    (he : EqOn b f {z : ℂ | 0 < z.im})
    (hbound : ∀ x : ℝ, ‖b x‖ ≤ C)
    (hlim : Tendsto f (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 l))
    (hl : ‖l‖ ≤ C) {z : ℂ} (hz : 0 < z.im) : ‖f z‖ ≤ C := by
  by_contra! hbad
  let D := (C+‖f z‖)/2
  have hCD : C < D := by dsimp [D]; linarith
  have hDz : D < ‖f z‖ := by dsimp [D]; linarith
  have hevent : ∀ᶠ w in cocompact ℂ ⊓ 𝓟 {w : ℂ | 0 < w.im}, ‖f w‖ < D :=
    hlim.norm.eventually (Iio_mem_nhds (hl.trans_lt hCD))
  have hevent' : {w : ℂ | 0 < w.im → ‖f w‖ < D} ∈ cocompact ℂ :=
    eventually_inf_principal.mp hevent
  obtain ⟨K,hK,hKbound⟩ := mem_cocompact.mp hevent'
  obtain ⟨R,hR,hRbound⟩ := hK.isBounded.exists_pos_norm_le
  let r := R+‖z‖+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hRr : R < r := by dsimp [r]; linarith [norm_nonneg z]
  let U : Set ℂ := {w : ℂ | 0 < w.im} ∩ Metric.ball 0 r
  have hzU : z ∈ U := by
    refine ⟨hz,?_⟩
    simpa [Metric.mem_ball,r] using (show ‖z‖ < R+‖z‖+1 by linarith)
  have hUbounded : Bornology.IsBounded U := (Metric.isBounded_ball (x := (0:ℂ)) (r := r)).subset
    inter_subset_right
  have hcl : closure U ⊆ {w : ℂ | 0 ≤ w.im} := by
    apply closure_minimal ?_ (isClosed_le continuous_const Complex.continuous_im)
    intro w hw
    change 0 ≤ w.im
    exact (show 0 < w.im from hw.1).le
  have hbdiff : DifferentiableOn ℂ b {w : ℂ | 0 < w.im} := hf.congr he
  have hcont : DiffContOnCl ℂ b U :=
    ⟨hbdiff.mono inter_subset_left,hb.mono hcl⟩
  have hfront : ∀ w ∈ frontier U, ‖b w‖ ≤ D := by
    intro w hw
    rcases frontier_inter_subset {w : ℂ | 0 < w.im} (Metric.ball 0 r) hw with h | h
    · have him : w.im=0 :=
        (frontier_lt_subset_eq continuous_const Complex.continuous_im h.1).symm
      have hwreal : w=(w.re:ℂ) := Complex.ext rfl (by simpa using him)
      rw [hwreal]
      exact (hbound w.re).trans hCD.le
    · have him : 0 ≤ w.im := hcl (frontier_subset_closure hw)
      by_cases him0 : w.im=0
      · have hwreal : w=(w.re:ℂ) := Complex.ext rfl (by simpa using him0)
        rw [hwreal]
        exact (hbound w.re).trans hCD.le
      have himpos : 0 < w.im := lt_of_le_of_ne him (Ne.symm him0)
      have hnorm : ‖w‖=r := by
        simpa [Metric.mem_sphere] using Metric.frontier_ball_subset_sphere h.2
      have hwK : w ∈ Kᶜ := by
        intro hwK
        have hh := hRbound w hwK
        rw [hnorm] at hh
        exact hRr.not_ge hh
      rw [he himpos]
      exact (hKbound hwK himpos).le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hUbounded hcont hfront
    (subset_closure hzU)
  rw [he hz] at hmax
  exact hDz.not_ge hmax

/-- A continuous nonnegative imaginary boundary, together with a real
limit at infinity, forces the same sign throughout the upper half-plane. -/
theorem im_nonneg_of_upper_boundary {h b : ℂ → ℂ} {θ : ℝ}
    (hh : AnalyticOnNhd ℂ h {z : ℂ | 0 < z.im})
    (hb : ContinuousOn b {z : ℂ | 0 ≤ z.im})
    (he : EqOn b h {z : ℂ | 0 < z.im})
    (hboundary : ∀ x : ℝ, 0 ≤ (b x).im)
    (hlim : Tendsto h (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (θ:ℂ)))
    {z : ℂ} (hz : 0 < z.im) : 0 ≤ (h z).im := by
  have hE : AnalyticOnNhd ℂ (fun w => Complex.exp (Complex.I*h w))
      {z : ℂ | 0 < z.im} := (analyticOnNhd_const.mul hh).cexp
  have hEb : ContinuousOn (fun w => Complex.exp (Complex.I*b w)) {z : ℂ | 0 ≤ z.im} :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hb)
  have hEq : EqOn (fun w => Complex.exp (Complex.I*b w))
      (fun w => Complex.exp (Complex.I*h w)) {z : ℂ | 0 < z.im} := by
    intro w hw
    change Complex.exp (Complex.I*b w)=Complex.exp (Complex.I*h w)
    rw [he hw]
  have hB (x : ℝ) : ‖Complex.exp (Complex.I*b x)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    simp only [mul_re,I_re,I_im,zero_mul,one_mul,zero_sub]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hboundary x))
  have hL : Tendsto (fun w => Complex.exp (Complex.I*h w))
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (Complex.exp (Complex.I*(θ:ℂ)))) := by
    exact Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlim)
  have hmax := upper_halfPlane_norm_le_of_boundary_limit hE.differentiableOn hEb hEq
    hB hL (by simp [Complex.norm_exp] : ‖Complex.exp (Complex.I*(θ:ℂ))‖ ≤ 1) hz
  rw [Complex.norm_exp] at hmax
  simp only [mul_re,I_re,I_im,zero_mul,one_mul,zero_sub] at hmax
  exact neg_nonpos.mp (Real.exp_le_one_iff.mp hmax)

/-- The real derivative of a holomorphic function with nonnegative
imaginary part above the real axis is nonnegative at a real boundary value. -/
theorem re_deriv_nonneg_of_im_nonneg_upper {h : ℂ → ℂ} {d : ℂ} {x : ℝ}
    (hd : HasDerivAt h d (x:ℂ)) (hreal : (h (x:ℂ)).im=0)
    (hpos : ∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im) : 0 ≤ d.re := by
  have hpath : HasDerivAt (fun w : ℂ => (x:ℂ)+w*Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).mul_const Complex.I).const_add (x:ℂ)
  have hcomp : HasDerivAt (fun w : ℂ => h ((x:ℂ)+w*Complex.I)) (d*Complex.I) 0 := by
    have hd' : HasDerivAt h d ((x:ℂ)+(0:ℂ)*Complex.I) := by simpa using hd
    simpa using! hd'.comp (0:ℂ) hpath
  have hcompR : HasDerivAt (fun t : ℝ => h ((x:ℂ)+(t:ℂ)*Complex.I)) (d*Complex.I) 0 := by
    simpa using! hcomp.comp_ofReal (z := (0:ℝ))
  have hcompI : HasDerivAt (fun t : ℝ => (h ((x:ℂ)+(t:ℂ)*Complex.I)).im) d.re 0 := by
    simpa using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hcompR
  apply ge_of_tendsto hcompI.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  have hh := hpos ((x:ℂ)+(t:ℂ)*Complex.I) (by simpa using ht0)
  simpa [hreal,smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht0.le) hh

/-- The real part is nondecreasing on the positive axis whenever the
holomorphic function is real there and maps the upper half-plane into its
closure. -/
theorem monotoneOn_re_of_im_nonneg_upper {h : ℂ → ℂ}
    (hh : ∀ x : ℝ, 0 < x → DifferentiableAt ℂ h (x:ℂ))
    (hreal : ∀ x : ℝ, 0 < x → (h (x:ℂ)).im=0)
    (hpos : ∀ z : ℂ, 0 < z.im → 0 ≤ (h z).im) :
    MonotoneOn (fun x : ℝ => (h (x:ℂ)).re) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t : ℝ => (h (t:ℂ)).re) (deriv h (x:ℂ)).re x := by
    have hr := (hh x hx).hasDerivAt.comp_ofReal (z := x)
    simpa using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hr
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  · intro x hx
    exact (hd x (by simpa only [isOpen_Ioi.interior_eq,mem_Ioi] using hx)).hasDerivWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa only [isOpen_Ioi.interior_eq,mem_Ioi] using hx
    exact re_deriv_nonneg_of_im_nonneg_upper (hh x hx0).hasDerivAt (hreal x hx0) hpos

/-- A holomorphic slit-plane function has a continuous upper boundary
extension with nonnegative imaginary part. The extension is separate from
its arbitrary total-function values on the cut. -/
def HasNonnegativeUpperBoundary (Q : ℂ → ℂ) : Prop :=
  ∃ B : ℂ → ℂ, ContinuousOn B {z : ℂ | 0 ≤ z.im} ∧
    EqOn B Q {z : ℂ | 0 < z.im} ∧ ∀ x : ℝ, 0 ≤ (B x).im

/-- A normalized holomorphic modulus with the stated upper boundary sign
has nondecreasing excess on the positive real axis. No representing
measure is required for this implication. -/
theorem monotone_modulus_excess_of_upper_boundary {Q : ℂ → ℂ} {θ : ℝ}
    (hQ : AnalyticOnNhd ℂ Q Complex.slitPlane)
    (hboundary : HasNonnegativeUpperBoundary Q)
    (hreal : ∀ x : ℝ, 0 < x → (Q (x:ℂ)).im=0)
    (hlim : Tendsto (fun s => Q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane) (𝓝 (θ:ℂ))) :
    MonotoneOn (fun x : ℝ => (Q (x:ℂ)).re-x) (Ioi 0) := by
  obtain ⟨B,hB,hBQ,hBsign⟩ := hboundary
  have hsub : {z : ℂ | 0 < z.im} ⊆ Complex.slitPlane :=
    fun z hz => Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
  have hanalytic : AnalyticOnNhd ℂ (fun s => Q s-s) {z : ℂ | 0 < z.im} :=
    (hQ.mono hsub).sub analyticOnNhd_id
  have hlim' : Tendsto (fun s => Q s-s)
      (cocompact ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (θ:ℂ)) :=
    hlim.mono_left (inf_le_inf_left _ (principal_mono.mpr hsub))
  have hsign (z : ℂ) (hz : 0 < z.im) : 0 ≤ (Q z-z).im := by
    apply im_nonneg_of_upper_boundary hanalytic (hB.sub continuousOn_id)
      (fun w hw => by change B w-w=Q w-w; rw [hBQ hw]) (fun x => ?_) hlim' hz
    simpa only [Pi.sub_apply,id_eq,sub_im,ofReal_im,sub_zero] using hBsign x
  have hm := monotoneOn_re_of_im_nonneg_upper
    (fun x hx => (hQ (x:ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)).differentiableAt.sub
      differentiableAt_id)
    (fun x hx => by simp only [Pi.sub_apply,id_eq,sub_im,ofReal_im,hreal x hx,sub_self]) hsign
  simpa only [Pi.sub_apply,id_eq,sub_re,ofReal_re] using hm

/-- The Schur root gap propagates to every real parameter at least one
once the actual holomorphic modulus has its nonnegative upper boundary.
The boundary condition is an explicit hypothesis of this implication. -/
theorem root_gap_of_holomorphic_modulus_upper_boundary {n : ℕ}
    {F Q : ℂ → ℂ} {θ : ℝ}
    (hQ : AnalyticOnNhd ℂ Q Complex.slitPlane)
    (hboundary : HasNonnegativeUpperBoundary Q)
    (hroots : ∀ x : ℝ, 0 < x → (H n (x:ℂ)).IsRoot (F (x:ℂ)))
    (hmod : ∀ x : ℝ, 0 < x → Q (x:ℂ)=(‖F (x:ℂ)‖:ℂ))
    (hlim : Tendsto (fun s => Q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane) (𝓝 (θ:ℂ)))
    {s : ℝ} (hs : 1 ≤ s) :
    schurConstant*((n:ℝ)+1) < ‖F (s:ℂ)‖-s+1 := by
  have hmono := monotone_modulus_excess_of_upper_boundary hQ hboundary
    (fun x hx => by rw [hmod x hx]; simp) hlim
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hm := hmono (show (1:ℝ) ∈ Ioi 0 by simp) (show s ∈ Ioi 0 from hs0) hs
  change (Q ((1:ℝ):ℂ)).re-1 ≤ (Q (s:ℂ)).re-s at hm
  rw [hmod 1 zero_lt_one,hmod s hs0] at hm
  simp only [ofReal_re] at hm
  have hgap := schur_root_gap n (hroots 1 zero_lt_one)
  linarith

/-- The weaker numerical gap used by the uniform irreducibility proof. -/
theorem quarter_root_gap_of_holomorphic_modulus_upper_boundary {n : ℕ}
    {F Q : ℂ → ℂ} {θ : ℝ}
    (hQ : AnalyticOnNhd ℂ Q Complex.slitPlane)
    (hboundary : HasNonnegativeUpperBoundary Q)
    (hroots : ∀ x : ℝ, 0 < x → (H n (x:ℂ)).IsRoot (F (x:ℂ)))
    (hmod : ∀ x : ℝ, 0 < x → Q (x:ℂ)=(‖F (x:ℂ)‖:ℂ))
    (hlim : Tendsto (fun s => Q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane) (𝓝 (θ:ℂ)))
    {s : ℝ} (hs : 1 ≤ s) : (n:ℝ)/4 < ‖F (s:ℂ)‖-s+1 := by
  have hgap := root_gap_of_holomorphic_modulus_upper_boundary hQ hboundary hroots hmod hlim hs
  have hquarter := quarter_lt_schurConstant
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

/-- The proved inverse-parameter remainder implies the real limiting excess
needed by the half-plane argument. The limit is along the entire slit plane. -/
theorem tendsto_modulus_excess_of_remainder {Q : ℂ → ℂ} {θ : ℝ}
    (hrem : (fun s => Q s-s-(θ:ℂ))
      =O[cocompact ℂ ⊓ 𝓟 Complex.slitPlane] (fun s => (1:ℂ)/s)) :
    Tendsto (fun s => Q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane) (𝓝 (θ:ℂ)) := by
  have hinv : Tendsto (fun s : ℂ => (1:ℂ)/s)
      (cocompact ℂ ⊓ 𝓟 Complex.slitPlane) (𝓝 (0:ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht := (tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop
    simpa only [norm_div,norm_one,one_div,norm_inv,Pi.inv_apply] using! ht.mono_left
      (show cocompact ℂ ⊓ 𝓟 Complex.slitPlane ≤ cocompact ℂ from inf_le_left)
  exact tendsto_sub_nhds_zero_iff.mp (hrem.trans_tendsto hinv)

/-- Direct use of the global Hermite remainder in the numerical root gap. -/
theorem quarter_root_gap_of_holomorphic_modulus_upper_boundary_remainder {n : ℕ}
    {F Q : ℂ → ℂ} {θ : ℝ}
    (hQ : AnalyticOnNhd ℂ Q Complex.slitPlane)
    (hboundary : HasNonnegativeUpperBoundary Q)
    (hroots : ∀ x : ℝ, 0 < x → (H n (x:ℂ)).IsRoot (F (x:ℂ)))
    (hmod : ∀ x : ℝ, 0 < x → Q (x:ℂ)=(‖F (x:ℂ)‖:ℂ))
    (hrem : (fun s => Q s-s-(θ:ℂ))
      =O[cocompact ℂ ⊓ 𝓟 Complex.slitPlane] (fun s => (1:ℂ)/s))
    {s : ℝ} (hs : 1 ≤ s) : (n:ℝ)/4 < ‖F (s:ℂ)‖-s+1 :=
  quarter_root_gap_of_holomorphic_modulus_upper_boundary hQ hboundary hroots hmod
    (tendsto_modulus_excess_of_remainder hrem) hs

end Laguerre
