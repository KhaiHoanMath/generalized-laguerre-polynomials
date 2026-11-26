import Laguerre.RootBoundaryMatching

/-!
# Logarithmic asymptotics at a singular parameter

A prescribed logarithm of an actual zero-cluster branch has the exact
leading term `log (s+m)/(n-m)`. Its remainder has a finite limit whose
exponential is one of the roots of the crossing polynomial. The proof
uses the complete singular root system and connectedness of an upper
half-disk; no choice of boundary labeling is assumed.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- A continuous logarithm above the real axis has a finite boundary
limit whenever its exponential tends to a nonzero value. Connectedness
prevents its integer logarithmic ambiguity from changing near the point. -/
theorem exists_upper_log_limit_of_exp_tendsto {u : ℂ → ℂ}
    (hu : ContinuousOn u rootUpperHalfPlane) {s₀ : ℝ} {w : ℂ} (hw : w≠0)
    (he : Tendsto (fun s => Complex.exp (u s))
      (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 w)) :
    ∃ l : ℂ, Complex.exp l=w ∧
      Tendsto u (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 l) := by
  let v : ℂ → ℂ := fun s => Complex.log (Complex.exp (u s)/w)
  have hratio : Tendsto (fun s => Complex.exp (u s)/w)
      (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 (1:ℂ)) := by
    simpa only [div_self hw] using he.div_const w
  have hvlim : Tendsto v (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 0) := by
    simpa only [Complex.log_one] using hratio.clog Complex.one_mem_slitPlane
  have hnear : ∀ᶠ s in 𝓝[rootUpperHalfPlane] (s₀:ℂ),
      Complex.exp (u s)/w∈Complex.slitPlane :=
    hratio.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let V := Metric.ball (s₀:ℂ) ε∩rootUpperHalfPlane
  have hVc : IsPreconnected V := ((convex_ball (s₀:ℂ) ε).inter
    convex_rootUpperHalfPlane).isPreconnected
  have : PreconnectedSpace V := Subtype.preconnectedSpace hVc
  have hv : ContinuousOn v V :=
    (((hu.mono inter_subset_right).cexp).div_const w).clog (fun s hs => hball hs)
  have hexp (s : ℂ) (hs : s∈V) : Complex.exp (u s-v s)=w := by
    rw [Complex.exp_sub,show Complex.exp (v s)=Complex.exp (u s)/w from
      Complex.exp_log (Complex.slitPlane_ne_zero (hball hs))]
    field_simp
  let a : ℂ := (s₀:ℂ)+(ε/2:ℝ)*Complex.I
  have ha : a∈V := by
    constructor
    · change dist a (s₀:ℂ)<ε
      rw [dist_eq_norm]
      dsimp [a]
      rw [add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (by positivity : 0<ε/2)]
      linarith
    · change 0<a.im
      simp [a]
      positivity
  let l := u a-v a
  have hconst := continuous_log_unique (A := V)
    (continuousOn_iff_continuous_domRestrict.mp ((hu.mono inter_subset_right).sub hv))
    (continuous_const (y:=l))
    (fun s => (hexp s s.property).trans (hexp a ha).symm) (⟨a,ha⟩:V) rfl
  have hmem : ∀ᶠ s in 𝓝[rootUpperHalfPlane] (s₀:ℂ), s∈V := by
    filter_upwards [(show ∀ᶠ s in 𝓝 (s₀:ℂ), s∈Metric.ball (s₀:ℂ) ε from
      Metric.ball_mem_nhds _ hε).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with s hb hs
    exact ⟨hb,hs⟩
  refine ⟨l,hexp a ha,?_⟩
  apply (show Tendsto (fun s => v s+l) (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 l) by
    simpa using hvlim.add_const l).congr'
  filter_upwards [hmem] with s hs
  have h := congr_fun hconst ⟨s,hs⟩
  change u s-v s=l at h
  linear_combination -h

/-- The exponential of the logarithmic leading term is exactly the
principal ramified coordinate above the real parameter axis. -/
theorem exp_crossing_log {n m : ℕ} {s : ℂ} (hs : s∈rootUpperHalfPlane) :
    Complex.exp (Complex.log (s+(m:ℂ))/((n-m:ℕ):ℂ))=crossingParameterRoot n m s := by
  have hs0 : s+(m:ℂ)≠0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    exact hs.ne' this
  rw [crossingParameterRoot,Complex.cpow_def_of_ne_zero hs0]
  congr 1

/-- The logarithmic correction of every prescribed branch tending to
zero has a finite limit at the singular parameter. The limiting constant
is tied to the explicit crossing polynomial, rather than assumed. -/
theorem exists_singular_root_log_asymptotic {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (hexp : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    (hzero : Tendsto F (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 0)) :
    ∃ l : ℂ, (Complex.exp l)^(n-m)=-(crossingConstant n m:ℂ) ∧
      Tendsto (fun s => L s-Complex.log (s+(m:ℂ))/((n-m:ℕ):ℂ))
        (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 l) := by
  obtain ⟨w,f,ε,hε,hw,hf,hf0,hmatch⟩ := exists_singular_root_branch_matching hm hF hFr hzero
  have hw0 : w≠0 := by
    intro he
    rw [he,zero_pow (by omega : n-m≠0)] at hw
    have hc := crossingConstant_pos hm.le
    have : (crossingConstant n m:ℂ)=0 := by simpa using hw.symm
    have : crossingConstant n m=0 := Complex.ofReal_eq_zero.mp this
    linarith
  let u : ℂ → ℂ := fun s => L s-Complex.log (s+(m:ℂ))/((n-m:ℕ):ℂ)
  have hu : ContinuousOn u rootUpperHalfPlane := by
    apply hL.sub
    exact ((continuousOn_id.add continuousOn_const).clog
      (fun s hs => Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hs.ne')))).div_const _
  have hFt : Tendsto (fun s => f (crossingParameterRoot n m s))
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 w) := by
    simpa only [hf0] using! hf.continuousAt.tendsto.comp
      ((tendsto_crossingParameterRoot hm).mono_left nhdsWithin_le_nhds)
  have he : Tendsto (fun s => Complex.exp (u s))
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 w) := by
    apply hFt.congr'
    filter_upwards [(show ∀ᶠ s in 𝓝 (-(m:ℂ)), s∈Metric.ball (-(m:ℂ)) ε from
      Metric.ball_mem_nhds _ hε).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with s hb hs
    dsimp [u]
    rw [Complex.exp_sub,hexp s hs,exp_crossing_log hs,hmatch ⟨hb,hs⟩]
    exact (mul_div_cancel_left₀ _ (crossingParameterRoot_ne_zero hm hs)).symm
  obtain ⟨l,hl,hlim⟩ := exists_upper_log_limit_of_exp_tendsto hu hw0
    (s₀ := -(m:ℝ)) (by simpa using he)
  exact ⟨l,by rw [hl]; exact hw,by simpa using hlim⟩

end Laguerre
