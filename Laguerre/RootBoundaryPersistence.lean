import Laguerre.RootBoundaryAngles

/-!
# Positive residual branches and the vanishing cluster

The upper boundary of each actual root branch is a continuous real-
parameter root family. A nonzero boundary value at a singular integral
parameter is positive and stays positive on both neighboring real sides.
Consequently every branch off the positive axis immediately to the right
must belong to the vanishing cluster, so the exact logarithmic crossing
law applies to it.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- Every nonzero root of a negative integral fiber is positive real. -/
theorem nonzero_negative_fiber_root_positive {n m : ℕ} (hm : m≤n) {z : ℂ}
    (hz : (H n (-(m:ℂ))).IsRoot z) (hz0 : z≠0) : z.im=0 ∧ 0<z.re := by
  apply negative_fiber_residual_root_positive hm
  have h := hz.eq_zero
  rw [H_negative_fiber n m hm,eval_mul,eval_pow,eval_X] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz0)

/-- The canonical upper root boundary is continuous as a function of the
real parameter on the entire real line, including singular parameters. -/
theorem continuous_upper_root_boundary {n : ℕ} (hn : 0<n)
    {F : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s)) :
    Continuous (fun t : ℝ => upperRootExtension F (t:ℂ)) :=
  (continuousOn_upperRootExtension hn hF hFr).1.comp_continuous
    Complex.continuous_ofReal (fun _ => by simp [rootClosedUpperHalfPlane])

/-- A positive boundary root persists on both real sides of its
parameter even when the other roots collide there. -/
theorem upper_root_boundary_positive_near {n : ℕ} (hn : 0<n)
    {F : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s)) {s₀ : ℝ}
    (hreal : (upperRootExtension F s₀).im=0)
    (hpos : 0<(upperRootExtension F s₀).re) :
    ∀ᶠ t : ℝ in 𝓝 s₀,
      (upperRootExtension F t).im=0 ∧ 0<(upperRootExtension F t).re := by
  let B : ℝ → ℂ := fun t => upperRootExtension F t
  have hBc : Continuous B := continuous_upper_root_boundary hn hF hFr
  have hBr (t : ℝ) : (H n (t:ℂ)).IsRoot (B t) :=
    (continuousOn_upperRootExtension hn hF hFr).2.2 _ (by simp [rootClosedUpperHalfPlane])
  have hz0 : B s₀≠0 := by
    intro he
    have := congrArg Complex.re he
    change (upperRootExtension F s₀).re=0 at this
    linarith
  obtain ⟨g,hga,hg0,hgr,hgu⟩ := analytic_root_branch_of_simple (hBr s₀)
    (derivative_ne_zero_at_nonzero_root n (s₀:ℂ) hz0 (hBr s₀))
  have hpair : Tendsto (fun t : ℝ => ((t:ℂ),B t)) (𝓝 s₀) (𝓝 ((s₀:ℂ),B s₀)) :=
    (Complex.continuous_ofReal.prodMk hBc).tendsto s₀
  have hconj : Tendsto (fun t : ℝ => ((t:ℂ),starRingEnd ℂ (B t)))
      (𝓝 s₀) (𝓝 ((s₀:ℂ),B s₀)) := by
    have hzc : starRingEnd ℂ (B s₀)=B s₀ := Complex.conj_eq_iff_im.mpr hreal
    simpa only [Function.comp_apply,hzc] using!
      (Complex.continuous_ofReal.prodMk (Complex.continuous_conj.comp hBc)).tendsto s₀
  have hp : ∀ᶠ t : ℝ in 𝓝 s₀, 0<(B t).re :=
    (Complex.continuous_re.comp hBc).continuousAt.eventually (Ioi_mem_nhds hpos)
  filter_upwards [hpair.eventually hgu,hconj.eventually hgu,hp] with t ht hc hp
  refine ⟨Complex.conj_eq_iff_im.mp ?_,hp⟩
  exact (hc.mp (conjugate_root_of_real_parameter (hBr t))).trans (ht.mp (hBr t)).symm

/-- A branch whose boundary stays off the positive axis on `(-m,1-m)`
must tend to the zero cluster at `-m`. -/
theorem upper_root_tends_zero_of_nonpositive_right_interval {n m : ℕ} (hm : m<n)
    {F : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (hoff : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
      ¬((upperRootExtension F t).im=0 ∧ 0<(upperRootExtension F t).re)) :
    Tendsto F (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 0) := by
  have hn : 0<n := by omega
  obtain ⟨z,hz,hlim⟩ := exists_upper_root_boundary_limit hn hF hFr (-(m:ℝ))
  have hval : upperRootExtension F (-(m:ℂ))=z := by
    apply extendFrom_eq
    · rw [closure_rootUpperHalfPlane]
      simp [rootClosedUpperHalfPlane]
    · simpa using hlim
  have hz0 : z=0 := by
    by_contra hne
    have hpos := nonzero_negative_fiber_root_positive hm.le (by simpa using hz) hne
    have hnear := upper_root_boundary_positive_near hn hF hFr
      (s₀ := -(m:ℝ)) (by simpa only [Complex.ofReal_neg,Complex.ofReal_natCast,hval] using hpos.1)
      (by simpa only [Complex.ofReal_neg,Complex.ofReal_natCast,hval] using hpos.2)
    have hevent : ∀ᶠ t : ℝ in 𝓝[>] (-(m:ℝ)),
        t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) ∧
        (upperRootExtension F t).im=0 ∧ 0<(upperRootExtension F t).re := by
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
        (show ∀ᶠ t : ℝ in 𝓝 (-(m:ℝ)), t<1-(m:ℝ) from
          Iio_mem_nhds (by linarith)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
        with t ht ht1 ht0
      exact ⟨⟨ht0,ht1⟩,ht⟩
    obtain ⟨t,ht,hpositive⟩ := hevent.exists
    exact hoff t ht hpositive
  simpa [hz0] using hlim

/-- Hence the exact logarithmic crossing law applies to every branch
that has not yet reached the positive axis on the interval to the right. -/
theorem exists_boundary_angle_jump_of_nonpositive_right_interval {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    (hoff : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
      ¬((upperRootExtension F t).im=0 ∧ 0<(upperRootExtension F t).re)) :
    ∃ l : ℂ, (Complex.exp l)^(n-m)=-(crossingConstant n m:ℂ) ∧
      Tendsto (fun t : ℝ => (upperRootExtension L ((-(m:ℝ)+t:ℝ):ℂ)).im)
        (𝓝[>] 0) (𝓝 l.im) ∧
      Tendsto (fun t : ℝ => (upperRootExtension L ((-(m:ℝ)+t:ℝ):ℂ)).im)
        (𝓝[<] 0) (𝓝 (l.im+Real.pi/((n-m:ℕ):ℝ))) :=
  exists_singular_boundary_angle_jump hm hF hL hFr he
    (upper_root_tends_zero_of_nonpositive_right_interval hm hF hFr hoff)

end Laguerre
