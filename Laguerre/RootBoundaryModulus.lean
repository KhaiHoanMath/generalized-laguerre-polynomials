import Laguerre.RootBoundaryRootLimits

/-!
# Continuous boundary values of the holomorphic modulus

A continuous square root on the connected upper half-plane has a finite
boundary limit whenever its square does. Near a nonzero limiting square,
a local logarithm gives two continuous square roots and connectedness fixes
the sign. At a zero limiting square, the norm gives convergence to zero.
Applying this to the product of the two actual root branches constructs the
continuous closed-half-plane extension of the holomorphic modulus.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- A continuous square root above the real axis has a finite limit when
its square has a finite limit. No boundary sign is assumed. -/
theorem exists_upper_boundary_limit_of_square_tendsto {q : ℂ → ℂ}
    (hq : ContinuousOn q rootUpperHalfPlane) {s₀ : ℝ} {a : ℂ}
    (hsq : Tendsto (fun s => (q s)^2) (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 a)) :
    ∃ z : ℂ, z^2=a ∧ Tendsto q (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 z) := by
  by_cases ha : a=0
  · subst a
    refine ⟨0,by simp,?_⟩
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_pow,norm_zero,Real.sqrt_zero,Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using hsq.norm.sqrt
  · obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide)
    have hz0 : z≠0 := by intro he; simp [he] at hz; exact ha hz.symm
    let v : ℂ → ℂ := fun s => z * Complex.exp (Complex.log ((q s)^2/a)/2)
    have hratio : Tendsto (fun s => (q s)^2/a)
        (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 (1:ℂ)) := by
      simpa only [div_self ha] using hsq.div_const a
    have hvlim : Tendsto v (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 z) := by
      simpa [v] using
        (((hratio.clog Complex.one_mem_slitPlane).div_const (2:ℂ)).cexp.const_mul z)
    have hnear : ∀ᶠ s in 𝓝[rootUpperHalfPlane] (s₀:ℂ), (q s)^2/a ∈ Complex.slitPlane :=
      hratio.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    let V := Metric.ball (s₀:ℂ) ε ∩ rootUpperHalfPlane
    have hV : IsPreconnected V := ((convex_ball (s₀:ℂ) ε).inter
      convex_rootUpperHalfPlane).isPreconnected
    have hvc : ContinuousOn v V := by
      apply continuousOn_const.mul
      exact (((hq.mono inter_subset_right).pow 2).div_const a |>.clog
        (fun s hs => hball hs)).div_const _ |>.cexp
    have hv0 (s : ℂ) : v s≠0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
    have hv2 (s : ℂ) (hs : s∈V) : (v s)^2=(q s)^2 := by
      dsimp [v]
      rw [mul_pow,hz,←Complex.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      have he : (2:ℂ)*(Complex.log ((q s)^2/a)/2)=Complex.log ((q s)^2/a) := by ring
      rw [he,Complex.exp_log (Complex.slitPlane_ne_zero (hball hs))]
      field_simp
    have heq := hV.eq_or_eq_neg_of_sq_eq (hq.mono inter_subset_right) hvc
      (fun s hs => (hv2 s hs).symm) (fun {s} _ => hv0 s)
    have hmem : ∀ᶠ s in 𝓝[rootUpperHalfPlane] (s₀:ℂ), s∈V := by
      filter_upwards [(show ∀ᶠ s in 𝓝 (s₀:ℂ), s∈Metric.ball (s₀:ℂ) ε from
        Metric.ball_mem_nhds _ hε).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
        with s hb hu
      exact ⟨hb,hu⟩
    rcases heq with he | he
    · exact ⟨z,hz,hvlim.congr' (hmem.mono fun s hs => (he hs).symm)⟩
    · refine ⟨-z,by simpa only [neg_sq] using hz,?_⟩
      exact hvlim.neg.congr' (hmem.mono fun s hs => (he hs).symm)

/-- The holomorphic square root of two actual root branches has a finite
limit at every real boundary point. -/
theorem exists_upper_modulus_boundary_limit {n : ℕ} (hn : 0<n)
    {f g q : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hg : ContinuousOn g rootUpperHalfPlane) (hq : ContinuousOn q rootUpperHalfPlane)
    (hfr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hgr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (g s))
    (hsq : ∀ s∈rootUpperHalfPlane, (q s)^2=f s*g s) (s₀ : ℝ) :
    ∃ z : ℂ, Tendsto q (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 z) := by
  obtain ⟨x,_,hx⟩ := exists_upper_root_boundary_limit hn hf hfr s₀
  obtain ⟨y,_,hy⟩ := exists_upper_root_boundary_limit hn hg hgr s₀
  have hlim : Tendsto (fun s => (q s)^2)
      (𝓝[rootUpperHalfPlane] (s₀:ℂ)) (𝓝 (x*y)) := by
    apply (hx.mul hy).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hsq s hs).symm
  obtain ⟨z,_,hz⟩ := exists_upper_boundary_limit_of_square_tendsto hq hlim
  exact ⟨z,hz⟩

/-- The actual holomorphic modulus admits a continuous extension over
all boundary fibers. Its square remains the product of the extended root
branches throughout the closed upper half-plane. -/
theorem continuousOn_upperModulusExtension {n : ℕ} (hn : 0<n)
    {f g q : ℂ → ℂ} (hf : ContinuousOn f rootUpperHalfPlane)
    (hg : ContinuousOn g rootUpperHalfPlane) (hq : ContinuousOn q rootUpperHalfPlane)
    (hfr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (f s))
    (hgr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (g s))
    (hsq : ∀ s∈rootUpperHalfPlane, (q s)^2=f s*g s) :
    ContinuousOn (upperRootExtension q) rootClosedUpperHalfPlane ∧
      EqOn (upperRootExtension q) q rootUpperHalfPlane ∧
      ∀ s∈rootClosedUpperHalfPlane,
        (upperRootExtension q s)^2=upperRootExtension f s*upperRootExtension g s := by
  have hclosure : rootClosedUpperHalfPlane ⊆ closure rootUpperHalfPlane := by
    rw [closure_rootUpperHalfPlane]
  have hex (s : ℂ) (hs : s∈rootClosedUpperHalfPlane) :
      ∃ z : ℂ, Tendsto q (𝓝[rootUpperHalfPlane] s) (𝓝 z) := by
    by_cases hpos : 0<s.im
    · exact ⟨q s,hq s hpos⟩
    · have him : s.im=0 := le_antisymm (le_of_not_gt hpos) hs
      have hsreal : s=(s.re:ℂ) := Complex.ext rfl him
      rw [hsreal]
      exact exists_upper_modulus_boundary_limit hn hf hg hq hfr hgr hsq s.re
  refine ⟨continuousOn_extendFrom hclosure hex,extendFrom_extends hq,?_⟩
  intro s hs
  have := mem_closure_iff_nhdsWithin_neBot.mp (hclosure hs)
  have htq : Tendsto q (𝓝[rootUpperHalfPlane] s) (𝓝 (upperRootExtension q s)) :=
    tendsto_extendFrom (hex s hs)
  have htf : Tendsto f (𝓝[rootUpperHalfPlane] s) (𝓝 (upperRootExtension f s)) :=
    tendsto_extendFrom (by obtain ⟨z,_,hz⟩ := upper_root_limit_on_closed_halfPlane hn hf hfr hs; exact ⟨z,hz⟩)
  have htg : Tendsto g (𝓝[rootUpperHalfPlane] s) (𝓝 (upperRootExtension g s)) :=
    tendsto_extendFrom (by obtain ⟨z,_,hz⟩ := upper_root_limit_on_closed_halfPlane hn hg hgr hs; exact ⟨z,hz⟩)
  apply tendsto_nhds_unique (htq.pow 2)
  apply (htf.mul htg).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hsq t ht).symm

end Laguerre
