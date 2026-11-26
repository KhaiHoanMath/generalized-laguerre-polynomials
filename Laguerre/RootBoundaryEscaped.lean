import Laguerre.RootBoundaryTransport

/-!
# Persistence of escaped boundary labels

A branch already on the positive axis with carried angle `2π` cannot
enter a vanishing cluster at a later singular fiber: the crossing
polynomial excludes that limiting angle. Its nonzero root and logarithm
therefore continue through the fiber, preserving positivity and angle.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- A finite carried-log limit at a singular parameter extends to the
same limit along the real boundary from both sides. -/
theorem tendsto_upper_log_real_boundary_of_limit {n m : ℕ} (hn : 0<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {l : ℂ} (hl : Tendsto L (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 l)) :
    Tendsto (fun t : ℝ => upperRootExtension L ((-(m:ℝ)+t:ℝ):ℂ)) (𝓝 0) (𝓝 l) := by
  let B := rootClosedUpperHalfPlane∩rootCrossingStrip m
  have hc : ContinuousOn (upperRootExtension L) B := by
    apply continuousOn_upperExtension_of_real_limits hL
    intro t ht
    by_cases heq : t=-(m:ℝ)
    · subst t
      exact ⟨l,by simpa using hl⟩
    · apply exists_regular_upper_root_log_limit hn hF hL hFr he
      rcases lt_or_gt_of_ne heq with hleft | hright
      · apply regular_parameter_left_interval n m
        exact ⟨ht.1,hleft⟩
      · exact regular_parameter_of_mem_rootRegularStrip n m ⟨hright,ht.2⟩
  have hmem : -(m:ℂ)∈B := by norm_num [B,rootClosedUpperHalfPlane,rootCrossingStrip]
  have hval : upperRootExtension L (-(m:ℂ))=l := by
    apply extendFrom_eq _ hl
    rw [closure_rootUpperHalfPlane]
    simp [rootClosedUpperHalfPlane]
  have ht : Tendsto (fun t : ℝ => ((-(m:ℝ)+t:ℝ):ℂ)) (𝓝 0) (𝓝[B] (-(m:ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun t : ℝ => ((-(m:ℝ)+t:ℝ):ℂ)) := by fun_prop
      simpa using hcont.tendsto 0
    · filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with t ht
      change 0≤((( -(m:ℝ)+t:ℝ):ℂ)).im ∧
        -(m:ℝ)-1<((( -(m:ℝ)+t:ℝ):ℂ)).re ∧ ((( -(m:ℝ)+t:ℝ):ℂ)).re<1-(m:ℝ)
      simp only [Complex.ofReal_im,Complex.ofReal_re]
      exact ⟨le_rfl,by linarith [ht.1],by linarith [ht.2]⟩
  simpa only [hval] using! (hc _ hmem).tendsto.comp ht

/-- A nonzero root at a negative integral boundary fiber stays positive
throughout the interval to its left. -/
theorem upper_root_positive_left_of_nonzero_boundary {n m : ℕ} (hn : 0<n) (hm : m≤n)
    {F : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (hne : upperRootExtension F (-(m:ℂ))≠0) :
    ∀ t : ℝ, t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) →
      (upperRootExtension F t).im=0 ∧ 0<(upperRootExtension F t).re := by
  have hz : (H n (-(m:ℂ))).IsRoot (upperRootExtension F (-(m:ℂ))) :=
    (continuousOn_upperRootExtension hn hF hFr).2.2 _ (by simp [rootClosedUpperHalfPlane])
  have hp := nonzero_negative_fiber_root_positive hm hz hne
  have hnear := upper_root_boundary_positive_near hn hF hFr (s₀:=-(m:ℝ))
    (by simpa using hp.1) (by simpa using hp.2)
  have hex : ∀ᶠ t : ℝ in 𝓝[<] (-(m:ℝ)),
      t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) ∧
      (upperRootExtension F t).im=0 ∧ 0<(upperRootExtension F t).re := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ t : ℝ in 𝓝 (-(m:ℝ)), -(m:ℝ)-1<t from
        Ioi_mem_nhds (by linarith)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with t hp ht1 ht0
    exact ⟨⟨ht1,ht0⟩,hp⟩
  obtain ⟨t,ht,hreal,hpos⟩ := hex.exists
  exact continuousOn_real_root_branch_positive hn isPreconnected_Ioo
    (fun t ht => regular_parameter_left_interval n m ht)
    (continuous_upper_root_boundary hn hF hFr).continuousOn
    (fun t _ => (continuousOn_upperRootExtension hn hF hFr).2.2 _
      (by simp [rootClosedUpperHalfPlane])) ht hreal hpos

/-- A constant carried boundary angle on the right determines its right
limit at the singular endpoint. -/
theorem tendsto_boundary_angle_right_of_constant {L : ℂ → ℂ} {m : ℕ} {θ : ℝ}
    (hθ : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) → (upperRootExtension L t).im=θ) :
    Tendsto (fun r : ℝ => (upperRootExtension L ((-(m:ℝ)+r:ℝ):ℂ)).im)
      (𝓝[>] 0) (𝓝 θ) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(show ∀ᶠ r : ℝ in 𝓝 0, r<1 from Iio_mem_nhds (by norm_num)).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr1 hr0
  change 0<r at hr0
  exact (hθ _ ⟨by linarith,by linarith⟩).symm

/-- A branch with carried angle `2π` on the right of a singular fiber
retains that angle on the whole interval to the left. -/
theorem boundary_log_band_crossing_escaped {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    (hθ : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) → (upperRootExtension L t).im=2*Real.pi) :
    ∀ t : ℝ, t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) → (upperRootExtension L t).im=2*Real.pi := by
  have hn : 0<n := by omega
  have hFlim : Tendsto F (𝓝[rootUpperHalfPlane] (-(m:ℂ)))
      (𝓝 (upperRootExtension F (-(m:ℂ)))) := by
    apply tendsto_extendFrom
    obtain ⟨z,hz,hzt⟩ := exists_upper_root_boundary_limit hn hF hFr (-(m:ℝ))
    exact ⟨z,by simpa using hzt⟩
  have hnonzero : upperRootExtension F (-(m:ℂ))≠0 := by
    intro hzero
    have hzt : Tendsto F (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 0) := by simpa [hzero] using hFlim
    obtain ⟨l,hlpow,hl⟩ := exists_singular_root_log_asymptotic hm hF hL hFr he hzt
    have hright := (singular_boundary_angle_limits_of_normalized_limit hm hF hL hFr he hl).1
    have hlimangle : l.im=2*Real.pi := tendsto_nhds_unique hright (tendsto_boundary_angle_right_of_constant hθ)
    have hbounds := crossing_log_angle_bounds (by omega) (crossingConstant_pos hm.le) hlpow
      (show l.im∈Icc (0:ℝ) (2*Real.pi) from ⟨by rw [hlimangle]; positivity,by rw [hlimangle]⟩)
    have hp : 0<Real.pi/((n-m:ℕ):ℝ) := div_pos Real.pi_pos (by exact_mod_cast (show 0<n-m by omega))
    linarith [hbounds.2]
  have heFlim : Tendsto (fun s => Complex.exp (L s)) (𝓝[rootUpperHalfPlane] (-(m:ℂ)))
      (𝓝 (upperRootExtension F (-(m:ℂ)))) := by
    apply hFlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (he s hs).symm
  obtain ⟨l,hlexp,hLt⟩ := exists_upper_log_limit_of_exp_tendsto hL hnonzero
    (s₀:=-(m:ℝ)) (by simpa using heFlim)
  have hreal := tendsto_upper_log_real_boundary_of_limit hn hF hL hFr he (by simpa using hLt)
  have hangle : l.im=2*Real.pi := tendsto_nhds_unique
    ((Complex.continuous_im.tendsto l |>.comp hreal).mono_left nhdsWithin_le_nhds)
    (tendsto_boundary_angle_right_of_constant hθ)
  apply boundary_left_log_angle_eq_of_positive_limit hn hF hL hFr he
    (upper_root_positive_left_of_nonzero_boundary hn hm.le hF hFr hnonzero)
  have hleft : Tendsto (fun r : ℝ => (upperRootExtension L ((-(m:ℝ)+r:ℝ):ℂ)).im)
      (𝓝[<] 0) (𝓝 l.im) := (Complex.continuous_im.tendsto l |>.comp hreal).mono_left nhdsWithin_le_nhds
  simpa only [hangle] using hleft

end Laguerre
