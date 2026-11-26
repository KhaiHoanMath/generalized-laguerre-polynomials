import Laguerre.RootBoundaryBands

/-!
# Transport across consecutive boundary intervals

A branch whose carried angle is strictly between zero and `2π` on the
interval to the right of `-m` either remains in that interval of angles
on the left or becomes the positive branch with carried angle exactly
`2π`. Every ingredient is derived from the actual root and logarithm.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- Regularity of every parameter in the interval immediately left of
`-m`, in a form convenient for boundary transport. -/
theorem regular_parameter_left_interval (n m : ℕ) {t : ℝ}
    (ht : t∈Ioo (-(m:ℝ)-1) (-(m:ℝ))) : IsRegularRootParameter n (t:ℂ) := by
  apply regular_parameter_of_mem_rootRegularStrip n (m+1)
  simp only [rootRegularStrip,mem_ofPred_eq,Complex.ofReal_re,Nat.cast_add,Nat.cast_one]
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

/-- On a positive boundary branch, a known limiting carried angle fixes
that angle throughout the adjacent regular interval. -/
theorem boundary_left_log_angle_eq_of_positive_limit {n m : ℕ} (hn : 0<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    (hpos : ∀ t : ℝ, t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) →
      (upperRootExtension F t).im=0 ∧ 0<(upperRootExtension F t).re)
    {θ : ℝ} (hlim : Tendsto (fun r : ℝ =>
      (upperRootExtension L ((-(m:ℝ)+r:ℝ):ℂ)).im) (𝓝[<] 0) (𝓝 θ)) :
    ∀ t : ℝ, t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) → (upperRootExtension L t).im=θ := by
  let I := Ioo (-(m:ℝ)-1) (-(m:ℝ))
  have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ioo
  have hLc : Continuous (fun t : I => upperRootExtension L t.val) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_upper_root_log_boundary hn hF hL hFr he
      (fun t ht => regular_parameter_left_interval n m ht))
  have hpositive (t : I) : (Complex.exp (upperRootExtension L t.val)).im=0 ∧
      0<(Complex.exp (upperRootExtension L t.val)).re := by
    rw [exp_upper_root_log_boundary hn hF hL hFr he (regular_parameter_left_interval n m t.property)]
    exact hpos t t.property
  intro t ht
  have hconst := continuous_log_im_constant_of_positive hLc hpositive (⟨t,ht⟩:I)
  have hconstlim : Tendsto (fun r : ℝ => (upperRootExtension L ((-(m:ℝ)+r:ℝ):ℂ)).im)
      (𝓝[<] 0) (𝓝 (upperRootExtension L t).im) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(show ∀ᶠ r : ℝ in 𝓝 0, (-1:ℝ)<r from Ioi_mem_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr1 hr0
    change r<0 at hr0
    have hrI : -(m:ℝ)+r∈I := ⟨by linarith,by linarith⟩
    exact (hconst ⟨_,hrI⟩).symm
  exact tendsto_nhds_unique hconstlim hlim

/-- A limiting angle strictly inside the normalized band fixes that
band throughout the interval to the left. -/
theorem boundary_left_log_band_of_limit {n m : ℕ} (hn : 0<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {θ : ℝ} (hθ : θ∈Ioo (0:ℝ) (2*Real.pi))
    (hlim : Tendsto (fun r : ℝ => (upperRootExtension L ((-(m:ℝ)+r:ℝ):ℂ)).im)
      (𝓝[<] 0) (𝓝 θ)) :
    ∀ t : ℝ, t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) →
      (upperRootExtension L t).im∈Ioo (0:ℝ) (2*Real.pi) := by
  let I := Ioo (-(m:ℝ)-1) (-(m:ℝ))
  have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ioo
  have hnear : ∀ᶠ r : ℝ in 𝓝[<] 0, -(m:ℝ)+r∈I ∧
      (upperRootExtension L ((-(m:ℝ)+r:ℝ):ℂ)).im∈Ioo (0:ℝ) (2*Real.pi) := by
    filter_upwards [hlim.eventually (isOpen_Ioo.mem_nhds hθ),
      (show ∀ᶠ r : ℝ in 𝓝 0, (-1:ℝ)<r from Ioi_mem_nhds (by norm_num)).filter_mono
        nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hrθ hr1 hr0
    change r<0 at hr0
    exact ⟨⟨by linarith,by linarith⟩,hrθ⟩
  obtain ⟨r,hrI,hrθ⟩ := hnear.exists
  have hLc := continuousOn_iff_continuous_domRestrict.mp (continuousOn_upper_root_log_boundary hn hF hL hFr he
    (fun t ht => regular_parameter_left_interval n m ht))
  have hFc := continuousOn_iff_continuous_domRestrict.mp
    ((continuous_upper_root_boundary hn hF hFr).continuousOn (s:=I))
  have hbe (t : I) : Complex.exp (upperRootExtension L t.val)=upperRootExtension F t.val :=
    exp_upper_root_log_boundary hn hF hL hFr he (regular_parameter_left_interval n m t.property)
  have hbr (t : I) : (H n (t.val:ℂ)).IsRoot (upperRootExtension F t.val) :=
    (continuousOn_upperRootExtension hn hF hFr).2.2 _ (by simp [rootClosedUpperHalfPlane])
  have hoff : ¬((upperRootExtension F ((-(m:ℝ)+r:ℝ):ℂ)).im=0 ∧
      0<(upperRootExtension F ((-(m:ℝ)+r:ℝ):ℂ)).re) := by
    rw [←hbe ⟨_,hrI⟩]
    exact exp_not_positive_of_im_mem_Ioo hrθ
  have hb := real_root_log_im_mem_Ioo (A:=I) hn continuous_subtype_val
    (fun t => regular_parameter_left_interval n m t.property) hFc hLc hbr hbe
    (⟨_,hrI⟩:I) hoff hrθ
  exact fun t ht => hb ⟨t,ht⟩

/-- An active normalized branch crosses to an active normalized branch
or to the positive branch with angle exactly `2π`. -/
theorem boundary_log_band_crossing_active {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    (hband : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
      (upperRootExtension L t).im∈Ioo (0:ℝ) (2*Real.pi)) :
    (∀ t : ℝ, t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) →
      (upperRootExtension L t).im∈Ioo (0:ℝ) (2*Real.pi)) ∨
    (∀ t : ℝ, t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) → (upperRootExtension L t).im=2*Real.pi) := by
  have hn : 0<n := by omega
  have hoff : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
      ¬((upperRootExtension F t).im=0 ∧ 0<(upperRootExtension F t).re) := by
    intro t ht
    have hreg := regular_parameter_of_mem_rootRegularStrip n m (s:=(t:ℂ)) ht
    rw [←exp_upper_root_log_boundary hn hF hL hFr he hreg]
    exact exp_not_positive_of_im_mem_Ioo (hband t ht)
  have hzero := upper_root_tends_zero_of_nonpositive_right_interval hm hF hFr hoff
  obtain ⟨l,hlpow,hl⟩ := exists_singular_root_log_asymptotic hm hF hL hFr he hzero
  obtain ⟨hright,hleft⟩ := singular_boundary_angle_limits_of_normalized_limit hm hF hL hFr he hl
  have hlband : l.im∈Icc (0:ℝ) (2*Real.pi) := by
    apply isClosed_Icc.mem_of_tendsto hright
    filter_upwards [(show ∀ᶠ r : ℝ in 𝓝 0, r<1 from Iio_mem_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr1 hr0
    change 0<r at hr0
    have h := hband (-(m:ℝ)+r) ⟨by linarith,by linarith⟩
    exact ⟨h.1.le,h.2.le⟩
  obtain ⟨hlo,hhi⟩ := crossing_log_angle_bounds (by omega) (crossingConstant_pos hm.le) hlpow hlband
  have hp : 0<Real.pi/((n-m:ℕ):ℝ) := div_pos Real.pi_pos (by exact_mod_cast (show 0<n-m by omega))
  by_cases hend : l.im+Real.pi/((n-m:ℕ):ℝ)=2*Real.pi
  · right
    apply boundary_left_log_angle_eq_of_positive_limit hn hF hL hFr he
      (positive_left_interval_of_crossing_angle_endpoint hm hF hL hFr he hl hend)
    simpa only [hend] using hleft
  · left
    exact boundary_left_log_band_of_limit hn hF hL hFr he
      ⟨by linarith,lt_of_le_of_ne (by linarith) hend⟩ hleft

end Laguerre
