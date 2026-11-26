import Laguerre.RootBoundaryDistinct

/-!
# Strict argument order survives a singular crossing

Distinct active branches have strictly ordered limiting angles. The
common increment `π/(n-m)` preserves that order on entering the left
interval, and regular-interval ray separation preserves it throughout.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- Strict order between two active carried labels survives the next
singular crossing, including when the larger label becomes positive. -/
theorem boundary_order_crossing_active {n m : ℕ} (hn : 2≤n) (hm : m<n)
    {F G L M : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hG : ContinuousOn G rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane) (hM : ContinuousOn M rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (hGr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (G s))
    (hLe : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    (hMe : ∀ s∈rootUpperHalfPlane, Complex.exp (M s)=G s)
    (hbandL : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
      (upperRootExtension L t).im∈Ioo (0:ℝ) (2*Real.pi))
    (hbandM : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
      (upperRootExtension M t).im∈Ioo (0:ℝ) (2*Real.pi))
    (horder : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
      (upperRootExtension L t).im<(upperRootExtension M t).im)
    (hne : ∃ s∈rootUpperHalfPlane, F s≠G s)
    (hboundaryNe : ∀ t : ℝ, t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) →
      upperRootExtension F t≠upperRootExtension G t) :
    ∀ t : ℝ, t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) →
      (upperRootExtension L t).im<(upperRootExtension M t).im := by
  have hn0 : 0<n := by omega
  have hoffL : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
      ¬((upperRootExtension F t).im=0 ∧ 0<(upperRootExtension F t).re) := by
    intro t ht
    rw [←exp_upper_root_log_boundary hn0 hF hL hFr hLe
      (regular_parameter_of_mem_rootRegularStrip n m ht)]
    exact exp_not_positive_of_im_mem_Ioo (hbandL t ht)
  have hoffM : ∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
      ¬((upperRootExtension G t).im=0 ∧ 0<(upperRootExtension G t).re) := by
    intro t ht
    rw [←exp_upper_root_log_boundary hn0 hG hM hGr hMe
      (regular_parameter_of_mem_rootRegularStrip n m ht)]
    exact exp_not_positive_of_im_mem_Ioo (hbandM t ht)
  obtain ⟨l,hlpow,hl⟩ := exists_singular_root_log_asymptotic hm hF hL hFr hLe
    (upper_root_tends_zero_of_nonpositive_right_interval hm hF hFr hoffL)
  obtain ⟨k,hkpow,hk⟩ := exists_singular_root_log_asymptotic hm hG hM hGr hMe
    (upper_root_tends_zero_of_nonpositive_right_interval hm hG hGr hoffM)
  obtain ⟨hRl,hLl⟩ := singular_boundary_angle_limits_of_normalized_limit hm hF hL hFr hLe hl
  obtain ⟨hRk,hLk⟩ := singular_boundary_angle_limits_of_normalized_limit hm hG hM hGr hMe hk
  have hle : l.im≤k.im := by
    apply le_of_tendsto_of_tendsto hRl hRk
    filter_upwards [(show ∀ᶠ r : ℝ in 𝓝 0, r<1 from Iio_mem_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr1 hr0
    change 0<r at hr0
    exact (horder _ ⟨by linarith,by linarith⟩).le
  have hlt : l.im<k.im := lt_of_le_of_ne hle
    (singular_boundary_angles_ne hm hF hG hFr hGr hLe hMe hlpow hkpow hl hk hne)
  have hnear := hLl.eventually_lt hLk (by linarith)
  let I := Ioo (-(m:ℝ)-1) (-(m:ℝ))
  have hnearI : ∀ᶠ r : ℝ in 𝓝[<] 0, -(m:ℝ)+r∈I ∧
      (upperRootExtension L ((-(m:ℝ)+r:ℝ):ℂ)).im<
        (upperRootExtension M ((-(m:ℝ)+r:ℝ):ℂ)).im := by
    filter_upwards [hnear,(show ∀ᶠ r : ℝ in 𝓝 0, (-1:ℝ)<r from Ioi_mem_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hr1 hr0
    change r<0 at hr0
    exact ⟨⟨by linarith,by linarith⟩,hr⟩
  obtain ⟨r,hrI,hrorder⟩ := hnearI.exists
  have hbandleftM : ∀ t : ℝ, t∈I → (upperRootExtension M t).im≤2*Real.pi := by
    rcases boundary_log_band_crossing_active hm hG hM hGr hMe hbandM with ha | he
    · exact fun t ht => (ha t ht).2.le
    · exact fun t ht => (he t ht).le
  have hbandleftL : ∀ t : ℝ, t∈I → (upperRootExtension L t).im∈Ioo (0:ℝ) (2*Real.pi) := by
    rcases boundary_log_band_crossing_active hm hF hL hFr hLe hbandL with ha | he
    · exact ha
    · have h1 := he (-(m:ℝ)+r) hrI
      have h2 := hbandleftM (-(m:ℝ)+r) hrI
      linarith
  have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ioo
  have hLc := continuousOn_iff_continuous_domRestrict.mp (continuousOn_upper_root_log_boundary hn0 hF hL hFr hLe
    (fun t ht => regular_parameter_left_interval n m ht))
  have hMc := continuousOn_iff_continuous_domRestrict.mp (continuousOn_upper_root_log_boundary hn0 hG hM hGr hMe
    (fun t ht => regular_parameter_left_interval n m ht))
  have hFc := continuousOn_iff_continuous_domRestrict.mp ((continuous_upper_root_boundary hn0 hF hFr).continuousOn (s:=I))
  have hGc := continuousOn_iff_continuous_domRestrict.mp ((continuous_upper_root_boundary hn0 hG hGr).continuousOn (s:=I))
  have hrootF (t : I) : (H n (t.val:ℂ)).IsRoot (upperRootExtension F t.val) :=
    (continuousOn_upperRootExtension hn0 hF hFr).2.2 _ (by simp [rootClosedUpperHalfPlane])
  have hrootG (t : I) : (H n (t.val:ℂ)).IsRoot (upperRootExtension G t.val) :=
    (continuousOn_upperRootExtension hn0 hG hGr).2.2 _ (by simp [rootClosedUpperHalfPlane])
  have hexpF (t : I) : Complex.exp (upperRootExtension L t.val)=upperRootExtension F t.val :=
    exp_upper_root_log_boundary hn0 hF hL hFr hLe (regular_parameter_left_interval n m t.property)
  have hexpG (t : I) : Complex.exp (upperRootExtension M t.val)=upperRootExtension G t.val :=
    exp_upper_root_log_boundary hn0 hG hM hGr hMe (regular_parameter_left_interval n m t.property)
  have hbaseoff : ¬((upperRootExtension F ((-(m:ℝ)+r:ℝ):ℂ)).im=0 ∧
      0<(upperRootExtension F ((-(m:ℝ)+r:ℝ):ℂ)).re) := by
    rw [←hexpF ⟨_,hrI⟩]
    exact exp_not_positive_of_im_mem_Ioo (hbandleftL _ hrI)
  have hfinal := real_root_log_im_order (A:=I) hn continuous_subtype_val
    (fun t => regular_parameter_left_interval n m t.property) hFc hGc hLc hMc
    hrootF hrootG hexpF hexpG (⟨_,hrI⟩:I) hbaseoff (hboundaryNe _ hrI) hrorder
  exact fun t ht => hfinal ⟨t,ht⟩

end Laguerre
