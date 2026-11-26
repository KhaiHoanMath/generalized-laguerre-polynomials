import Laguerre.RootBoundaryPersistence

/-!
# The positive germ entering at a singular crossing

A real-parameter zero-cluster root with a positive rescaled limit is
positive for nearby parameters. The proof conjugates the rescaled root
and uses uniqueness of the simple root of the resolved crossing
polynomial. This identifies the maximal carried-angle germ without
assuming a boundary labeling or a root-count allocation.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- A root family in the left ramified parameter with a strictly positive
rescaled limit is itself positive near the crossing. -/
theorem positive_rescaled_root_near_left_crossing {n m : ℕ} (hm : m<n)
    {f : ℝ → ℂ} {a : ℂ} (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 a))
    (haim : a.im=0) (hapos : 0<a.re)
    (hroot : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      (H n (-(r:ℂ)^(n-m)-(m:ℂ))).IsRoot ((r:ℂ)*f r)) :
    ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), (f r).im=0 ∧ 0<(f r).re := by
  have hN : n-m≠0 := by omega
  obtain ⟨η,hη⟩ := IsAlgClosed.exists_pow_nat_eq (-1:ℂ) (n:=n-m) (by omega)
  have hη0 : η≠0 := by intro he; rw [he,zero_pow hN] at hη; norm_num at hη
  let ρ : ℝ → ℂ := fun r => η*(r:ℂ)
  have hρlim : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa [ρ] using! ((Complex.continuous_ofReal.tendsto 0).const_mul η).mono_left nhdsWithin_le_nhds
  have hpar (r : ℝ) : (ρ r)^(n-m)-(m:ℂ)=-(r:ℂ)^(n-m)-(m:ℂ) := by
    simp [ρ,mul_pow,hη]
  have hρ0 {r : ℝ} (hr : 0<r) : ρ r≠0 :=
    mul_ne_zero hη0 (Complex.ofReal_ne_zero.mpr hr.ne')
  have hscale (r : ℝ) : ρ r*(f r/η)=(r:ℂ)*f r := by dsimp [ρ]; field_simp
  have hr : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      (crossingScaling n m (ρ r)).IsRoot (f r/η) := by
    filter_upwards [hroot,self_mem_nhdsWithin] with r hr hp
    have he := hr.eq_zero
    rw [←hpar r,←hscale r,←crossingScaling_eval] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (hρ0 hp))
  have hpair := hρlim.prodMk_nhds (hf.div_const η)
  have hev := (analyticAt_crossingScaling_eval n m (0,a/η)).continuousAt.tendsto.comp hpair
  have hcross : (crossingScaling n m 0).IsRoot (a/η) := by
    apply tendsto_nhds_unique hev
    apply tendsto_const_nhds.congr'
    filter_upwards [hr] with r hr
    exact hr.eq_zero.symm
  obtain ⟨g,hga,hg0,hgroot,hgu⟩ := analytic_polynomial_root_branch
    (analyticAt_crossingScaling_eval n m (0,a/η)) hcross
    (crossingScaling_zero_root_simple hm hcross).2
  have hconj : Tendsto (fun r => starRingEnd ℂ (f r)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    simpa only [Complex.conj_eq_iff_im.mpr haim] using! Complex.continuous_conj.tendsto a |>.comp hf
  have hcr : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      (crossingScaling n m (ρ r)).IsRoot (starRingEnd ℂ (f r)/η) := by
    filter_upwards [hroot,self_mem_nhdsWithin] with r hr hp
    have hreal : -(r:ℂ)^(n-m)-(m:ℂ)=((-(r^(n-m))-(m:ℝ):ℝ):ℂ) := by push_cast; rfl
    rw [hreal] at hr
    have hc := conjugate_root_of_real_parameter hr
    have he := hc.eq_zero
    simp only [map_mul,Complex.conj_ofReal] at he
    rw [←hreal,←hpar r] at he
    have hs : (r:ℂ)*starRingEnd ℂ (f r)=ρ r*(starRingEnd ℂ (f r)/η) := by dsimp [ρ]; field_simp
    rw [hs,←crossingScaling_eval] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (hρ0 hp))
  have hcPair := hρlim.prodMk_nhds (hconj.div_const η)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0<(f r).re :=
    (Complex.continuous_re.tendsto a |>.comp hf).eventually (Ioi_mem_nhds hapos)
  filter_upwards [hpair.eventually hgu,hcPair.eventually hgu,hr,hcr,hpos]
    with r hfirst hsecond hr hc hp
  refine ⟨Complex.conj_eq_iff_im.mp ?_,hp⟩
  exact (div_left_inj' hη0).mp ((hsecond.mp hc).trans (hfirst.mp hr).symm)

/-- Exponentiating the carried logarithm at a regular boundary point
recovers the actual continued root. -/
theorem exp_upper_root_log_boundary {n : ℕ} (hn : 0<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {t : ℝ} (ht : IsRegularRootParameter n (t:ℂ)) :
    Complex.exp (upperRootExtension L t)=upperRootExtension F t := by
  have : NeBot (𝓝[rootUpperHalfPlane] (t:ℂ)) := rootUpperHalfPlane_nhds_neBot t
  have hLt := tendsto_extendFrom (exists_regular_upper_root_log_limit hn hF hL hFr he ht)
  have hFt := tendsto_extendFrom (by
    obtain ⟨z,hz,hzn,hzt⟩ := exists_regular_boundary_root_limit hn hF hFr ht
    exact ⟨z,hzt⟩)
  apply tendsto_nhds_unique hLt.cexp
  apply hFt.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (he s hs).symm

/-- The upper principal logarithm of a negative real power, divided by
its exponent, separates into a real logarithm and the fixed phase. -/
theorem log_neg_real_pow_div {N : ℕ} (hN : 0<N) {r : ℝ} (hr : 0<r) :
    Complex.log (-(r:ℂ)^N)/(N:ℂ)=
      (Real.log r:ℂ)+(Real.pi:ℂ)*Complex.I/(N:ℂ) := by
  have hp : (0:ℝ)<r^N := pow_pos hr _
  have hrepr : -(r:ℂ)^N=((r^N:ℝ):ℂ)*(-1:ℂ) := by push_cast; ring
  rw [hrepr,Complex.log_ofReal_mul hp (by norm_num),Real.log_pow,Complex.log_neg_one]
  push_cast
  have hnz : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- The angular crossing expansion also gives the actual left rescaled
root limit, in the real ramified coordinate. -/
theorem tendsto_rescaled_upper_root_left {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {l : ℂ} (hl : Tendsto (normalizedCrossingLog L n m)
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 l)) :
    Tendsto (fun r : ℝ => upperRootExtension F ((-(m:ℝ)-r^(n-m):ℝ):ℂ)/(r:ℂ))
      (𝓝[>] 0) (𝓝 (Complex.exp (l+(Real.pi:ℂ)*Complex.I/((n-m:ℕ):ℂ)))) := by
  have hN : n-m≠0 := by omega
  have hp : Tendsto (fun r : ℝ => r^(n-m)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow hN,id_eq] using! ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 (0:ℝ)) (𝓝 0)).pow (n-m)).mono_left nhdsWithin_le_nhds
  have hlim := tendsto_normalizedCrossingLog_real_boundary hm hF hL hFr he hl
  have hnorm : Tendsto (fun r : ℝ => upperRootExtension (normalizedCrossingLog L n m)
      ((-(m:ℝ)-r^(n-m):ℝ):ℂ)) (𝓝[>] 0) (𝓝 l) := by
    have hnlim : Tendsto (fun r : ℝ => -(r^(n-m))) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using hp.neg
    simpa only [sub_eq_add_neg] using! hlim.comp hnlim
  apply (hnorm.add_const ((Real.pi:ℂ)*Complex.I/((n-m:ℕ):ℂ)) |>.cexp).congr'
  filter_upwards [hp.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),self_mem_nhdsWithin]
    with r hr1 hr0
  change 0<r at hr0
  have hrpow : 0<r^(n-m) := pow_pos hr0 _
  have hreg : IsRegularRootParameter n ((-(m:ℝ)-r^(n-m):ℝ):ℂ) := by
    apply regular_parameter_of_mem_rootRegularStrip n (m+1)
    simp only [rootRegularStrip,mem_ofPred_eq,Complex.ofReal_re,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith,by linarith⟩
  have hne : -(m:ℝ)-r^(n-m)+(m:ℝ)≠0 := by linarith
  have heq := upper_normalizedCrossingLog_eq (by omega) hF hL hFr he hreg hne
  have hdelta : -(m:ℝ)-r^(n-m)+(m:ℝ)=-(r^(n-m)) := by ring
  rw [hdelta,Complex.ofReal_neg,Complex.ofReal_pow,log_neg_real_pow_div (by omega) hr0] at heq
  calc
    Complex.exp (upperRootExtension (normalizedCrossingLog L n m)
      ((-(m:ℝ)-r^(n-m):ℝ):ℂ)+(Real.pi:ℂ)*Complex.I/((n-m:ℕ):ℂ))
        = Complex.exp (upperRootExtension L ((-(m:ℝ)-r^(n-m):ℝ):ℂ)-(Real.log r:ℂ)) := by
          congr 1
          rw [heq]
          ring
    _ = upperRootExtension F ((-(m:ℝ)-r^(n-m):ℝ):ℂ)/(r:ℂ) := by
      rw [Complex.exp_sub,exp_upper_root_log_boundary (by omega) hF hL hFr he hreg,
        ←Complex.ofReal_exp,Real.exp_log hr0]

/-- The zero-cluster branch whose left limiting carried angle is `2π`
is the positive real branch on the entire interval to the left. -/
theorem positive_left_interval_of_crossing_angle_endpoint {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {l : ℂ} (hl : Tendsto (normalizedCrossingLog L n m)
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 l))
    (hangle : l.im+Real.pi/((n-m:ℕ):ℝ)=2*Real.pi) :
    ∀ t : ℝ, t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) →
      (upperRootExtension F t).im=0 ∧ 0<(upperRootExtension F t).re := by
  have hn : 0<n := by omega
  have hN : n-m≠0 := by omega
  let f : ℝ → ℂ := fun r => upperRootExtension F ((-(m:ℝ)-r^(n-m):ℝ):ℂ)/(r:ℂ)
  let a : ℂ := Complex.exp (l+(Real.pi:ℂ)*Complex.I/((n-m:ℕ):ℂ))
  have hf : Tendsto f (𝓝[>] 0) (𝓝 a) := tendsto_rescaled_upper_root_left hm hF hL hFr he hl
  have ha : a.im=0 ∧ 0<a.re := by
    apply exp_positive_of_im_eq_endpoint
    right
    simpa only [Complex.add_im,←Complex.ofReal_natCast,Complex.div_ofReal_im,
      Complex.mul_I_im,Complex.ofReal_re] using hangle
  have hroot : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      (H n (-(r:ℂ)^(n-m)-(m:ℂ))).IsRoot ((r:ℂ)*f r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (show 0<r from hr).ne'
    have hpar : -(r:ℂ)^(n-m)-(m:ℂ)=((-(m:ℝ)-r^(n-m):ℝ):ℂ) := by push_cast; ring
    rw [hpar]
    dsimp [f]
    rw [mul_div_cancel₀ _ hr0]
    have hclosed : ((-(m:ℝ)-r^(n-m):ℝ):ℂ)∈rootClosedUpperHalfPlane := by
      change 0≤((( -(m:ℝ)-r^(n-m):ℝ):ℂ)).im
      simp only [Complex.ofReal_im,le_refl]
    exact (continuousOn_upperRootExtension hn hF hFr).2.2 _ hclosed
  have hpositive := positive_rescaled_root_near_left_crossing hm hf ha.1 ha.2 hroot
  have hp : Tendsto (fun r : ℝ => r^(n-m)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow hN,id_eq] using! ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 (0:ℝ)) (𝓝 0)).pow (n-m)).mono_left nhdsWithin_le_nhds
  have hex : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), (f r).im=0 ∧ 0<(f r).re ∧ 0<r ∧ r^(n-m)<1 := by
    filter_upwards [hpositive,self_mem_nhdsWithin,hp.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with r hr hr0 hr1
    exact ⟨hr.1,hr.2,hr0,hr1⟩
  obtain ⟨r,hrim,hrpos,hr0,hr1⟩ := hex.exists
  have hbase : -(m:ℝ)-r^(n-m)∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) :=
    ⟨by linarith,by linarith [pow_pos hr0 (n-m)]⟩
  have hbaseeq : upperRootExtension F ((-(m:ℝ)-r^(n-m):ℝ):ℂ)=(r:ℂ)*f r := by
    dsimp [f]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')]
  have hbaseim : (upperRootExtension F ((-(m:ℝ)-r^(n-m):ℝ):ℂ)).im=0 := by
    rw [hbaseeq,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,hrim]
    ring
  have hbasepos : 0<(upperRootExtension F ((-(m:ℝ)-r^(n-m):ℝ):ℂ)).re := by
    rw [hbaseeq,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
    exact mul_pos hr0 hrpos
  apply continuousOn_real_root_branch_positive hn isPreconnected_Ioo _
    (continuous_upper_root_boundary hn hF hFr).continuousOn _ hbase hbaseim hbasepos
  · intro t ht
    apply regular_parameter_of_mem_rootRegularStrip n (m+1)
    simp only [rootRegularStrip,mem_ofPred_eq,Complex.ofReal_re,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro t ht
    exact (continuousOn_upperRootExtension hn hF hFr).2.2 _ (by simp [rootClosedUpperHalfPlane])

end Laguerre
