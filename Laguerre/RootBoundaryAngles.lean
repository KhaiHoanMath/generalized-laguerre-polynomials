import Laguerre.RootBoundaryLogCrossing
import Laguerre.RootBoundaryStrip

/-!
# The exact boundary-angle jump at a zero-cluster crossing

The singular logarithmic expansion is transported to the real boundary.
For each prescribed branch tending to zero at `-m`, the right and left
limits of its carried logarithm differ by exactly `π/(n-m)` in imaginary
part. This is the local crossing law needed for ordered boundary labels.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- The carried logarithm has a finite limit at every regular real
parameter, with no principal-log normalization imposed. -/
theorem exists_regular_upper_root_log_limit {n : ℕ} (hn : 0<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {t : ℝ} (ht : IsRegularRootParameter n (t:ℂ)) :
    ∃ l : ℂ, Tendsto L (𝓝[rootUpperHalfPlane] (t:ℂ)) (𝓝 l) := by
  obtain ⟨ε,hε,f,M,hf,hM,hr,heq,hLeq⟩ :=
    exists_regular_boundary_root_log_extension hn hF hL hFr he ht
  refine ⟨M t,?_⟩
  apply ((hM _ (Metric.mem_ball_self hε)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [(show ∀ᶠ s in 𝓝 (t:ℂ), s∈Metric.ball (t:ℂ) ε from
    Metric.ball_mem_nhds _ hε).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with s hb hs
  exact (hLeq ⟨hb,hs⟩).symm

/-- The principal logarithm of a shifted parameter has its usual upper
boundary value at every nonzero real shifted parameter. -/
theorem tendsto_log_shift_upper {t r : ℝ} (htr : t+r≠0) :
    Tendsto (fun s : ℂ => Complex.log (s+(r:ℂ)))
      (𝓝[rootUpperHalfPlane] (t:ℂ)) (𝓝 (Complex.log ((t+r:ℝ):ℂ))) := by
  have ht : Tendsto (fun s : ℂ => s+(r:ℂ))
      (𝓝[rootUpperHalfPlane] (t:ℂ)) (𝓝[rootClosedUpperHalfPlane] ((t+r:ℝ):ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_add] using!
        (continuousAt_id.add_const (r:ℂ)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0≤(s+(r:ℂ)).im
      simpa using hs.le
  rcases lt_or_gt_of_ne htr with hneg | hpos
  · exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero (by simpa using hneg)
      (by simp)).tendsto.comp ht
  · exact (continuousAt_clog (Complex.ofReal_mem_slitPlane.mpr hpos)).tendsto.comp
      (ht.mono_right nhdsWithin_le_nhds)

/-- Boundary limits give a continuous extension on any desired part of
the closed upper half-plane. -/
theorem continuousOn_upperExtension_of_real_limits {u : ℂ → ℂ} {U : Set ℂ}
    (hu : ContinuousOn u rootUpperHalfPlane)
    (hl : ∀ t : ℝ, (t:ℂ)∈U →
      ∃ l : ℂ, Tendsto u (𝓝[rootUpperHalfPlane] (t:ℂ)) (𝓝 l)) :
    ContinuousOn (upperRootExtension u) (rootClosedUpperHalfPlane∩U) := by
  apply continuousOn_extendFrom
  · intro s hs
    rw [closure_rootUpperHalfPlane]
    exact hs.1
  · intro s hs
    by_cases hpos : 0<s.im
    · exact ⟨u s,hu s hpos⟩
    · have him : s.im=0 := le_antisymm (le_of_not_gt hpos) hs.1
      have heq : s=(s.re:ℂ) := Complex.ext rfl him
      rw [heq]
      exact hl s.re (by simpa only [←heq] using hs.2)

/-- The strip containing one singular fiber and its two neighboring
regular intervals. -/
def rootCrossingStrip (m : ℕ) : Set ℂ :=
  {s | -(m:ℝ)-1<s.re ∧ s.re<1-(m:ℝ)}

/-- Remove the singular logarithmic leading term from the carried log. -/
def normalizedCrossingLog (L : ℂ → ℂ) (n m : ℕ) (s : ℂ) : ℂ :=
  L s-Complex.log (s+(m:ℂ))/((n-m:ℕ):ℂ)

/-- The normalized logarithm extends continuously through the singular
point and the adjacent real intervals. -/
theorem continuousOn_normalizedCrossingLog_extension {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {l : ℂ} (hl : Tendsto (normalizedCrossingLog L n m)
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 l)) :
    ContinuousOn (upperRootExtension (normalizedCrossingLog L n m))
      (rootClosedUpperHalfPlane∩rootCrossingStrip m) := by
  apply continuousOn_upperExtension_of_real_limits
  · exact hL.sub (((continuousOn_id.add continuousOn_const).clog
      (fun s hs => Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hs.ne')))).div_const _)
  · intro t ht
    by_cases heq : t=-(m:ℝ)
    · subst t
      exact ⟨l,by simpa using hl⟩
    · have hreg : IsRegularRootParameter n (t:ℂ) := by
        rcases lt_or_gt_of_ne heq with hleft | hright
        · apply regular_parameter_of_mem_rootRegularStrip n (m+1)
          simp only [rootRegularStrip,mem_ofPred_eq,Complex.ofReal_re,Nat.cast_add,Nat.cast_one]
          constructor <;> dsimp [rootCrossingStrip] at ht <;> linarith [ht.1,ht.2]
        · apply regular_parameter_of_mem_rootRegularStrip n m
          exact ⟨hright,ht.2⟩
      obtain ⟨v,hv⟩ := exists_regular_upper_root_log_limit (by omega) hF hL hFr he hreg
      have hne : t+(m:ℝ)≠0 := by simpa [eq_neg_iff_add_eq_zero] using heq
      exact ⟨v-Complex.log ((t+(m:ℝ):ℝ):ℂ)/((n-m:ℕ):ℂ), by
        simpa [normalizedCrossingLog] using! hv.sub ((tendsto_log_shift_upper hne).div_const ((n-m:ℕ):ℂ))⟩

/-- At regular real parameters the normalized boundary value is the
boundary logarithm minus the upper principal-log leading term. -/
theorem upper_normalizedCrossingLog_eq {n m : ℕ} (hn : 0<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {t : ℝ} (ht : IsRegularRootParameter n (t:ℂ)) (hne : t+(m:ℝ)≠0) :
    upperRootExtension (normalizedCrossingLog L n m) t=
      upperRootExtension L t-Complex.log ((t+(m:ℝ):ℝ):ℂ)/((n-m:ℕ):ℂ) := by
  have hLt : Tendsto L (𝓝[rootUpperHalfPlane] (t:ℂ)) (𝓝 (upperRootExtension L t)) :=
    tendsto_extendFrom (exists_regular_upper_root_log_limit hn hF hL hFr he ht)
  have hc : (t:ℂ)∈closure rootUpperHalfPlane := by
    rw [closure_rootUpperHalfPlane]
    simp [rootClosedUpperHalfPlane]
  apply extendFrom_eq hc
  simpa [normalizedCrossingLog] using! hLt.sub ((tendsto_log_shift_upper hne).div_const ((n-m:ℕ):ℂ))

/-- The normalized logarithm has the same limit along the actual real
boundary as along the open upper half-plane. -/
theorem tendsto_normalizedCrossingLog_real_boundary {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {l : ℂ} (hl : Tendsto (normalizedCrossingLog L n m)
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 l)) :
    Tendsto (fun t : ℝ => upperRootExtension (normalizedCrossingLog L n m)
      ((-(m:ℝ)+t:ℝ):ℂ)) (𝓝 0) (𝓝 l) := by
  let B := rootClosedUpperHalfPlane∩rootCrossingStrip m
  have hc := continuousOn_normalizedCrossingLog_extension hm hF hL hFr he hl
  have hmem : -(m:ℂ)∈B := by norm_num [B,rootClosedUpperHalfPlane,rootCrossingStrip]
  have hval : upperRootExtension (normalizedCrossingLog L n m) (-(m:ℂ))=l := by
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

/-- A specified normalized logarithmic limit gives both boundary-angle
limits, with their exact positive angular increment. -/
theorem singular_boundary_angle_limits_of_normalized_limit {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    {l : ℂ} (hl : Tendsto (normalizedCrossingLog L n m)
      (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 l)) :
    Tendsto (fun t : ℝ => (upperRootExtension L ((-(m:ℝ)+t:ℝ):ℂ)).im)
      (𝓝[>] 0) (𝓝 l.im) ∧
    Tendsto (fun t : ℝ => (upperRootExtension L ((-(m:ℝ)+t:ℝ):ℂ)).im)
      (𝓝[<] 0) (𝓝 (l.im+Real.pi/((n-m:ℕ):ℝ))) := by
  have hlim := tendsto_normalizedCrossingLog_real_boundary hm hF hL hFr he hl
  refine ⟨?_,?_⟩
  · apply (Complex.continuous_im.tendsto l |>.comp hlim |>.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [(show ∀ᶠ t : ℝ in 𝓝 0, t<1 from Iio_mem_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht1 ht0
    change 0<t at ht0
    have hreg : IsRegularRootParameter n ((-(m:ℝ)+t:ℝ):ℂ) := by
      apply regular_parameter_of_mem_rootRegularStrip n m
      change -(m:ℝ)< -(m:ℝ)+t ∧ -(m:ℝ)+t<1-(m:ℝ)
      exact ⟨by linarith,by linarith⟩
    have hne : (-(m:ℝ)+t)+(m:ℝ)≠0 := by linarith
    have hrepr := congrArg Complex.im (upper_normalizedCrossingLog_eq (by omega)
      hF hL hFr he hreg hne)
    have hadd : (-(m:ℝ)+t)+(m:ℝ)=t := by ring
    rw [hadd] at hrepr
    simp only [Complex.sub_im,←Complex.ofReal_natCast,Complex.div_ofReal_im,
      Complex.log_im,Complex.arg_ofReal_of_nonneg ht0.le,zero_div,sub_zero] at hrepr
    exact hrepr
  · apply ((Complex.continuous_im.tendsto l |>.comp hlim).add_const
      (Real.pi/((n-m:ℕ):ℝ)) |>.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [(show ∀ᶠ t : ℝ in 𝓝 0, (-1:ℝ)<t from Ioi_mem_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with t htm ht0
    change t<0 at ht0
    have hreg : IsRegularRootParameter n ((-(m:ℝ)+t:ℝ):ℂ) := by
      apply regular_parameter_of_mem_rootRegularStrip n (m+1)
      simp only [rootRegularStrip,mem_ofPred_eq,Complex.ofReal_re,Nat.cast_add,Nat.cast_one]
      exact ⟨by linarith,by linarith⟩
    have hne : (-(m:ℝ)+t)+(m:ℝ)≠0 := by linarith
    have hrepr := congrArg Complex.im (upper_normalizedCrossingLog_eq (by omega)
      hF hL hFr he hreg hne)
    have hadd : (-(m:ℝ)+t)+(m:ℝ)=t := by ring
    rw [hadd] at hrepr
    simp only [Complex.sub_im,←Complex.ofReal_natCast,Complex.div_ofReal_im,
      Complex.log_im,Complex.arg_ofReal_of_neg ht0] at hrepr
    dsimp only [Function.comp_apply]
    linarith

/-- The carried boundary angle gains precisely `π/(n-m)` from the right
side to the left side of a singular parameter where its root tends to
zero. The limiting exponential is an actual crossing root. -/
theorem exists_singular_boundary_angle_jump {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    (hzero : Tendsto F (𝓝[rootUpperHalfPlane] (-(m:ℂ))) (𝓝 0)) :
    ∃ l : ℂ, (Complex.exp l)^(n-m)=-(crossingConstant n m:ℂ) ∧
      Tendsto (fun t : ℝ => (upperRootExtension L ((-(m:ℝ)+t:ℝ):ℂ)).im)
        (𝓝[>] 0) (𝓝 l.im) ∧
      Tendsto (fun t : ℝ => (upperRootExtension L ((-(m:ℝ)+t:ℝ):ℂ)).im)
        (𝓝[<] 0) (𝓝 (l.im+Real.pi/((n-m:ℕ):ℝ))) := by
  obtain ⟨l,hlpow,hl⟩ := exists_singular_root_log_asymptotic hm hF hL hFr he hzero
  exact ⟨l,hlpow,singular_boundary_angle_limits_of_normalized_limit hm hF hL hFr he hl⟩

end Laguerre
