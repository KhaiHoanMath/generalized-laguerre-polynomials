import Laguerre.RootRepSingular
import Laguerre.NegativeIntervalExact

/-!
# Complete local root families at singular Laguerre fibers

The ramified germs resolving the zero cluster, together with the analytic
residual germs, account for every actual root near each negative integral
parameter. The local family has the full polynomial degree and stays
pairwise distinct away from the ramification point.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter Set Asymptotics
open scoped Topology

/-- All nonzero residual roots at an integral negative fiber have analytic
germs in the shifted parameter, including when the zero root is multiple. -/
theorem exists_residual_analytic_germs (n m : ℕ) (hm : m ≤ n) :
    ∃ r : Fin m → ℂ, Function.Injective r ∧ ∀ i, r i ≠ 0 ∧
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = r i ∧
        ∀ᶠ δ : ℂ in 𝓝 0, (H n (δ-(m:ℂ))).IsRoot (g δ) := by
  obtain ⟨r,hrinj,hr⟩ := negative_fiber_residual_enumeration n m hm
  refine ⟨r,hrinj,?_⟩
  intro i
  have hz0 : r i ≠ 0 := by
    intro hz
    have hp := (hr i).2.2
    simp [hz] at hp
  have hz : (H n (-(m:ℂ))).IsRoot (r i) := by
    rw [Polynomial.IsRoot.def, H_negative_fiber n m hm, eval_mul]
    simp only [(hr i).1.eq_zero, mul_zero]
  obtain ⟨f,hfa,hf0,hfr,_⟩ := analytic_root_branch_of_simple hz
    (derivative_ne_zero_at_nonzero_root n (-(m:ℂ)) hz0 hz)
  refine ⟨hz0,fun δ => f (δ-(m:ℂ)),?_,?_,?_⟩
  · exact hfa.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
  · simpa using hf0
  · have ht : Tendsto (fun δ : ℂ => δ-(m:ℂ)) (𝓝 0) (𝓝 (-(m:ℂ))) := by
      simpa only [Pi.sub_apply, id_eq, zero_sub] using!
        (continuous_id.sub continuous_const).tendsto (0:ℂ)
    exact ht.eventually hfr

/-- The limiting roots of a singular crossing are distinct and have the
exact power prescribed by the crossing constant. -/
theorem crossing_root_enumeration {n m : ℕ} (hm : m < n) :
    ∃ w : Fin (n-m) → ℂ, Function.Injective w ∧
      ∀ i, (w i)^(n-m) = -(crossingConstant n m:ℂ) := by
  classical
  let P := crossingScaling n m 0
  obtain ⟨hnd,hcard⟩ := crossingScaling_zero_roots hm
  have hP : P ≠ 0 := by
    intro he
    have hd := congrArg Polynomial.natDegree he
    simp only [P,crossingScaling_zero_natDegree hm,natDegree_zero] at hd
    omega
  let S := P.roots.toFinset
  have hS : Fintype.card S = n-m := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_of_nodup hnd).trans hcard
  let e : S ≃ Fin (n-m) := Fintype.equivFinOfCardEq hS
  refine ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective, ?_⟩
  intro i
  apply (crossingScaling_zero_isRoot_iff hm _).mp
  exact (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp (e.symm i).property)

/-- A finite family of continuous germs with distinct initial values stays
distinct on one common neighborhood. -/
theorem eventually_injective_finite_germs {ι : Type*} [Finite ι]
    (f : ι → ℂ → ℂ) (hf : ∀ i, ContinuousAt (f i) 0)
    (hzero : Function.Injective (fun i => f i 0)) :
    ∀ᶠ v in 𝓝 (0:ℂ), Function.Injective (fun i => f i v) := by
  have hpair : ∀ i j, ∀ᶠ v in 𝓝 (0:ℂ), f i v = f j v → i=j := by
    intro i j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (fun _ _ => hij)
    · have hne : f i 0 ≠ f j 0 := fun h => hij (hzero h)
      filter_upwards [((hf i).ne_iff_eventually_ne (hf j)).mp hne] with v hv
      exact fun h => (hv h).elim
  exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hpair i))

/-- A degree-sized distinct family of roots contains every root. -/
theorem root_family_covers_of_card_degree {ι : Type*} [Fintype ι]
    (P : ℂ[X]) (hP : P ≠ 0) (r : ι → ℂ)
    (hr : Function.Injective r) (hroot : ∀ i, P.IsRoot (r i))
    (hcard : Fintype.card ι = P.natDegree) :
    ∀ z : ℂ, P.IsRoot z → ∃ i, r i = z := by
  classical
  let R := P.rootSet ℂ
  have hmem (i : ι) : r i ∈ R := by
    apply (Polynomial.mem_rootSet_of_ne hP).mpr
    simpa using (hroot i).eq_zero
  let φ : ι → R := fun i => ⟨r i,hmem i⟩
  have hinj : Function.Injective φ := fun _ _ he => hr (congrArg Subtype.val he)
  have hle : Fintype.card R ≤ P.natDegree := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      P.ncard_rootSet_le ℂ
  have hge := Fintype.card_le_of_injective φ hinj
  have hEq : Fintype.card ι = Fintype.card R := by omega
  have hsurj := ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj,hEq⟩).2
  intro z hz
  have hzmem : z ∈ R := by
    apply (Polynomial.mem_rootSet_of_ne hP).mpr
    simpa using hz.eq_zero
  obtain ⟨i,hi⟩ := hsurj ⟨z,hzmem⟩
  exact ⟨i,congrArg Subtype.val hi⟩

/-- All roots near a singular fiber are either in its ramified zero cluster
or on one of its nonzero analytic residual branches. The assertion covers
every sufficiently small nonzero complex ramified coordinate. -/
theorem exists_complete_singular_root_family {n m : ℕ} (hm : m < n) :
    ∃ w : Fin (n-m) → ℂ, ∃ f : Fin (n-m) → ℂ → ℂ,
      ∃ g : Fin m → ℂ → ℂ, ∃ ε : ℝ, 0 < ε ∧ Function.Injective w ∧
      (∀ i, AnalyticAt ℂ (f i) 0 ∧ f i 0 = w i ∧
        (w i)^(n-m) = -(crossingConstant n m:ℂ)) ∧
      (∀ j, AnalyticAt ℂ (g j) 0 ∧ g j 0 ≠ 0) ∧
      ∀ ρ : ℂ, ‖ρ‖ < ε →
        (∀ i, ContinuousAt (f i) ρ) ∧
        (ρ ≠ 0 → ∀ z : ℂ,
          (H n (ρ^(n-m)-(m:ℂ))).IsRoot z ↔
            (∃ i, z = ρ*f i ρ) ∨ (∃ j, z = g j ρ)) := by
  classical
  have hN : n-m ≠ 0 := by omega
  obtain ⟨w,hw,hwpow⟩ := crossing_root_enumeration hm
  choose f hf hf0 hw0 hfr hfu using fun i =>
    exists_analytic_singular_root_germ hm
      ((crossingScaling_zero_isRoot_iff hm (w i)).mpr (hwpow i))
  obtain ⟨r,hr,hres⟩ := exists_residual_analytic_germs n m hm.le
  choose hr0 b hb hb0 hbr using hres
  let g : Fin m → ℂ → ℂ := fun j ρ => b j (ρ^(n-m))
  have hg (j : Fin m) : AnalyticAt ℂ (g j) 0 :=
    (hb j).comp_of_eq (analyticAt_id.pow (n-m)) (by simp [hN])
  have hg0 (j : Fin m) : g j 0 = r j := by simp [g,hN,hb0]
  have hgzero (j : Fin m) : g j 0 ≠ 0 := by rw [hg0]; exact hr0 j
  have hgr (j : Fin m) :
      ∀ᶠ ρ in 𝓝 (0:ℂ), (H n (ρ^(n-m)-(m:ℂ))).IsRoot (g j ρ) := by
    have ht : Tendsto (fun ρ : ℂ => ρ^(n-m)) (𝓝 0) (𝓝 0) := by
      simpa [hN] using (continuous_pow (n-m)).tendsto (0:ℂ)
    exact ht.eventually (hbr j)
  have hfinj : ∀ᶠ ρ in 𝓝 (0:ℂ), Function.Injective (fun i => f i ρ) :=
    eventually_injective_finite_germs f (fun i => (hf i).continuousAt) (by
      intro i j he
      apply hw
      simpa only [hf0] using he)
  have hginj : ∀ᶠ ρ in 𝓝 (0:ℂ), Function.Injective (fun j => g j ρ) :=
    eventually_injective_finite_germs g (fun j => (hg j).continuousAt) (by
      intro i j he
      apply hr
      simpa only [hg0] using he)
  have hcross : ∀ᶠ ρ in 𝓝 (0:ℂ), ∀ i j, ρ*f i ρ ≠ g j ρ := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    apply ((continuousAt_id.mul (hf i).continuousAt).ne_iff_eventually_ne
      (hg j).continuousAt).mp
    simpa using (hgzero j).symm
  have hnear : ∀ᶠ ρ in 𝓝 (0:ℂ),
      (∀ i, ContinuousAt (f i) ρ) ∧
      (∀ i, (H n (ρ^(n-m)-(m:ℂ))).IsRoot (ρ*f i ρ)) ∧
      (∀ j, (H n (ρ^(n-m)-(m:ℂ))).IsRoot (g j ρ)) ∧
      Function.Injective (fun i => f i ρ) ∧
      Function.Injective (fun j => g j ρ) ∧
      ∀ i j, ρ*f i ρ ≠ g j ρ := by
    filter_upwards [Filter.eventually_all.mpr (fun i => (hf i).eventually_continuousAt),
      Filter.eventually_all.mpr hfr,Filter.eventually_all.mpr hgr,hfinj,hginj,hcross]
      with ρ hfc hfr hgr hfi hgi hc
    exact ⟨hfc,hfr,hgr,hfi,hgi,hc⟩
  obtain ⟨ε,hε,hεnear⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨w,f,g,ε,hε,hw,fun i => ⟨hf i,hf0 i,hwpow i⟩,
    fun j => ⟨hg j,hgzero j⟩,?_⟩
  intro ρ hρ
  obtain ⟨hfc,hfr,hgr,hfi,hgi,hc⟩ := hεnear (by simpa using hρ)
  refine ⟨hfc,fun hρ0 z => ?_⟩
  constructor
  · intro hz
    let r : Fin (n-m) ⊕ Fin m → ℂ := Sum.elim (fun i => ρ*f i ρ) (fun j => g j ρ)
    have hri : Function.Injective r := by
      rintro (i|j) (i'|j') he
      · apply congrArg Sum.inl
        exact hfi (mul_left_cancel₀ hρ0 he)
      · exact (hc i j' he).elim
      · exact (hc i' j he.symm).elim
      · exact congrArg Sum.inr (hgi he)
    have hrr (i : Fin (n-m) ⊕ Fin m) :
        (H n (ρ^(n-m)-(m:ℂ))).IsRoot (r i) := by
      cases i with
      | inl i => exact hfr i
      | inr j => exact hgr j
    obtain ⟨i,hi⟩ := root_family_covers_of_card_degree
      (H n (ρ^(n-m)-(m:ℂ))) (monic_H _ _).ne_zero r hri hrr
      (by simp only [Fintype.card_sum,Fintype.card_fin,natDegree_H]; omega) z hz
    cases i with
    | inl i => exact Or.inl ⟨i,hi.symm⟩
    | inr j => exact Or.inr ⟨j,hi.symm⟩
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact hfr i
    · exact hgr j


/-- Principal ramified coordinate above an upper-half-plane parameter. -/
def crossingRootScale (N : ℕ) (δ : ℂ) : ℂ := δ ^ ((N:ℂ)⁻¹)

theorem crossingRootScale_pow {N : ℕ} (hN : N ≠ 0) (δ : ℂ) :
    (crossingRootScale N δ)^N = δ :=
  Complex.cpow_nat_inv_pow δ hN

theorem tendsto_crossingRootScale_zero {N : ℕ} (hN : 0 < N) :
    Tendsto (crossingRootScale N) (𝓝 (0:ℂ)) (𝓝 0) := by
  have hNC : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpos : 0 < ((N:ℂ)⁻¹).re := by
    rw [Complex.inv_re,Complex.natCast_re]
    exact div_pos (by exact_mod_cast hN) (Complex.normSq_pos.mpr hNC)
  have hc := Complex.continuousAt_cpow_const_of_re_pos
    (z := (0:ℂ)) (w := (N:ℂ)⁻¹) (Or.inl (by simp)) hpos
  change Tendsto (fun δ : ℂ => δ ^ ((N:ℂ)⁻¹)) (𝓝 0) (𝓝 0)
  simpa only [Complex.zero_cpow (inv_ne_zero hNC)] using hc.tendsto

/-- An actual upper-half-plane root branch tending to zero at a singular
fiber matches one fixed ramified analytic germ. The principal root
`ρ=δ^(1/(n-m))` parametrizes the upper sector, so this identifies the
branch uniformly over all sufficiently small upper-half-plane `δ`. -/
theorem exists_actual_singular_root_matching {n m : ℕ} (hm : m < n)
    {F : ℂ → ℂ}
    (hF : ContinuousOn F {s : ℂ | 0 < s.im})
    (hFr : ∀ s : ℂ, 0 < s.im → (H n s).IsRoot (F s))
    (hFzero : Tendsto F (𝓝[{s : ℂ | 0 < s.im}] (-(m:ℂ))) (𝓝 0)) :
    ∃ w : ℂ, ∃ f : ℂ → ℂ, ∃ η : ℝ, 0 < η ∧
      AnalyticAt ℂ f 0 ∧ f 0 = w ∧
      w^(n-m) = -(crossingConstant n m:ℂ) ∧
      ∀ δ : ℂ, 0 < δ.im → ‖δ‖ < η →
        F (δ-(m:ℂ)) =
          crossingRootScale (n-m) δ * f (crossingRootScale (n-m) δ) := by
  classical
  have hn : 0 < n := by omega
  have hN : 0 < n-m := by omega
  let upper : Set ℂ := {s : ℂ | 0 < s.im}
  let ρ : ℂ → ℂ := crossingRootScale (n-m)
  have hρpow (δ : ℂ) : (ρ δ)^(n-m)=δ := crossingRootScale_pow hN.ne' δ
  have hρt : Tendsto ρ (𝓝 (0:ℂ)) (𝓝 0) := tendsto_crossingRootScale_zero hN
  have hshift : Tendsto (fun δ : ℂ => δ-(m:ℂ))
      (𝓝[upper] 0) (𝓝[upper] (-(m:ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun δ : ℂ => δ-(m:ℂ)) (𝓝 0) (𝓝 (-(m:ℂ))) := by
        simpa only [Pi.sub_apply,id_eq,zero_sub] using!
          (continuous_id.sub (continuous_const : Continuous (fun _ : ℂ => (m:ℂ)))).tendsto (0:ℂ)
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simpa only [upper,mem_ofPred_eq,sub_im,natCast_im,sub_zero] using hδ
  have hFt : Tendsto (fun δ : ℂ => F (δ-(m:ℂ))) (𝓝[upper] 0) (𝓝 0) :=
    hFzero.comp hshift
  obtain ⟨w,f,g,ε,hε,hw,hf,hg,hfamily⟩ := exists_complete_singular_root_family hm
  have hres : ∀ᶠ δ in 𝓝[upper] (0:ℂ), ∀ j, F (δ-(m:ℂ)) ≠ g j (ρ δ) := by
    apply Filter.eventually_all.mpr
    intro j
    have hgt : Tendsto (fun δ => g j (ρ δ)) (𝓝[upper] (0:ℂ)) (𝓝 (g j 0)) :=
      (hg j).1.continuousAt.tendsto.comp (hρt.mono_left nhdsWithin_le_nhds)
    have hdiff := (hFt.sub hgt).eventually_ne
      (show (0:ℂ)-g j 0 ≠ 0 by simpa only [zero_sub,neg_ne_zero] using (hg j).2)
    simpa only [sub_ne_zero] using hdiff
  have hsmall : ∀ᶠ δ in 𝓝 (0:ℂ), ‖ρ δ‖ < ε := by
    have ht := hρt.eventually (Metric.ball_mem_nhds (0:ℂ) hε)
    simpa only [Metric.mem_ball,dist_zero_right] using ht
  have hnear : ∀ᶠ δ in 𝓝 (0:ℂ), δ ∈ upper →
      ‖ρ δ‖ < ε ∧ ∀ j, F (δ-(m:ℂ)) ≠ g j (ρ δ) :=
    eventually_nhdsWithin_iff.mp
      ((hsmall.filter_mono nhdsWithin_le_nhds).and hres)
  obtain ⟨η,hη,hηnear⟩ := Metric.eventually_nhds_iff.mp hnear
  let U : Set ℂ := upper ∩ Metric.ball 0 η
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball (0:ℂ) η)).isPreconnected
  have hUsmall (δ : ℂ) (hδ : δ ∈ U) : ‖ρ δ‖ < ε :=
    (hηnear hδ.2 hδ.1).1
  have hUnores (δ : ℂ) (hδ : δ ∈ U) (j : Fin m) :
      F (δ-(m:ℂ)) ≠ g j (ρ δ) := (hηnear hδ.2 hδ.1).2 j
  have hρ0 (δ : ℂ) (hδ : δ ∈ U) : ρ δ ≠ 0 := by
    intro he
    have hd : δ=0 := by rw [← hρpow δ,he,zero_pow hN.ne']
    have hh : 0 < δ.im := hδ.1
    simp [hd] at hh
  have hp : ContinuousOn (fun δ : ℂ => δ-(m:ℂ)) U :=
    (continuous_id.sub continuous_const).continuousOn
  have hpupper (δ : ℂ) (hδ : δ ∈ U) : δ-(m:ℂ) ∈ upper := by
    simpa only [upper,mem_ofPred_eq,sub_im,natCast_im,sub_zero] using hδ.1
  have hFc : ContinuousOn (fun δ : ℂ => F (δ-(m:ℂ))) U :=
    hF.comp hp hpupper
  have hρc : ContinuousOn ρ U := by
    intro δ hδ
    exact (continuousAt_cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inr hδ.1.ne'))).continuousWithinAt
  have hbranchc (i : Fin (n-m)) :
      ContinuousOn (fun δ => ρ δ * f i (ρ δ)) U := by
    apply hρc.mul
    intro δ hδ
    exact ((hfamily (ρ δ) (hUsmall δ hδ)).1 i).comp_continuousWithinAt (hρc δ hδ)
  have hbranchr (i : Fin (n-m)) (δ : ℂ) (hδ : δ ∈ U) :
      (H n (δ-(m:ℂ))).IsRoot (ρ δ*f i (ρ δ)) := by
    have hh := ((hfamily (ρ δ) (hUsmall δ hδ)).2 (hρ0 δ hδ)
      (ρ δ*f i (ρ δ))).mpr (Or.inl ⟨i,rfl⟩)
    rwa [hρpow] at hh
  have hFroot (δ : ℂ) (hδ : δ ∈ U) :
      (H n (δ-(m:ℂ))).IsRoot (F (δ-(m:ℂ))) :=
    hFr _ (hpupper δ hδ)
  let δ₀ : ℂ := (η/2:ℝ)*Complex.I
  have hδ₀ : δ₀ ∈ U := by
    constructor
    · change 0 < δ₀.im
      simp only [δ₀,mul_im,ofReal_re,I_im,mul_one,ofReal_im,zero_mul,add_zero]
      positivity
    · simp only [δ₀,Metric.mem_ball,dist_zero_right,norm_mul,norm_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < η/2)]
      linarith
  have hbaseRoot : (H n ((ρ δ₀)^(n-m)-(m:ℂ))).IsRoot (F (δ₀-(m:ℂ))) := by
    simpa only [hρpow] using hFroot δ₀ hδ₀
  obtain hbase | hresbase :=
    ((hfamily (ρ δ₀) (hUsmall δ₀ hδ₀)).2 (hρ0 δ₀ hδ₀)
      (F (δ₀-(m:ℂ)))).mp hbaseRoot
  · obtain ⟨i,hi⟩ := hbase
    let _ := Subtype.preconnectedSpace hUc
    have he := continuous_root_branch_unique (A := U) hn
      (continuousOn_iff_continuous_domRestrict.mp hp)
      (fun δ => isRegularRootParameter_of_im_ne_zero n (hpupper δ.val δ.property).ne')
      (continuousOn_iff_continuous_domRestrict.mp hFc)
      (continuousOn_iff_continuous_domRestrict.mp (hbranchc i))
      (fun δ => hFroot δ.val δ.property)
      (fun δ => hbranchr i δ.val δ.property)
      ⟨δ₀,hδ₀⟩ hi
    refine ⟨w i,f i,η,hη,(hf i).1,(hf i).2.1,(hf i).2.2,?_⟩
    intro δ hδ hnorm
    exact congr_fun he ⟨δ,hδ,by simpa only [Metric.mem_ball,dist_zero_right] using hnorm⟩
  · obtain ⟨j,hj⟩ := hresbase
    exact (hUnores δ₀ hδ₀ j hj).elim


/-- Every actual root vanishing at the singular fiber has the precise
normalized crossing limit, uniformly from the upper parameter half-plane. -/
theorem exists_actual_singular_root_asymptotics {n m : ℕ} (hm : m < n)
    {F : ℂ → ℂ}
    (hF : ContinuousOn F {s : ℂ | 0 < s.im})
    (hFr : ∀ s : ℂ, 0 < s.im → (H n s).IsRoot (F s))
    (hFzero : Tendsto F (𝓝[{s : ℂ | 0 < s.im}] (-(m:ℂ))) (𝓝 0)) :
    ∃ w : ℂ, w^(n-m) = -(crossingConstant n m:ℂ) ∧
      Tendsto (fun δ : ℂ => F (δ-(m:ℂ)) / crossingRootScale (n-m) δ)
        (𝓝[{δ : ℂ | 0 < δ.im}] 0) (𝓝 w) := by
  obtain ⟨w,f,η,hη,hf,hf0,hw,hmatch⟩ :=
    exists_actual_singular_root_matching hm hF hFr hFzero
  refine ⟨w,hw,?_⟩
  have hN : 0 < n-m := by omega
  have ht : Tendsto (fun δ => f (crossingRootScale (n-m) δ))
      (𝓝[{δ : ℂ | 0 < δ.im}] (0:ℂ)) (𝓝 w) := by
    rw [← hf0]
    exact hf.continuousAt.tendsto.comp
      ((tendsto_crossingRootScale_zero hN).mono_left nhdsWithin_le_nhds)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ δ : ℂ in 𝓝 0, δ ∈ Metric.ball 0 η from
      Metric.ball_mem_nhds (0:ℂ) hη).filter_mono nhdsWithin_le_nhds]
      with δ hδ hnorm
  have hδ0 : δ ≠ 0 := by
    intro he
    have hh : 0 < δ.im := hδ
    simp [he] at hh
  have hρ0 : crossingRootScale (n-m) δ ≠ 0 := by
    intro he
    exact hδ0 (by rw [← crossingRootScale_pow hN.ne' δ,he,zero_pow hN.ne'])
  rw [hmatch δ hδ (by simpa only [Metric.mem_ball,dist_zero_right] using hnorm)]
  simp [hρ0]

end Laguerre
