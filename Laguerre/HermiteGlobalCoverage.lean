import Laguerre.HermiteRemainder

/-!
# Completeness of the global Hermite root branches

Every actual Laguerre root at every parameter in the slit plane belongs to
a global branch arising from a Hermite root. Distinct Hermite germs give
distinct global branches by uniqueness of continuation. The degree and
separability of the two polynomial fibers then prove completeness.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Filter Set Asymptotics
open scoped Topology

/-- All Hermite roots admit a distinct enumeration of the full degree. -/
theorem hermite_root_enumeration (n : ℕ) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      ∀ i, aeval (z i) (Hermite.hermite n) = 0 := by
  classical
  let P := hermiteScaling n 0
  have hmono : P.Monic := by
    dsimp [P]
    rw [hermiteScaling_zero]
    exact (Hermite.hermite_monic_and_degree n).1.map _
  have hdeg : P.natDegree = n := by
    dsimp [P]
    rw [hermiteScaling_zero, (Hermite.hermite_monic_and_degree n).1.natDegree_map]
    exact (Hermite.hermite_monic_and_degree n).2
  have hsep : P.Separable := by
    rw [Polynomial.separable_def]
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ P P.derivative).mpr
    intro z
    by_cases hz : aeval z (Hermite.hermite n) = 0
    · right
      have hd := Hermite.derivative_hermite_ne_zero_of_aeval_eq_zero hz
      simpa [P, hermiteScaling_zero, derivative_map, ← algebraMap_int_eq,
        aeval_def] using hd
    · left
      simpa [P, hermiteScaling_zero, ← algebraMap_int_eq, aeval_def] using hz
  have hnd : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : P.roots.card = n :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans hdeg
  let S := P.roots.toFinset
  have hS : Fintype.card S = n := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_of_nodup hnd).trans hcard
  let e : S ≃ Fin n := Fintype.equivFinOfCardEq hS
  refine ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective, ?_⟩
  intro i
  have hi : (e.symm i).val ∈ P.roots :=
    Multiset.mem_toFinset.mp (e.symm i).property
  have hr := (Polynomial.mem_roots hmono.ne_zero).mp hi
  simpa only [P, IsRoot.def, hermiteScaling_zero, ← algebraMap_int_eq,
    eval_map_algebraMap] using hr

/-- Distinct Hermite germs cannot continue to the same global root branch. -/
theorem global_hermite_roots_ne_of_germ_ne {n : ℕ} (hn : 0 < n)
    {f g F G : ℂ → ℂ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hfg : f 0 ≠ g 0)
    (hF : ContinuousOn F Complex.slitPlane)
    (hG : ContinuousOn G Complex.slitPlane)
    (hFr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s))
    (hGr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (G s))
    (hFm : ∀ v ∈ hermiteRightHalfDisc ε, F ((v⁻¹)^2)=hermiteUncentered f v)
    (hGm : ∀ v ∈ hermiteRightHalfDisc η, G ((v⁻¹)^2)=hermiteUncentered g v) :
    ∀ s ∈ Complex.slitPlane, F s ≠ G s := by
  have hnear : ∀ᶠ v in 𝓝 (0:ℂ), f v ≠ g v :=
    (hf.ne_iff_eventually_ne hg).mp hfg
  obtain ⟨δ,hδ,hδnear⟩ := Metric.eventually_nhds_iff.mp hnear
  let r : ℝ := min (min ε η) δ / 2
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos (lt_min (lt_min hε hη) hδ) (by norm_num)
  have hrε : r < ε := by
    have hhalf : r < min (min ε η) δ := by
      dsimp [r]
      linarith [lt_min (lt_min hε hη) hδ]
    exact hhalf.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrη : r < η := by
    have hhalf : r < min (min ε η) δ := by
      dsimp [r]
      linarith [lt_min (lt_min hε hη) hδ]
    exact hhalf.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrδ : r < δ := by
    have hhalf : r < min (min ε η) δ := by
      dsimp [r]
      linarith [lt_min (lt_min hε hη) hδ]
    exact hhalf.trans_le (min_le_right _ _)
  have hdist : dist (r:ℂ) 0 = r := by
    simp [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hre : (r:ℂ) ∈ hermiteRightHalfDisc ε :=
    ⟨by simpa using hr, by simpa only [Metric.mem_ball, hdist] using hrε⟩
  have hrh : (r:ℂ) ∈ hermiteRightHalfDisc η :=
    ⟨by simpa using hr, by simpa only [Metric.mem_ball, hdist] using hrη⟩
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hb : (((r:ℂ)⁻¹)^2) ∈ Complex.slitPlane :=
    inv_sq_mem_slitPlane_of_re_pos (by simpa using hr)
  have hbase : F (((r:ℂ)⁻¹)^2) ≠ G (((r:ℂ)⁻¹)^2) := by
    rw [hFm _ hre,hGm _ hrh]
    intro he
    have he' : f r / (r:ℂ) = g r / (r:ℂ) := sub_left_injective he
    have he'' : f r = g r := (div_left_inj' hr0).mp he'
    exact hδnear (by rwa [hdist]) he''
  exact global_root_branches_ne hn Complex.isOpen_slitPlane isSimplyConnected_slitPlane
    (fun _ hs => isRegularRootParameter_of_mem_slitPlane n hs) hF hG hFr hGr hb hbase


/-- The global construction retains its Hermite germ and matching identities
together with the full complex-infinity remainder. -/
theorem exists_global_hermite_modulus_matching_remainder {n : ℕ} {z : ℂ}
    (hz : aeval z (Hermite.hermite n) = 0) :
    ∃ f F G Q : ℂ → ℂ, ∃ ε : ℝ, 0 < ε ∧
      AnalyticAt ℂ f 0 ∧ f 0 = z ∧
      AnalyticOnNhd ℂ F Complex.slitPlane ∧
      AnalyticOnNhd ℂ G Complex.slitPlane ∧
      AnalyticOnNhd ℂ Q Complex.slitPlane ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
        (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s) ∧
      (∀ s : ℝ, 0 < s → Q s = (‖F s‖:ℂ)) ∧
      (∀ v ∈ hermiteRightHalfDisc ε,
        F ((v⁻¹)^2)=hermiteUncentered f v ∧
        G ((v⁻¹)^2)=hermiteUncentered f (-v) ∧
        Q ((v⁻¹)^2)=hermiteModulusGerm f v/v^2) ∧
      (fun s => Q s-s-((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ))
        =O[cocompact ℂ ⊓ 𝓟 Complex.slitPlane] (fun s => (1:ℂ)/s) := by
  obtain ⟨f,F,G,Q,ε,hε,hf,hf0,hF,hG,hQ,hr,hreal,hmatch,hlim⟩ :=
    exists_global_hermite_modulus_matching hz
  refine ⟨f,F,G,Q,ε,hε,hf,hf0,hF,hG,hQ,hr,hreal,hmatch,?_⟩
  have hlocal := even_analytic_quadratic_remainder
    (analyticAt_hermiteModulusGerm hf) (hermiteModulusGerm_even f)
    (hermiteModulusGerm_zero f) hlim
  have hsub : {v : ℂ | 0 < v.re} ⊆ {(0:ℂ)}ᶜ := by
    intro v hv
    change v ≠ 0
    intro he
    simp [he] at hv
  have hscale : Tendsto hermiteInverseScale (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝[≠] (0:ℂ)) :=
    tendsto_hermiteInverseScale.mono_right (nhdsWithin_mono (0:ℂ) hsub)
  have hnear : ∀ᶠ s in cocompact ℂ ⊓ 𝓟 Complex.slitPlane,
      hermiteInverseScale s ∈ hermiteRightHalfDisc ε := by
    apply tendsto_hermiteInverseScale.eventually
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ v : ℂ in 𝓝 0, v ∈ Metric.ball 0 ε from
        Metric.ball_mem_nhds (0:ℂ) hε).filter_mono nhdsWithin_le_nhds] with v hv hb
    exact ⟨hv,hb⟩
  apply (hlocal.comp_tendsto hscale).congr' ?_ ?_
  · filter_upwards [hnear] with s hs
    let v := hermiteInverseScale s
    have hv0 : v ≠ 0 := hsub hs.1
    have hp : (v⁻¹)^2=s := hermiteInverseScale_parameter s
    have hQv : Q s=hermiteModulusGerm f v/v^2 := by
      rw [←hp]
      exact (hmatch v hs).2.2
    let θ : ℂ := (((n:ℝ)-1)/3+z.im^2/6:ℝ)
    change (hermiteModulusGerm f v-1)/v^2-θ=Q s-s-θ
    calc
      _ = hermiteModulusGerm f v/v^2-(v⁻¹)^2-θ := by field_simp
      _ = _ := by rw [←hQv,hp]
  · exact Filter.Eventually.of_forall (fun s => by
      change (hermiteInverseScale s)^2=(1:ℂ)/s
      calc
        _ = (((hermiteInverseScale s)⁻¹)^2)⁻¹ := by simp
        _ = _ := by rw [hermiteInverseScale_parameter]; simp)

/-- Every actual root at any slit-plane parameter lies on one of the global
Hermite branches. Its holomorphic modulus has the Hermite constant and the
full `O(1/s)` remainder, with no completeness or matching hypothesis. -/
theorem exists_global_hermite_modulus_for_root {n : ℕ} {s₀ z₀ : ℂ}
    (hs₀ : s₀ ∈ Complex.slitPlane) (hz₀ : (H n s₀).IsRoot z₀) :
    ∃ z : ℂ, ∃ F G Q : ℂ → ℂ,
      aeval z (Hermite.hermite n) = 0 ∧
      F s₀ = z₀ ∧
      AnalyticOnNhd ℂ F Complex.slitPlane ∧
      AnalyticOnNhd ℂ G Complex.slitPlane ∧
      AnalyticOnNhd ℂ Q Complex.slitPlane ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
        (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s) ∧
      (∀ s : ℝ, 0 < s → Q s = (‖F s‖:ℂ)) ∧
      (fun s => Q s-s-((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ))
        =O[cocompact ℂ ⊓ 𝓟 Complex.slitPlane] (fun s => (1:ℂ)/s) := by
  classical
  have hn : 0 < n := by
    by_contra h
    have hn0 : n=0 := by omega
    simp [hn0,IsRoot.def] at hz₀
  obtain ⟨z,hz,hzr⟩ := hermite_root_enumeration n
  choose f F G Q ε hε hf hf0 hF hG hQ hr hreal hmatch hrem using
    fun i => exists_global_hermite_modulus_matching_remainder (hzr i)
  have hFinj : Function.Injective (fun i => F i s₀) := by
    intro i j he
    by_contra hij
    have hzero : f i 0 ≠ f j 0 := by
      rw [hf0 i,hf0 j]
      exact fun h => hij (hz h)
    exact global_hermite_roots_ne_of_germ_ne hn (hε i) (hε j)
      (hf i).continuousAt (hf j).continuousAt hzero
      (hF i).continuousOn (hF j).continuousOn
      (fun s hs => (hr i s hs).1) (fun s hs => (hr j s hs).1)
      (fun v hv => (hmatch i v hv).1) (fun v hv => (hmatch j v hv).1)
      s₀ hs₀ he
  let R := (H n s₀).rootSet ℂ
  have hmem (i : Fin n) : F i s₀ ∈ R := by
    apply (Polynomial.mem_rootSet_of_ne (monic_H n s₀).ne_zero).mpr
    simpa using (hr i s₀ hs₀).1.eq_zero
  let φ : Fin n → R := fun i => ⟨F i s₀,hmem i⟩
  have hφ : Function.Injective φ := by
    intro i j he
    exact hFinj (congrArg Subtype.val he)
  have hcard : Fintype.card R = n := by
    rw [Polynomial.card_rootSet_eq_natDegree
      (separable_H_of_regular_parameter (isRegularRootParameter_of_mem_slitPlane n hs₀))
      (IsAlgClosed.splits _)]
    exact natDegree_H n s₀
  have hφsurj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ,by rw [Fintype.card_fin,hcard]⟩).2
  have hzmem : z₀ ∈ R := by
    apply (Polynomial.mem_rootSet_of_ne (monic_H n s₀).ne_zero).mpr
    simpa using hz₀.eq_zero
  obtain ⟨i,hi⟩ := hφsurj ⟨z₀,hzmem⟩
  refine ⟨z i,F i,G i,Q i,hzr i,?_,hF i,hG i,hQ i,hr i,hreal i,hrem i⟩
  exact congrArg Subtype.val hi

/-- Positive-real specialization of actual-root Hermite coverage. -/
theorem exists_global_hermite_modulus_for_positive_root {n : ℕ} {s₀ : ℝ} {z₀ : ℂ}
    (hs₀ : 0 < s₀) (hz₀ : (H n (s₀:ℂ)).IsRoot z₀) :
    ∃ z : ℂ, ∃ F G Q : ℂ → ℂ,
      aeval z (Hermite.hermite n) = 0 ∧
      F s₀ = z₀ ∧
      AnalyticOnNhd ℂ F Complex.slitPlane ∧
      AnalyticOnNhd ℂ G Complex.slitPlane ∧
      AnalyticOnNhd ℂ Q Complex.slitPlane ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
        (H n s).IsRoot (G s) ∧ Q s ≠ 0 ∧ (Q s)^2=F s*G s) ∧
      (∀ s : ℝ, 0 < s → Q s = (‖F s‖:ℂ)) ∧
      (fun s => Q s-s-((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ))
        =O[cocompact ℂ ⊓ 𝓟 Complex.slitPlane] (fun s => (1:ℂ)/s) :=
  exists_global_hermite_modulus_for_root (Complex.ofReal_mem_slitPlane.mpr hs₀) hz₀

end Laguerre
