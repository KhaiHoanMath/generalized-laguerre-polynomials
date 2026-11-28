import Laguerre.HermiteScalingLimit

/-!
# Every Laguerre root is represented by a Hermite branch

The Hermite construction initially supplies a global branch for each
Hermite zero.  A simultaneous local argument shows that these branches
exhaust every positive-parameter Laguerre fiber.  Thus the asymptotic
constant and remainder apply to a prescribed root, not merely to a
constructed family of examples.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set Filter
open scoped Topology

/-- The imaginary Hermite zeros admit an enumeration with exactly `n`
distinct members. -/
theorem coverage_hermite_root_enumeration (n : ℕ) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      ∀ i, aeval (z i) (Hermite.hermite n) = 0 := by
  classical
  let P : ℂ[X] := (Hermite.hermite n).map (Int.castRingHom ℂ)
  have hP : P.Monic := (Hermite.hermite_monic_and_degree n).1.map _
  have hdeg : P.natDegree=n := by
    dsimp [P]
    rw [(Hermite.hermite_monic_and_degree n).1.natDegree_map,
      (Hermite.hermite_monic_and_degree n).2]
  have hsep : P.Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ P (derivative P)).mpr
    intro z
    by_cases hz : aeval z P = 0
    · right
      have hz' : aeval z (Hermite.hermite n) = 0 := by
        simpa [P, aeval_def, Polynomial.eval_map] using hz
      simpa [P, derivative_map, aeval_def, Polynomial.eval_map] using
        Hermite.derivative_hermite_ne_zero_of_aeval_eq_zero hz'
    · exact Or.inl hz
  have hcard : Fintype.card (P.rootSet ℂ)=n := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _), hdeg]
  let e : P.rootSet ℂ ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective,?_⟩
  intro i
  have hr := Polynomial.aeval_eq_zero_of_mem_rootSet (e.symm i).property
  simpa [P, aeval_def, Polynomial.eval_map] using hr

/-- Distinct continuous germs remain simultaneously distinct near the
base point when the family is finite. -/
theorem coverage_eventually_injective_finite_germs {ι : Type*} [Finite ι]
    {f : ι → ℂ → ℂ} {s : ℂ} (hf : ∀ i, ContinuousAt (f i) s)
    (hinj : Function.Injective (fun i => f i s)) :
    ∀ᶠ v in 𝓝 s, Function.Injective (fun i => f i v) := by
  have hne (i j : ι) : ∀ᶠ v in 𝓝 s, i≠j → f i v≠f j v := by
    by_cases hij : i=j
    · subst j
      exact Filter.Eventually.of_forall (fun _ h => (h rfl).elim)
    · exact ((hf i).ne_iff_eventually_ne (hf j)).mp
        (fun h => hij (hinj h)) |>.mono (fun _ h _ => h)
  have h := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hne i))
  exact h.mono (fun v hv i j he => by_contra fun hij => hv i j hij he)

/-- The selected global modulus has the Hermite limit whenever it matches
the normalized local germ on a right half-disc. -/
theorem modulus_limit_of_hermite_matching {f Q : ℂ → ℂ} {ε : ℝ} {θ : ℂ}
    (hε : 0 < ε)
    (hmatch : ∀ v ∈ hermiteRightHalfDisc ε,
      Q ((v⁻¹)^2)=hermiteModulusGerm f v/v^2)
    (hlim : Tendsto (fun v => (hermiteModulusGerm f v-1)/v^2)
      (𝓝[≠] (0:ℂ)) (𝓝 θ)) :
    Tendsto (fun s => Q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane) (𝓝 θ) := by
  have hsub : {v : ℂ | 0 < v.re} ⊆ {(0:ℂ)}ᶜ := by
    intro v hv
    change v≠0
    intro h
    simp [h] at hv
  have hl := hlim.mono_left (nhdsWithin_mono (0:ℂ) hsub)
  have hglobal : Tendsto (fun v : ℂ => Q ((v⁻¹)^2)-(v⁻¹)^2)
      (𝓝[{v : ℂ | 0 < v.re}] 0) (𝓝 θ) := by
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ v : ℂ in 𝓝 0, v ∈ Metric.ball 0 ε from
        Metric.ball_mem_nhds (0:ℂ) hε).filter_mono nhdsWithin_le_nhds] with v hv hb
    have hv0 : v ≠ 0 := hsub hv
    rw [hmatch v ⟨hv,hb⟩]
    field_simp
  simpa only [Function.comp_def,hermiteInverseScale_parameter] using
    hglobal.comp tendsto_hermiteInverseScale

/-- The matched global modulus inherits the fourth-order even-germ
remainder uniformly on the full slit-plane filter. -/
theorem modulus_remainder_of_hermite_matching {f Q : ℂ → ℂ} {ε : ℝ} {θ : ℂ}
    (hε : 0 < ε) (hf : AnalyticAt ℂ f 0)
    (hmatch : ∀ v ∈ hermiteRightHalfDisc ε,
      Q ((v⁻¹)^2)=hermiteModulusGerm f v/v^2)
    (hlim : Tendsto (fun v => (hermiteModulusGerm f v-1)/v^2)
      (𝓝[≠] (0:ℂ)) (𝓝 θ)) :
    (fun s => Q s-s-θ) =O[cocompact ℂ ⊓ 𝓟 Complex.slitPlane] (fun s => (1:ℂ)/s) := by
  have hlocal := even_analytic_quadratic_remainder
    (analyticAt_hermiteModulusGerm hf) (hermiteModulusGerm_even f)
    (hermiteModulusGerm_zero f) hlim
  have hsub : {v : ℂ | 0 < v.re} ⊆ {(0:ℂ)}ᶜ := by
    intro v hv
    change v≠0
    intro h
    simp [h] at hv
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
      exact hmatch v hs
    change (hermiteModulusGerm f v-1)/v^2-θ=Q s-s-θ
    calc
      _ = hermiteModulusGerm f v/v^2-(v⁻¹)^2-θ := by field_simp
      _ = _ := by rw [←hQv,hp]
  · exact Filter.Eventually.of_forall (fun s => by
      change (hermiteInverseScale s)^2=(1:ℂ)/s
      calc
        _ = (((hermiteInverseScale s)⁻¹)^2)⁻¹ := by simp
        _ = _ := by rw [hermiteInverseScale_parameter]; simp)

/-- Every prescribed Laguerre root at a positive parameter belongs to one
of the global Hermite branches.  Its modulus continuation therefore has
both the exact asymptotic constant and the uniform `O(1/s)` remainder. -/
theorem exists_root_modulus_through_with_hermite_asymptotics_and_scaling {n : ℕ}
    {s₀ : ℝ} (hs₀ : 0 < s₀) {z₀ : ℂ} (hz₀ : (H n (s₀:ℂ)).IsRoot z₀) :
    ∃ z : ℂ, ∃ F G Q : ℂ → ℂ,
      aeval z (Hermite.hermite n)=0 ∧
      AnalyticOnNhd ℂ F Complex.slitPlane ∧
      AnalyticOnNhd ℂ G Complex.slitPlane ∧
      AnalyticOnNhd ℂ Q Complex.slitPlane ∧ F s₀=z₀ ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
        (H n s).IsRoot (G s) ∧ Q s≠0 ∧ (Q s)^2=F s*G s) ∧
      (∀ s : ℝ, 0 < s → Q s=(‖F s‖:ℂ)) ∧
      Tendsto (fun s => Q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
        (𝓝 ((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ)) ∧
      (fun s => Q s-s-((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ))
        =O[cocompact ℂ ⊓ 𝓟 Complex.slitPlane] (fun s => (1:ℂ)/s) ∧
      Tendsto (fun s : ℝ => (F s+(s : ℂ))/(Real.sqrt s : ℂ)) atTop (𝓝 z) := by
  classical
  have hn : 0 < n := by
    by_contra h
    have hn0 : n=0 := by omega
    simp [hn0, IsRoot.def] at hz₀
  obtain ⟨z,hzinj,hz⟩ := coverage_hermite_root_enumeration n
  choose f F G Q ε hε hf hf0 hF hG hQ hr hreal hmatch hlim using
    (fun i : Fin n => exists_global_hermite_modulus_matching (hz i))
  have hf0inj : Function.Injective (fun i => f i 0) := by
    intro i j he
    exact hzinj (by simpa only [hf0] using he)
  have hi := coverage_eventually_injective_finite_germs (fun i => (hf i).continuousAt) hf0inj
  have hinj : ∀ᶠ v : ℝ in 𝓝 0, Function.Injective (fun i => f i (v:ℂ)) :=
    (Complex.continuous_ofReal.tendsto (0:ℝ)).eventually hi
  have hball (i : Fin n) : ∀ᶠ v : ℝ in 𝓝 0, (v:ℂ) ∈ Metric.ball 0 (ε i) :=
    (Complex.continuous_ofReal.tendsto (0:ℝ)).eventually (Metric.ball_mem_nhds _ (hε i))
  have hsmall := Filter.eventually_all.mpr hball
  obtain ⟨v,hvdata,hvpos⟩ :=
    (((hinj.and hsmall).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ v : ℝ in 𝓝[>] 0, v∈Ioi 0)).exists
  have hv : 0 < v := hvpos
  have hvC : (v:ℂ)≠0 := by exact_mod_cast hv.ne'
  let t : ℂ := ((v:ℂ)⁻¹)^2
  have ht : t∈Complex.slitPlane := inv_sq_mem_slitPlane_of_re_pos (by simpa using hv)
  have hvmem (i : Fin n) : (v:ℂ)∈hermiteRightHalfDisc (ε i) :=
    ⟨by simpa using hv,hvdata.2 i⟩
  let W : Fin n → (H n t).rootSet ℂ := fun i =>
    ⟨F i t,(monic_H n t).mem_rootSet.mpr (by simpa using (hr i t ht).1.eq_zero)⟩
  have hWinj : Function.Injective W := by
    intro i j hij
    have he : F i t=F j t := congrArg Subtype.val hij
    change F i (((v:ℂ)⁻¹)^2)=F j (((v:ℂ)⁻¹)^2) at he
    rw [(hmatch i (v:ℂ) (hvmem i)).1,(hmatch j (v:ℂ) (hvmem j)).1] at he
    apply hvdata.1
    dsimp [hermiteUncentered] at he
    apply (div_left_inj' hvC).mp
    exact sub_left_inj.mp he
  have hcard : Fintype.card ((H n t).rootSet ℂ)=n := by
    rw [Polynomial.card_rootSet_eq_natDegree
      (separable_H_of_regular_parameter (isRegularRootParameter_of_mem_slitPlane n ht))
      (IsAlgClosed.splits _), natDegree_H]
  have hWsurj : Function.Surjective W :=
    ((Fintype.bijective_iff_injective_and_card W).mpr
      ⟨hWinj,by rw [Fintype.card_fin,hcard]⟩).2
  have hs₀slit : (s₀:ℂ)∈Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hs₀
  obtain ⟨F₀,hF₀,hF₀base,hF₀r⟩ := exists_global_analytic_root_branch hn
    Complex.isOpen_slitPlane isSimplyConnected_slitPlane
    (fun s hs => isRegularRootParameter_of_mem_slitPlane n hs) hs₀slit hz₀
  have hF₀mem : F₀ t∈(H n t).rootSet ℂ :=
    (monic_H n t).mem_rootSet.mpr (by simpa using (hF₀r t ht).1.eq_zero)
  obtain ⟨i,hi⟩ := hWsurj ⟨F₀ t,hF₀mem⟩
  have he : EqOn (F i) F₀ Complex.slitPlane :=
    global_root_branch_unique hn Complex.isOpen_slitPlane isSimplyConnected_slitPlane
      (fun s hs => isRegularRootParameter_of_mem_slitPlane n hs)
      (hF i).continuousOn hF₀.continuousOn (fun s hs => (hr i s hs).1)
      (fun s hs => (hF₀r s hs).1) ht (congrArg Subtype.val hi)
  refine ⟨z i,F i,G i,Q i,hz i,hF i,hG i,hQ i,
    (he hs₀slit).trans hF₀base,hr i,hreal i,?_,?_,?_⟩
  · exact modulus_limit_of_hermite_matching (hε i)
      (fun v hv => (hmatch i v hv).2.2) (hlim i)
  · exact modulus_remainder_of_hermite_matching (hε i) (hf i)
      (fun v hv => (hmatch i v hv).2.2) (hlim i)

  · simpa only [hf0 i] using root_scaling_limit_of_hermite_matching (hε i)
      (hf i).continuousAt (fun v hv => (hmatch i v hv).1)

/-- Compatibility wrapper for the modulus limit and remainder. The
stronger theorem additionally identifies the actual root's Hermite zero
by its first-order scaling limit. -/
theorem exists_root_modulus_through_with_hermite_asymptotics {n : ℕ}
    {s₀ : ℝ} (hs₀ : 0 < s₀) {z₀ : ℂ} (hz₀ : (H n (s₀:ℂ)).IsRoot z₀) :
    ∃ z : ℂ, ∃ F G Q : ℂ → ℂ,
      aeval z (Hermite.hermite n)=0 ∧
      AnalyticOnNhd ℂ F Complex.slitPlane ∧
      AnalyticOnNhd ℂ G Complex.slitPlane ∧
      AnalyticOnNhd ℂ Q Complex.slitPlane ∧ F s₀=z₀ ∧
      (∀ s ∈ Complex.slitPlane, (H n s).IsRoot (F s) ∧
        (H n s).IsRoot (G s) ∧ Q s≠0 ∧ (Q s)^2=F s*G s) ∧
      (∀ s : ℝ, 0 < s → Q s=(‖F s‖:ℂ)) ∧
      Tendsto (fun s => Q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
        (𝓝 ((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ)) ∧
      (fun s => Q s-s-((((n:ℝ)-1)/3+z.im^2/6:ℝ):ℂ))
        =O[cocompact ℂ ⊓ 𝓟 Complex.slitPlane] (fun s => (1:ℂ)/s) := by
  obtain ⟨z,F,G,Q,hz,hF,hG,hQ,hbase,hr,hreal,hlim,hrem,_⟩ :=
    exists_root_modulus_through_with_hermite_asymptotics_and_scaling hs₀ hz₀
  exact ⟨z,F,G,Q,hz,hF,hG,hQ,hbase,hr,hreal,hlim,hrem⟩

end Laguerre
