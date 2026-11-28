/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic002
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Algebra.FiniteSupport.Basic
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.covolume_isometry_map_volume -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- An isometry equivalence between finite-dimensional real inner product spaces has the same
dimension on both sides (Mazur–Ulam: an isometric bijection of real normed spaces is affine, so its
linear part is a linear isometry equivalence). -/
lemma finrank_eq_of_isometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ᵢ F) : Module.finrank ℝ E = Module.finrank ℝ F :=
  e.toRealLinearIsometryEquiv.toLinearEquiv.finrank_eq

/-- The Lebesgue measure on a finite-dimensional real inner product space is the Euclidean
Hausdorff measure of the ambient dimension. -/
lemma volume_eq_euclideanHausdorffMeasure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    (MeasureTheory.Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) : MeasureTheory.Measure E)
      = MeasureTheory.volume :=
  InnerProductSpace.euclideanHausdorffMeasure_eq_volume

/-- An isometry equivalence between finite-dimensional real inner product spaces preserves the
Lebesgue (Haar) measure, i.e. pushes `volume` forward to `volume`. -/
theorem covolume_isometry_map_volume {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ᵢ F) : MeasureTheory.Measure.map e MeasureTheory.volume = MeasureTheory.volume := by
  -- An isometry equivalence forces `finrank ℝ E = finrank ℝ F`, so the same Euclidean Hausdorff
  -- measure `μHE[d]` is the Lebesgue measure on both sides.
  have hfr : Module.finrank ℝ E = Module.finrank ℝ F := finrank_eq_of_isometryEquiv e
  have hmp := e.measurePreserving_euclideanHausdorffMeasure (Module.finrank ℝ E)
  rw [← volume_eq_euclideanHausdorffMeasure (E := E),
      ← volume_eq_euclideanHausdorffMeasure (E := F),
      ← hfr]
  exact hmp.map_eq

end Work.BW

end

/- SOURCE: Submission.Work.BW.covolume_eq_abs_det_orthonormalBasis -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Covolume of a `ℤ`-lattice against an orthonormal basis

Let `E` be a finite-dimensional real inner product space and `L ⊆ E` a full `ℤ`-lattice.
For a `ℤ`-basis `b` of `L` and an orthonormal `ℝ`-basis `bE` of `E`, the covolume of `L` is the
absolute value of the determinant of the matrix of the coordinates of the vectors `b i` in the
basis `bE`.  This is the general-norm counterpart of `ZLattice.covolume_eq_det` (the case
`E = ι → ℝ`, where the standard basis is orthonormal).

The proof is the general "determinant multiplied by reference fundamental domain" formula
`ZLattice.covolume_eq_det_mul_measureReal`, together with the fact that the fundamental domain of
an orthonormal basis has volume `1`: the fundamental domain agrees almost everywhere with the
parallelepiped spanned by the orthonormal basis, whose volume is `1`
(`OrthonormalBasis.volume_parallelepiped`).
-/

namespace Work.BW

open MeasureTheory

/-- The fundamental domain of an orthonormal basis has volume `1`. -/
theorem volume_real_fundamentalDomain_orthonormalBasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bE : OrthonormalBasis ι ℝ E) :
    MeasureTheory.volume.real (ZSpan.fundamentalDomain bE.toBasis) = 1 := by
  -- The fundamental domain agrees almost everywhere with the parallelepiped spanned by `bE`.
  have hae := ZSpan.fundamentalDomain_ae_parallelepiped (b := bE.toBasis)
    (μ := MeasureTheory.volume)
  have h₁ : MeasureTheory.volume (ZSpan.fundamentalDomain bE.toBasis) =
      MeasureTheory.volume (parallelepiped ⇑bE.toBasis) := hae.measure_eq
  -- ... whose volume is `1` because `bE` is orthonormal.
  have h₂ : MeasureTheory.volume (parallelepiped ⇑bE.toBasis) = 1 :=
    OrthonormalBasis.volume_parallelepiped bE
  rw [MeasureTheory.Measure.real, h₁, h₂, ENNReal.toReal_one]

theorem covolume_eq_abs_det_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ L) (bE : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume L MeasureTheory.volume = |bE.toBasis.det (fun i => ((b i : L) : E))| := by
  -- Compare the lattice to its own basis, measured in the orthonormal basis `bE.toBasis`.
  have h := ZLattice.covolume_eq_det_mul_measureReal (L := L) (μ := MeasureTheory.volume)
    b bE.toBasis
  have hdet : (Subtype.val ∘ ⇑b) = (fun i => ((b i : L) : E)) := rfl
  rw [h, volume_real_fundamentalDomain_orthonormalBasis bE, mul_one, hdet]

end Work.BW

end

/- SOURCE: Submission.Work.BW.det_toMatrix_sq_eq_det_comp_adjoint -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix

namespace Work.BW

/-- For a linear map `T : E →ₗ[ℝ] F` between finite-dimensional real inner product spaces,
the determinant of the matrix of `T` with respect to orthonormal bases `bE`, `bF` (indexed by
the same type `ι`), squared, equals the determinant of the endomorphism `T ∘ T*` of `F`.

Indeed, in orthonormal bases the adjoint is represented by the transpose matrix, so the matrix
of `T ∘ T*` is `A * Aᵀ`, whose determinant is `(det A)²`. -/
theorem det_toMatrix_sq_eq_det_comp_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis ι ℝ F) (T : E →ₗ[ℝ] F) :
    (LinearMap.toMatrix bE.toBasis bF.toBasis T).det ^ 2
      = LinearMap.det (T.comp (LinearMap.adjoint T)) := by
  -- In orthonormal bases, the matrix of the adjoint is the transpose of the matrix of `T`.
  have hB : LinearMap.toMatrix bF.toBasis bE.toBasis (LinearMap.adjoint T)
      = (LinearMap.toMatrix bE.toBasis bF.toBasis T)ᵀ := by
    simpa using LinearMap.toMatrix_adjoint bE bF T
  -- Pass to matrices: `det (T ∘ T*) = det (A * Aᵀ) = det A * det Aᵀ = (det A)²`.
  rw [← LinearMap.det_toMatrix bF.toBasis (T.comp (LinearMap.adjoint T)),
      LinearMap.toMatrix_comp bF.toBasis bE.toBasis bF.toBasis T (LinearMap.adjoint T),
      hB, Matrix.det_mul, Matrix.det_transpose, ← pow_two]

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_covolume_transference -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Covolume transference along a surjective linear map

`Work.BW.sieg2_covolume_transference` : for `f : V →L[ℝ] W` surjective between
finite-dimensional real inner product spaces, a `ℤ`-lattice `L ⊆ V` with
`Λ = L ∩ ker f` and `M = f L`,

  `covol Λ · covol M = covol L · √det (f ∘ f†)`,

where `covol Λ` is taken with respect to the Lebesgue measure of `ker f`
inherited from `V` (pinned through the isometry `e`).

The proof decomposes `V = ker f ⊕ (ker f)ᗮ` isometrically, chooses an
orthonormal basis adapted to this splitting and `ℤ`-bases of `Λ`, `M`, builds a
`ℤ`-basis of `L` adapted to the exact sequence `0 → Λ → L → M → 0`, and
computes all three covolumes as absolute values of determinants of the
corresponding coordinate matrices, which are block triangular.
-/

set_option linter.style.haveILetI false

namespace Work.BW

theorem sieg2_covolume_transference {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      [MeasurableSpace W] [BorelSpace W]
    (f : V →L[ℝ] W) (hf : Function.Surjective f) {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ᵢ ↥(LinearMap.ker (f : V →ₗ[ℝ] W)))
    (L : Submodule ℤ V) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    (Λ : Submodule ℤ ↥(LinearMap.ker (f : V →ₗ[ℝ] W)))
    (hΛ : ∀ x : ↥(LinearMap.ker (f : V →ₗ[ℝ] W)), x ∈ Λ ↔ (x : V) ∈ L)
    [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
    (M : Submodule ℤ W) (hM : ∀ y : W, y ∈ M ↔ ∃ x ∈ L, f x = y)
    [DiscreteTopology ↥M] [IsZLattice ℝ M] :
    ZLattice.covolume Λ (MeasureTheory.Measure.map e MeasureTheory.volume) * ZLattice.covolume M
      = ZLattice.covolume L *
        Real.sqrt (LinearMap.det ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W)) := by
  let KK : Submodule ℝ V := LinearMap.ker (f : V →ₗ[ℝ] W)
  have hKK : KK = LinearMap.ker (f : V →ₗ[ℝ] W) := rfl
  haveI : KK.HasOrthogonalProjection := inferInstance
  -- finrank facts
  have hfrK : Module.finrank ℝ ↥(LinearMap.ker (f : V →ₗ[ℝ] W)) = k := by
    have h := finrank_eq_of_isometryEquiv e
    rw [finrank_euclideanSpace_fin] at h
    exact h.symm
  have hker : Module.finrank ℝ ↥(LinearMap.ker (f : V →ₗ[ℝ] W)) + Module.finrank ℝ W
      = Module.finrank ℝ V := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (f : V →ₗ[ℝ] W)
    rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h1
    omega
  have hfrP : Module.finrank ℝ ↥(KKᗮ) = Module.finrank ℝ W := by
    have h1 := Submodule.finrank_add_finrank_orthogonal KK
    rw [hKK] at h1
    exact Nat.add_left_cancel (h1.trans hker.symm)
  have hfrV : Module.finrank ℝ V = k + Module.finrank ℝ W := by
    rw [← hker, hfrK]
  -- the measure on the kernel
  have hvol : MeasureTheory.Measure.map e MeasureTheory.volume
      = (MeasureTheory.volume : MeasureTheory.Measure ↥KK) := covolume_isometry_map_volume e
  -- ONBs
  let bK : OrthonormalBasis (Fin k) ℝ ↥KK := (stdOrthonormalBasis ℝ ↥KK).reindex (finCongr hfrK)
  let bP : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ ↥(KKᗮ) :=
    (stdOrthonormalBasis ℝ ↥(KKᗮ)).reindex (finCongr hfrP)
  let bW : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  let bV : OrthonormalBasis (Fin k ⊕ Fin (Module.finrank ℝ W)) ℝ V :=
    (bK.prod bP).map (KK.orthogonalDecomposition.symm)
  have hbV_inl (i : Fin k) : bV (Sum.inl i) = ((bK i : ↥KK) : V) := by
    simp [bV, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply,
      Submodule.orthogonalDecomposition_symm_apply]
  have hbV_inr (j : Fin (Module.finrank ℝ W)) : bV (Sum.inr j) = ((bP j : ↥(KKᗮ)) : V) := by
    simp [bV, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply,
      Submodule.orthogonalDecomposition_symm_apply]
  -- Z-bases and the splitting family
  have hrankΛ : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = k := by
    rw [← Module.finrank_eq_card_chooseBasisIndex ℤ Λ, ZLattice.rank ℝ Λ]
    exact hfrK
  let cΛ : Module.Basis (Fin k) ℤ Λ :=
    (Module.Free.chooseBasis ℤ Λ).reindex
      (Fintype.equivOfCardEq (by rw [hrankΛ]; exact (Fintype.card_fin k).symm))
  have hrankM : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = Module.finrank ℝ W := by
    rw [← Module.finrank_eq_card_chooseBasisIndex ℤ M, ZLattice.rank ℝ M]
  let cM : Module.Basis (Fin (Module.finrank ℝ W)) ℤ M :=
    (Module.Free.chooseBasis ℤ M).reindex
      (Fintype.equivOfCardEq (by rw [hrankM]; exact (Fintype.card_fin _).symm))
  have hlift : ∀ j : Fin (Module.finrank ℝ W), ∃ x : L, f (x : V) = (cM j : W) := by
    intro j
    have hmem : (cM j : W) ∈ M := (cM j).2
    rw [hM] at hmem
    obtain ⟨x, hxL, hfx⟩ := hmem
    exact ⟨⟨x, hxL⟩, hfx⟩
  let w : Fin (Module.finrank ℝ W) → L := fun j => (hlift j).choose
  have hw (j : Fin (Module.finrank ℝ W)) : f ((w j : L) : V) = (cM j : W) :=
    (hlift j).choose_spec
  let fam : Fin k ⊕ Fin (Module.finrank ℝ W) → L := fun ij =>
    match ij with
    | Sum.inl i => ⟨(((cΛ i : Λ) : ↥KK) : V), (hΛ ((cΛ i : Λ) : ↥KK)).mp (cΛ i).2⟩
    | Sum.inr j => w j
  have hfam_inl (i : Fin k) : ((fam (Sum.inl i) : L) : V) = (((cΛ i : Λ) : ↥KK) : V) := rfl
  have hfam_inr (j : Fin (Module.finrank ℝ W)) : ((fam (Sum.inr j) : L) : V) = ((w j : L) : V) := rfl
  -- The exact sequence 0 -> Λ -> L -> M -> 0 of Z-modules
  let fL : L →ₗ[ℤ] W := ((f : V →ₗ[ℝ] W).restrictScalars ℤ).comp (Submodule.subtype L)
  have hfL_apply (x : L) : fL x = f (x : V) := rfl
  let π : L →ₗ[ℤ] M := fL.codRestrict M fun x =>
    (hM (fL x)).mpr ⟨(x : V), x.2, (hfL_apply x).symm⟩
  have hπ_apply (x : L) : ((π x : M) : W) = f (x : V) := rfl
  let ιΛ : Λ →ₗ[ℤ] L :=
    { toFun := fun a => ⟨(((a : Λ) : ↥(LinearMap.ker (f : V →ₗ[ℝ] W))) : V),
        (hΛ ((a : Λ) : ↥(LinearMap.ker (f : V →ₗ[ℝ] W)))).mp a.2⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun n a => Subtype.ext (by simp) }
  have hιΛ_apply (a : Λ) : ((ιΛ a : L) : V)
      = (((a : Λ) : ↥(LinearMap.ker (f : V →ₗ[ℝ] W))) : V) := rfl
  have hιΛ_inj : Function.Injective ιΛ := by
    intro a b hab
    refine Subtype.ext (Subtype.ext ?_)
    exact congrArg (fun z : L => (z : V)) hab
  have hπ_ιΛ (a : Λ) : π (ιΛ a) = 0 := by
    refine Subtype.ext ?_
    rw [hπ_apply, hιΛ_apply]
    exact LinearMap.mem_ker.mp (Subtype.property ((a : Λ) : ↥(LinearMap.ker (f : V →ₗ[ℝ] W))))
  let wM : M →ₗ[ℤ] L := cM.constr ℤ fun j => w j
  have hwM_cM (j : Fin (Module.finrank ℝ W)) : wM (cM j) = w j :=
    Module.Basis.constr_basis cM ℤ (fun j => w j) j
  have hπ_wM (m : M) : π (wM m) = m := by
    have h : π.comp wM = LinearMap.id := by
      refine cM.ext fun j => ?_
      rw [LinearMap.comp_apply, hwM_cM]
      exact Subtype.ext (hw j)
    have := LinearMap.congr_fun h m
    rwa [LinearMap.comp_apply, LinearMap.id_apply] at this
  let Ψ : Λ × M →ₗ[ℤ] L :=
    (ιΛ.comp (LinearMap.fst ℤ Λ M)) + (wM.comp (LinearMap.snd ℤ Λ M))
  have hΨ_apply (ab : Λ × M) : Ψ ab = ιΛ ab.1 + wM ab.2 := rfl
  have hΨ_bij : Function.Bijective Ψ := by
    constructor
    · intro ab cd h
      have hπ : π (wM ab.2) = π (wM cd.2) := by
        have hh := congrArg π h
        simp only [hΨ_apply, map_add, hπ_ιΛ, zero_add] at hh
        exact hh
      have hπ' : ab.2 = cd.2 := by
        rw [hπ_wM ab.2, hπ_wM cd.2] at hπ
        exact hπ
      have hι : ιΛ ab.1 = ιΛ cd.1 := by
        have h2 : ιΛ ab.1 + wM ab.2 = ιΛ cd.1 + wM cd.2 := by
          rw [← hΨ_apply, h, hΨ_apply]
        rw [hπ'] at h2
        exact add_right_cancel h2
      exact Prod.ext (hιΛ_inj hι) hπ'
    · intro x
      let y : L := x - wM (π x)
      have hyL : (y : V) ∈ L := by
        show ((x - wM (π x) : L) : V) ∈ L
        rw [Submodule.coe_sub]
        exact Submodule.sub_mem L x.2 (wM (π x)).2
      have hyker : (y : V) ∈ LinearMap.ker (f : V →ₗ[ℝ] W) := by
        rw [LinearMap.mem_ker]
        show f ((x - wM (π x) : L) : V) = 0
        have h1 : f ((wM (π x) : L) : V) = f (x : V) := by
          rw [← hπ_apply (wM (π x)), hπ_wM (π x), hπ_apply x]
        rw [Submodule.coe_sub, map_sub, h1, sub_self]
      refine ⟨(⟨⟨(y : V), hyker⟩, (hΛ ⟨(y : V), hyker⟩).mpr hyL⟩, π x), ?_⟩
      rw [hΨ_apply]
      have hthis : ιΛ ⟨⟨(y : V), hyker⟩, (hΛ ⟨(y : V), hyker⟩).mpr hyL⟩ = y :=
        Subtype.ext rfl
      rw [hthis]
      exact sub_add_cancel x (wM (π x))
  let bfam : Module.Basis (Fin k ⊕ Fin (Module.finrank ℝ W)) ℤ L :=
    (cΛ.prod cM).map (LinearEquiv.ofBijective Ψ hΨ_bij)
  have hbfam_inl (i : Fin k) : (bfam (Sum.inl i) : L) = fam (Sum.inl i) := by
    have h1 : (cΛ.prod cM) (Sum.inl i) = (cΛ i, 0) := by simp
    rw [Module.Basis.map_apply, h1]
    change Ψ (cΛ i, 0) = fam (Sum.inl i)
    rw [hΨ_apply, map_zero, add_zero]
    exact Subtype.ext rfl
  have hbfam_inr (j : Fin (Module.finrank ℝ W)) : (bfam (Sum.inr j) : L) = fam (Sum.inr j) := by
    have h1 : (cΛ.prod cM) (Sum.inr j) = (0, cM j) := by simp
    rw [Module.Basis.map_apply, h1]
    change Ψ (0, cM j) = fam (Sum.inr j)
    rw [hΨ_apply, map_zero, zero_add, hwM_cM]
  -- ===== inner-product / projection helper facts =====
  have hdecomp (x : V) : ((KK.orthogonalProjectionOnto x : ↥KK) : V)
      + ((KKᗮ.orthogonalProjectionOnto x : ↥(KKᗮ)) : V) = x := by
    conv_rhs => rw [← KK.orthogonalDecomposition.symm_apply_apply x]
    rw [Submodule.orthogonalDecomposition_apply, Submodule.orthogonalDecomposition_symm_apply]
    simp
  have hprojK_mem (x : ↥KK) : KK.orthogonalProjectionOnto (x : V) = x := by
    have h := Submodule.eq_starProjection_of_mem_orthogonal (K := KK) (u := (x : V)) (v := (x : V))
      x.2 (by simp)
    simpa [Submodule.starProjection_apply] using h
  have hprojP_mem (x : ↥(KKᗮ)) : KKᗮ.orthogonalProjectionOnto (x : V) = x := by
    have h := Submodule.eq_starProjection_of_mem_orthogonal (K := KKᗮ) (u := (x : V)) (v := (x : V))
      x.2 (by simp)
    simpa [Submodule.starProjection_apply] using h
  have hf_projK (x : V) : f ((KK.orthogonalProjectionOnto x : ↥KK) : V) = 0 :=
    LinearMap.mem_ker.mp (Subtype.property (KK.orthogonalProjectionOnto x))
  have hf_projP (x : V) : f ((KKᗮ.orthogonalProjectionOnto x : ↥(KKᗮ)) : V) = f x := by
    conv_rhs => rw [← hdecomp x]
    rw [map_add, hf_projK, zero_add]
  have hinnerK (u : ↥KK) (x : V) :
      inner ℝ (u : V) x = inner ℝ u (KK.orthogonalProjectionOnto x) := by
    conv_lhs => rw [← hdecomp x]
    rw [inner_add_right]
    have hzero : inner ℝ (u : V) ((KKᗮ.orthogonalProjectionOnto x : ↥(KKᗮ)) : V) = 0 := by
      rw [inner_eq_zero_symm]
      exact Submodule.inner_left_of_mem_orthogonal (K := KK) u.2
        (Submodule.coe_mem (KKᗮ.orthogonalProjectionOnto x))
    rw [hzero, add_zero]
    exact (Submodule.coe_inner KK u (KK.orthogonalProjectionOnto x)).symm
  have hinnerP (u : ↥(KKᗮ)) (x : V) :
      inner ℝ (u : V) x = inner ℝ u (KKᗮ.orthogonalProjectionOnto x) := by
    conv_lhs => rw [← hdecomp x]
    rw [inner_add_right]
    have hzero : inner ℝ (u : V) ((KK.orthogonalProjectionOnto x : ↥KK) : V) = 0 :=
      Submodule.inner_left_of_mem_orthogonal (K := KK) (Subtype.property (KK.orthogonalProjectionOnto x)) u.2
    rw [hzero, zero_add]
    exact (Submodule.coe_inner (KKᗮ) u (KKᗮ.orthogonalProjectionOnto x)).symm
  have hBRv (x : V) (t : Fin k ⊕ Fin (Module.finrank ℝ W)) :
      bV.toBasis.repr x t = inner ℝ (bV t) x := by
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hBRK (x : ↥KK) (i : Fin k) : bK.toBasis.repr x i = inner ℝ (bK i) x := by
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hBRP (x : ↥(KKᗮ)) (j : Fin (Module.finrank ℝ W)) :
      bP.toBasis.repr x j = inner ℝ (bP j) x := by
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hBRW (x : W) (j : Fin (Module.finrank ℝ W)) :
      bW.toBasis.repr x j = inner ℝ (bW j) x := by
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  -- ===== matrices =====
  let hKP : ↥(KKᗮ) →ₗ[ℝ] W := (f : V →ₗ[ℝ] W).comp (Submodule.subtype (KKᗮ))
  have hKP_apply (x : ↥(KKᗮ)) : hKP x = f ((x : ↥(KKᗮ)) : V) := rfl
  let Cm : Matrix (Fin k) (Fin k) ℝ := bK.toBasis.toMatrix (fun i => ((cΛ i : Λ) : ↥KK))
  let Dm : Matrix (Fin k) (Fin (Module.finrank ℝ W)) ℝ :=
    bK.toBasis.toMatrix (fun j => KK.orthogonalProjectionOnto ((w j : L) : V))
  let E : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ :=
    bP.toBasis.toMatrix (fun j => KKᗮ.orthogonalProjectionOnto ((w j : L) : V))
  let A : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ :=
    LinearMap.toMatrix bP.toBasis bW.toBasis hKP
  let B : Matrix (Fin k ⊕ Fin (Module.finrank ℝ W)) (Fin k ⊕ Fin (Module.finrank ℝ W)) ℝ :=
    bV.toBasis.toMatrix (fun z => ((bfam z : L) : V))
  let Mmat : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ :=
    bW.toBasis.toMatrix (fun j => ((cM j : M) : W))
  have hKP_w (j : Fin (Module.finrank ℝ W)) :
      hKP (KKᗮ.orthogonalProjectionOnto ((w j : L) : V)) = (cM j : W) := by
    have h1 : hKP (KKᗮ.orthogonalProjectionOnto ((w j : L) : V)) = f ((w j : L) : V) :=
      hf_projP ((w j : L) : V)
    rw [h1, hw j]
  have hB_decomp : B = Matrix.fromBlocks Cm Dm 0 E := by
    ext ij ij'
    rcases ij with i' | j' <;> rcases ij' with i | j
    · change bV.toBasis.repr ((bfam (Sum.inl i) : L) : V) (Sum.inl i')
        = bK.toBasis.repr ((cΛ i : Λ) : ↥KK) i'
      rw [hbfam_inl, hfam_inl, hBRv, hbV_inl, hinnerK, hprojK_mem, ← hBRK]
    · change bV.toBasis.repr ((bfam (Sum.inr j) : L) : V) (Sum.inl i')
        = bK.toBasis.repr (KK.orthogonalProjectionOnto ((w j : L) : V)) i'
      rw [hbfam_inr, hfam_inr, hBRv, hbV_inl, hinnerK, ← hBRK]
    · change bV.toBasis.repr ((bfam (Sum.inl i) : L) : V) (Sum.inr j') = 0
      rw [hbfam_inl, hfam_inl, hBRv, hbV_inr]
      exact Submodule.inner_left_of_mem_orthogonal (K := KK)
        (Subtype.property ((cΛ i : Λ) : ↥KK)) (Submodule.coe_mem (bP j'))
    · change bV.toBasis.repr ((bfam (Sum.inr j) : L) : V) (Sum.inr j')
        = bP.toBasis.repr (KKᗮ.orthogonalProjectionOnto ((w j : L) : V)) j'
      rw [hbfam_inr, hfam_inr, hBRv, hbV_inr, hinnerP, ← hBRP]
  have hEM : A * E = Mmat := by
    ext i j
    have hmv := LinearMap.toMatrix_mulVec_repr bP.toBasis bW.toBasis hKP
      (KKᗮ.orthogonalProjectionOnto ((w j : L) : V))
    rw [Matrix.mul_apply]
    have hcoef : ∀ l, A i l * E l j = A i l
        * (bP.toBasis.repr (KKᗮ.orthogonalProjectionOnto ((w j : L) : V))) l := fun l => rfl
    rw [Finset.sum_congr rfl (fun l _ => hcoef l)]
    change (A.mulVec (bP.toBasis.repr (KKᗮ.orthogonalProjectionOnto ((w j : L) : V)))) i
      = (bW.toBasis.repr ((cM j : M) : W)) i
    rw [congrFun hmv i, hKP_w j]
  have hιadj : LinearMap.adjoint (Submodule.subtype (KKᗮ)) = (KKᗮ).orthogonalProjectionOnto := by
    have h := ContinuousLinearMap.adjoint_toLinearMap (Submodule.subtypeL (KKᗮ))
    rw [Submodule.adjoint_subtypeL] at h
    exact h
  have hcomp0 : hKP.comp (LinearMap.adjoint (Submodule.subtype (KKᗮ))) = (f : V →ₗ[ℝ] W) := by
    rw [hιadj]
    ext v
    rw [LinearMap.comp_apply, hKP_apply]
    exact hf_projP v
  have hι_adj : ∀ y : W, (Submodule.subtype (KKᗮ)) (LinearMap.adjoint hKP y) = f.adjoint y := by
    have h1 := congrArg LinearMap.adjoint hcomp0
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_toLinearMap] at h1
    intro y
    have h2 := LinearMap.congr_fun h1 y
    simpa [LinearMap.comp_apply] using h2
  have hAdet : A.det ^ 2 = LinearMap.det ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W) := by
    have hε := det_toMatrix_sq_eq_det_comp_adjoint bP bW hKP
    have hcomp : hKP.comp (LinearMap.adjoint hKP)
        = ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W) := by
      ext y
      have h1 : ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W) y = f (f.adjoint y) := by
        show (f.comp f.adjoint) y = f (f.adjoint y)
        exact ContinuousLinearMap.comp_apply f f.adjoint y
      rw [LinearMap.comp_apply, h1, ← hι_adj y, hKP_apply]
      rfl
    rw [hcomp] at hε
    exact hε
  -- ===== covolumes =====
  have hdet_Λ : ZLattice.covolume Λ (MeasureTheory.Measure.map e MeasureTheory.volume)
      = |Cm.det| := by
    rw [hvol, covolume_eq_abs_det_orthonormalBasis Λ cΛ bK, Module.Basis.det_apply]
  have hdet_M : ZLattice.covolume M MeasureTheory.volume = |Mmat.det| := by
    rw [covolume_eq_abs_det_orthonormalBasis M cM bW, Module.Basis.det_apply]
  have hdet_L : ZLattice.covolume L MeasureTheory.volume = |B.det| := by
    rw [covolume_eq_abs_det_orthonormalBasis L bfam bV, Module.Basis.det_apply]
  rw [hdet_Λ, hdet_M, hdet_L, hB_decomp, Matrix.det_fromBlocks_zero₂₁]
  rw [← hEM, Matrix.det_mul]
  rw [abs_mul, abs_mul, ← hAdet, Real.sqrt_sq_eq_abs]
  ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.siegel_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Definitions for the Vaaler-free Siegel step over a number field

This file collects the vocabulary used by `Work.BW.siegel_mixed_short_vector`:

* `Work.BW.kerVecs F a` : the integral kernel vectors `x ∈ (𝓞 F)^N` of the matrix `a`;
* `Work.BW.coord` : the coordinate functional of the mixed space w.r.t. `mixedEmbedding.stdBasis`;
* `Work.BW.kerLattice F a` : the kernel lattice, i.e. the `ℤ`-span of the coordinate vectors of the
  mixed images of `kerVecs`, inside `(index F → ℝ)^N ≅ ℝ^{dN}` (the standard coordinates of the
  mixed space);
* `Work.BW.covolumeOf v` : the covolume `√|det Gram v|` of a `ℤ`-independent family `v`.

The `ℤ`-lattice `kerLattice F a` is the object whose covolume the Bombieri–Vaaler step bounds.
-/

namespace Work.BW

open NumberField MeasureTheory

variable {F : Type*} [Field F] [NumberField F]

/-- The integral vectors killed by the matrix `a`. -/
def kerVecs {M N : ℕ} (a : Fin M → Fin N → F) : Set (Fin N → RingOfIntegers F) :=
  {x | ∀ i, ∑ j, a i j * ((x j : RingOfIntegers F) : F) = 0}

/-- The coordinate functional of the mixed space with respect to the standard basis. -/
noncomputable def coord (v : NumberField.mixedEmbedding.mixedSpace F) :
    NumberField.mixedEmbedding.index F → ℝ :=
  (NumberField.mixedEmbedding.stdBasis F).repr v

/-- The coordinate vector of an integral vector `x : (𝓞 F)^N` in the mixed space, as a point of
`(index F → ℝ)^N`. -/
noncomputable def coordVec {N : ℕ} (x : Fin N → RingOfIntegers F) :
    Fin N → (NumberField.mixedEmbedding.index F → ℝ) :=
  fun j => coord (F := F) (NumberField.mixedEmbedding F ((x j : RingOfIntegers F) : F))

/-- The kernel lattice: the `ℤ`-span of the coordinate vectors of the mixed images of the integral
kernel vectors, inside `(index F → ℝ)^N`. -/
noncomputable def kerLattice {M N : ℕ} (a : Fin M → Fin N → F) :
    Submodule ℤ (Fin N → (NumberField.mixedEmbedding.index F → ℝ)) :=
  Submodule.span ℤ (coordVec (F := F) '' kerVecs a)

/-- The Gram determinant of a finite family of vectors of `(index F → ℝ)^N`, in the standard
(product) inner product. -/
noncomputable def gramDet {N k : ℕ}
    (v : Fin k → (Fin N → (NumberField.mixedEmbedding.index F → ℝ))) : ℝ := by
  classical
  exact (Matrix.of (fun i j => ∑ t : Fin N, ∑ s : NumberField.mixedEmbedding.index F,
      v i t s * v j t s)).det

/-- The covolume `√|det Gram v|` of a finite family of vectors. -/
noncomputable def covolumeOf {N k : ℕ}
    (v : Fin k → (Fin N → (NumberField.mixedEmbedding.index F → ℝ))) : ℝ :=
  Real.sqrt |gramDet (F := F) v|

end Work.BW

end

/- SOURCE: Submission.Work.BW.kcb_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Definitions for the kernel-lattice covolume bound

This file fixes the vocabulary used by `Submission/Work/BW/kernel_covolume_bound.lean`
(the lemma `Work.BW.kernel_covolume_bound`).

The mixed space `E = mixedSpace F` of a number field `F` is identified with `ℝ^{index F}` by
the standard basis `mixedEmbedding.stdBasis F`; the corresponding coordinate space is
`CoordSpace F N = ℝ^{d·N}` with `d = [F : ℚ]`.

* `mulCoord α` : multiplication by `α : F` on `E`, in coordinates;
* `phiMap a` : the `ℝ`-linear map `E^N → E^M` given by the rows `a i`, in coordinates;
* `latL N` : the coordinate model of the lattice `(𝓞 F)^N ⊆ E^N`;
* `mem_kerLattice_iff` : the kernel lattice is `latL N ⊓ ker (phiMap a)`.
-/

namespace Work.BW

open NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- The coordinate model of `E^N` for `E = mixedSpace F`. -/
abbrev CoordSpace (F : Type*) [Field F] (N : ℕ) :=
  Fin N → (NumberField.mixedEmbedding.index F → ℝ)

/-- Multiplication by `α : F` on the mixed space, in standard-basis coordinates:
`mulCoord α (coord v) = coord (mixedEmbedding F α * v)`. -/
noncomputable def mulCoord (α : F) :
    (NumberField.mixedEmbedding.index F → ℝ) →ₗ[ℝ]
      (NumberField.mixedEmbedding.index F → ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ (NumberField.mixedEmbedding.index F)).toLinearMap ∘ₗ
    ((NumberField.mixedEmbedding.stdBasis F).repr).toLinearMap ∘ₗ
      (LinearMap.mulLeft ℝ (NumberField.mixedEmbedding F α)) ∘ₗ
        ((NumberField.mixedEmbedding.stdBasis F).repr).symm.toLinearMap ∘ₗ
          (Finsupp.linearEquivFunOnFinite ℝ ℝ
            (NumberField.mixedEmbedding.index F)).symm.toLinearMap

lemma mulCoord_apply_coord (α : F) (v : NumberField.mixedEmbedding.mixedSpace F) :
    mulCoord α (coord (F := F) v) = coord (F := F) (NumberField.mixedEmbedding F α * v) := by
  funext k
  simp only [mulCoord, LinearMap.comp_apply, LinearEquiv.coe_coe, coord,
    Finsupp.linearEquivFunOnFinite_symm_coe, LinearEquiv.symm_apply_apply,
    Finsupp.linearEquivFunOnFinite_apply, LinearMap.mulLeft_apply]

lemma coord_zero : coord (F := F) (0 : NumberField.mixedEmbedding.mixedSpace F) = 0 := by
  funext k; simp [coord]

lemma coord_sum {ι : Type*} [Fintype ι] (f : ι → NumberField.mixedEmbedding.mixedSpace F) :
    coord (F := F) (∑ i, f i) = ∑ i, coord (F := F) (f i) := by
  funext k
  simp only [coord, map_sum, Finset.sum_apply]
  rw [Finsupp.finsetSum_apply Finset.univ]

lemma coord_injective : Function.Injective (coord (F := F)) :=
  fun _ _ h => (NumberField.mixedEmbedding.stdBasis F).repr.injective (DFunLike.coe_fn_eq.mp h)

lemma coord_mixedEmbedding_eq_zero {x : F}
    (h : coord (F := F) (NumberField.mixedEmbedding F x) = 0) : x = 0 := by
  have h2 : NumberField.mixedEmbedding F x = 0 := coord_injective (h.trans coord_zero.symm)
  exact (NumberField.mixedEmbedding F).injective (by simpa using h2)

/-- The `ℝ`-linear map `E^N → E^M` given by the rows `a i`, in coordinates. -/
noncomputable def phiMap {M N : ℕ} (a : Fin M → Fin N → F) :
    CoordSpace F N →ₗ[ℝ] CoordSpace F M where
  toFun x := fun i => ∑ j, mulCoord (a i j) (x j)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]

lemma phiMap_coordVec {M N : ℕ} (a : Fin M → Fin N → F)
    (y : Fin N → NumberField.RingOfIntegers F) :
    phiMap a (coordVec (F := F) y) =
      fun i => coord (F := F) (NumberField.mixedEmbedding F
        (∑ j, a i j * ((y j : NumberField.RingOfIntegers F) : F))) := by
  funext i
  simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, coordVec]
  calc ∑ j, mulCoord (a i j) (coord (F := F)
          (NumberField.mixedEmbedding F ((y j : NumberField.RingOfIntegers F) : F)))
      = ∑ j, coord (F := F) (NumberField.mixedEmbedding F (a i j) *
          NumberField.mixedEmbedding F ((y j : NumberField.RingOfIntegers F) : F)) :=
        Finset.sum_congr rfl (fun j _ => mulCoord_apply_coord (F := F) (a i j) _)
    _ = coord (F := F) (∑ j, NumberField.mixedEmbedding F (a i j) *
          NumberField.mixedEmbedding F ((y j : NumberField.RingOfIntegers F) : F)) :=
        (coord_sum _).symm
    _ = coord (F := F) (NumberField.mixedEmbedding F
          (∑ j, a i j * ((y j : NumberField.RingOfIntegers F) : F))) := by
        congr 1
        rw [map_sum]
        exact Finset.sum_congr rfl (fun j _ => (map_mul (NumberField.mixedEmbedding F) _ _).symm)

lemma coordVec_zero {N : ℕ} :
    coordVec (F := F) (0 : Fin N → NumberField.RingOfIntegers F) = 0 := by
  funext j k
  simp only [coordVec, Pi.zero_apply, map_zero, coord]
  simp

lemma coordVec_add {N : ℕ} (x y : Fin N → NumberField.RingOfIntegers F) :
    coordVec (F := F) (x + y) = coordVec (F := F) x + coordVec (F := F) y := by
  funext j k
  simp only [coordVec, Pi.add_apply, map_add, coord, Finsupp.add_apply]

lemma coordVec_zsmul {N : ℕ} (n : ℤ) (x : Fin N → NumberField.RingOfIntegers F) :
    coordVec (F := F) (n • x) = n • coordVec (F := F) x := by
  funext j k
  simp only [coordVec, Pi.smul_apply, coord, map_zsmul, Finsupp.smul_apply]

/-- The coordinate model of the lattice `(𝓞 F)^N ⊆ E^N`. -/
noncomputable def latL (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Submodule ℤ (CoordSpace F N) :=
  Submodule.span ℤ (Set.range (coordVec (F := F) (N := N)))

/-- The lattice `(𝓞 F)^N`, in coordinates, is exactly the range of `coordVec`. -/
lemma latL_eq_range {N : ℕ} :
    (latL F N : Set (CoordSpace F N)) = Set.range (coordVec (F := F) (N := N)) := by
  let P : Submodule ℤ (CoordSpace F N) :=
    { carrier := Set.range (coordVec (F := F) (N := N))
      zero_mem' := ⟨0, coordVec_zero (F := F)⟩
      add_mem' := by
        intro x y hx hy
        obtain ⟨u, rfl⟩ := hx
        obtain ⟨v, rfl⟩ := hy
        exact ⟨u + v, coordVec_add u v⟩
      smul_mem' := by
        intro n x hx
        obtain ⟨u, rfl⟩ := hx
        exact ⟨n • u, coordVec_zsmul n u⟩ }
  have hP : (P : Set (CoordSpace F N)) = Set.range (coordVec (F := F) (N := N)) := rfl
  rw [latL, ← hP]
  exact congrArg (fun Q : Submodule ℤ (CoordSpace F N) => (Q : Set (CoordSpace F N)))
    (Submodule.span_eq P)

/-- The kernel lattice is the intersection of the lattice `(𝓞 F)^N` with the kernel of `phiMap`. -/
theorem mem_kerLattice_iff {M N : ℕ} (a : Fin M → Fin N → F) (x : CoordSpace F N) :
    x ∈ kerLattice (F := F) a ↔ x ∈ latL F N ∧ phiMap a x = 0 := by
  constructor
  · intro hx
    refine ⟨Submodule.span_mono (Set.image_subset_range _ _) hx, ?_⟩
    have hgen : ∀ y ∈ coordVec (F := F) '' kerVecs (F := F) a, phiMap a y = 0 := by
      rintro y ⟨z, hz, rfl⟩
      rw [phiMap_coordVec]
      funext i
      rw [hz i, map_zero, coord_zero]
      simp
    have hle : Submodule.span ℤ (coordVec (F := F) '' kerVecs (F := F) a) ≤
        (LinearMap.ker (phiMap a)).restrictScalars ℤ :=
      Submodule.span_le.mpr (fun y hy => by
        rw [SetLike.mem_coe]
        exact hgen y hy)
    exact LinearMap.mem_ker.mp (hle hx)
  · rintro ⟨hxlat, hxker⟩
    have hx' : x ∈ Set.range (coordVec (F := F) (N := N)) := by
      rw [← latL_eq_range]
      exact hxlat
    obtain ⟨y, rfl⟩ := hx'
    rw [phiMap_coordVec] at hxker
    refine Submodule.subset_span ⟨y, fun i => ?_, rfl⟩
    exact coord_mixedEmbedding_eq_zero (congrFun hxker i)

end Work.BW

end

/- SOURCE: Submission.Work.BW.kcb_lat_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Vocabulary for the sharp Bombieri–Vaaler kernel-lattice bound

This file fixes the objects used by the proof of `Work.BW.kcb_kernel_family`.

We work in the *Euclidean coordinate model* `kcbE F N = EuclideanSpace ℝ (Fin N × index F)` of
`(KE F)^N`, where `KE F = NumberField.mixedEmbedding.euclidean.mixedSpace F` is the Euclidean mixed
space.  The existing definitions `Work.BW.intLatE F N` (the integral lattice `(𝓞 F)^N`),
`Work.BW.PhiE a` (the matrix of the linear map given by the rows `a i`, in the orthonormal basis)
and `Work.BW.PhiMat a` live in this model.

The objects introduced here:

* `kcbEquiv F N` : the `ℝ`-linear coordinate equivalence between `kcbE F N` and the product model
  `Fin N → KE F`.  All covolume computations for *product* lattices are done on the product model
  (where `Submodule.pi` and `Work.BW.sieg2_covolume_pi` apply) and transported back.
* `kcbIdealE I` : the image of a fractional ideal `I` of `𝓞 F` in the Euclidean mixed space `KE F`.
* `kcbIdealProd I` : the product of the images of a family `I : Fin M → (FractionalIdeal (𝓞 F)⁰ F)ˣ`
  in `Fin M → KE F`.
* `kcbIdealCoord I` : the same lattice transported to the coordinate model `kcbE F M`.
* `kcbRowIdeal a i` : the fractional ideal generated by the entries of the `i`-th row of `a`.
-/

set_option synthInstance.maxSize 1000

open NumberField MeasureTheory
open scoped Classical nonZeroDivisors

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The Euclidean coordinate model `ℝ^{[F:ℚ]·N}` of `(KE F)^N`. -/
abbrev kcbE (F : Type*) [Field F] [NumberField F] (N : ℕ) :=
  EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)

/-- The `ℝ`-linear coordinate equivalence between the Euclidean coordinate model `kcbE F N` and
the product model `Fin N → KE F`. -/
def kcbEquiv (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    kcbE F N ≃ₗ[ℝ] (Fin N → KE F) :=
  ((WithLp.linearEquiv 2 ℝ (Fin N × NumberField.mixedEmbedding.index F → ℝ)).trans
      (LinearEquiv.curry ℝ ℝ (Fin N) (NumberField.mixedEmbedding.index F))).trans
    (LinearEquiv.piCongrRight fun _ : Fin N =>
      (WithLp.linearEquiv 2 ℝ (NumberField.mixedEmbedding.index F → ℝ)).symm.trans
        ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr.symm.toLinearEquiv))


/-- The coordinate equivalence between the Euclidean model `kcbE F N` and the plain coordinate
space `CoordSpace F N = Fin N → (index F → ℝ)`. -/
def kcbIso (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    kcbE F N ≃ₗ[ℝ] CoordSpace F N :=
  (WithLp.linearEquiv 2 ℝ (Fin N × NumberField.mixedEmbedding.index F → ℝ)).trans
    (LinearEquiv.curry ℝ ℝ (Fin N) (NumberField.mixedEmbedding.index F))

/-- The product measure instance for `Fin N → KE F`, made explicit so that the (expensive)
generic instance search is not triggered at every use site. -/
instance kcbMeasureSpacePi (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    MeasureSpace (Fin N → KE F) :=
  MeasureTheory.MeasureSpace.pi

/-- The image of a fractional ideal of `𝓞 F` in the Euclidean mixed space. -/
def kcbIdealE (I : (FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)ˣ) : Submodule ℤ (KE F) :=
  ZLattice.comap ℝ (NumberField.mixedEmbedding.idealLattice F I)
    (NumberField.mixedEmbedding.euclidean.toMixed F).toLinearMap

/-- The product of the images in `KE F` of a family of fractional ideals, as a submodule of
`Fin M → KE F`. -/
def kcbIdealProd {M : ℕ} (I : Fin M → (FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)ˣ) :
    Submodule ℤ (Fin M → KE F) :=
  Submodule.pi Set.univ fun i => kcbIdealE (F := F) (I i)

/-- The product of the images of a family of fractional ideals, transported to the Euclidean
coordinate model. -/
def kcbIdealCoord {M : ℕ}
    (I : Fin M → (FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)ˣ) :
    Submodule ℤ (kcbE F M) :=
  ZLattice.comap ℝ (kcbIdealProd (F := F) I) (kcbEquiv F M).toLinearMap

/-- The fractional ideal generated by the entries of the `i`-th row of `a`. -/
def kcbRowIdeal {M N : ℕ} (a : Fin M → Fin N → F) (hne : ∀ i, a i ≠ 0) (i : Fin M) :
    (FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.spanFinset (R₁ := NumberField.RingOfIntegers F) (K := F) Finset.univ (a i))
    (by
      rw [FractionalIdeal.spanFinset_ne_zero]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (hne i)
      exact ⟨j, Finset.mem_univ j, hj⟩)

@[simp]
theorem kcbRowIdeal_coe {M N : ℕ} (a : Fin M → Fin N → F) (hne : ∀ i, a i ≠ 0) (i : Fin M) :
    ((kcbRowIdeal a hne i : (FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)ˣ) :
      FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
      = FractionalIdeal.spanFinset (R₁ := NumberField.RingOfIntegers F) (K := F) Finset.univ (a i) := rfl

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.pi_span_top -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If each `L i` is a `ℤ`-submodule of `E` whose `ℝ`-span is all of `E`, then the
`ℝ`-span of the product `Submodule.pi Set.univ L ⊆ (ι → E)` is all of `ι → E`.

This is used to reduce statements about a product of `ℤ`-lattices (each spanning `E` over `ℝ`)
to statements about the whole product `ι → E`. -/
theorem pi_span_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (L : ι → Submodule ℤ E)
    (h : ∀ i, Submodule.span ℝ (L i : Set E) = ⊤) :
    Submodule.span ℝ (Submodule.pi Set.univ L : Set (ι → E)) = ⊤ := by
  classical
  apply le_antisymm le_top
  -- The product of the `ℝ`-spans is everything.
  have hpi : Submodule.pi Set.univ (fun i => Submodule.span ℝ (L i : Set E)) = ⊤ := by
    have hfun : (fun i => Submodule.span ℝ (L i : Set E)) =
        (fun _ : ι => (⊤ : Submodule ℝ E)) := funext h
    rw [hfun, Submodule.pi_top]
  rw [← hpi]
  -- The product is the supremum of the coordinate images.
  rw [← Submodule.iSup_map_single (R := ℝ) (φ := fun _ : ι => E)
        (p := fun i => Submodule.span ℝ (L i : Set E))]
  apply iSup_le
  intro i
  -- Each coordinate image of `span ℝ (L i)` lands in the span of `pi univ L`.
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  intro x hx
  change (LinearMap.single ℝ (fun _ : ι => E) i) x ∈ Submodule.span ℝ ↑(Submodule.pi Set.univ L)
  apply Submodule.subset_span
  change Pi.single i x ∈ Submodule.pi Set.univ L
  rw [Submodule.mem_pi]
  intro j _
  rcases eq_or_ne j i with rfl | hne
  · rw [Pi.single_eq_same]; exact hx
  · rw [Pi.single_eq_of_ne hne]; exact (L j).zero_mem

end Work.BW

end

/- SOURCE: Submission.Work.BW.covolume_prod -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

/-!
# Covolume of a `ℤ`-lattice in a product, and the kernel/image decomposition

Let `E₁`, `E₂` be finite-dimensional real inner product spaces and `L ⊆ E₁ × E₂` a full
`ℤ`-lattice.  Let `Λ = {x | (x,0) ∈ L}` (the "kernel" of the second projection) and
`M = {y | ∃ x, (x,y) ∈ L}` (its "image"), both assumed to be full `ℤ`-lattices as well.  Then

  `covolume L = covolume Λ * covolume M`.

This is the multiplicativity of the covolume along the split short exact sequence
`0 → Λ → L → M → 0`.  The proof is geometric and explicit: if `D_Λ ⊆ E₁` and `D_M ⊆ E₂` are
fundamental domains of `Λ` and `M`, and `σ : M → E₁` is any section of the second projection
(`(σ m, m) ∈ L` for all `m ∈ M`), then `D_Λ ×ˢ D_M` is a fundamental domain of `L` in `E₁ × E₂`:
given `(x,y)` reduce `y` modulo `M`, then reduce `x - σ m₀` modulo `Λ`, and the representative is
unique.  Since the volume on `E₁ × E₂` is the product of the volumes, the covolume — being the
volume of a fundamental domain — factorises.
-/

namespace Work.BW

open MeasureTheory

/-- Pointwise uniqueness of the representative of `x` in the `ZSpan` fundamental domain attached
to a `ℤ`-basis `b` of a full `ℤ`-lattice `L`: for every `x : E` there is exactly one `v : L` with
`v +ᵥ x` in the fundamental domain of the basis `b` read off in `E`. -/
theorem existsUnique_vadd_mem_fundamentalDomain_ofZLatticeBasis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L) (x : E) :
    ∃! v : L, v +ᵥ x ∈ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ) := by
  have hspan : Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ)) = L :=
    Module.Basis.ofZLatticeBasis_span ℝ L b
  obtain ⟨v₀, hv₀, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ) x
  have hv0L : (v₀ : E) ∈ L := hspan.le v₀.2
  refine ⟨⟨v₀, hv0L⟩, ?_, ?_⟩
  · show (⟨(v₀ : E), hv0L⟩ : L) +ᵥ x ∈ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
    rw [Submodule.vadd_def]
    exact hv₀
  · rintro ⟨v, hvL⟩ hv
    have hv' : (v : E) ∈ Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ)) := hspan.ge hvL
    have h : (⟨v, hv'⟩ : Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ))) +ᵥ x
        ∈ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ) := by
      rw [Submodule.vadd_def] at hv ⊢
      exact hv
    have this := huniq ⟨v, hv'⟩ h
    have h2 : (v : E) = (v₀ : E) :=
      congrArg (fun w : ↥(Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ))) => (w : E)) this
    exact Subtype.ext h2

theorem covolume_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
      [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
      [MeasurableSpace E₂] [BorelSpace E₂]
    (L : Submodule ℤ (E₁ × E₂)) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    (Λ : Submodule ℤ E₁) (hΛ : ∀ x : E₁, x ∈ Λ ↔ (x, 0) ∈ L) [DiscreteTopology ↥Λ]
      [IsZLattice ℝ Λ]
    (M : Submodule ℤ E₂) (hM : ∀ y : E₂, y ∈ M ↔ ∃ x : E₁, (x, y) ∈ L)
      [DiscreteTopology ↥M] [IsZLattice ℝ M] :
    ZLattice.covolume L = ZLattice.covolume Λ * ZLattice.covolume M := by
  classical
  -- `ℤ`-bases of the kernel and the image, and the associated fundamental domains.
  let bΛ := Module.Free.chooseBasis ℤ Λ
  let bM := Module.Free.chooseBasis ℤ M
  let DΛ : Set E₁ := ZSpan.fundamentalDomain (bΛ.ofZLatticeBasis ℝ)
  let DM : Set E₂ := ZSpan.fundamentalDomain (bM.ofZLatticeBasis ℝ)
  have huniqΛ : ∀ x : E₁, ∃! v : Λ, v +ᵥ x ∈ DΛ :=
    fun x => existsUnique_vadd_mem_fundamentalDomain_ofZLatticeBasis bΛ x
  have huniqM : ∀ y : E₂, ∃! v : M, v +ᵥ y ∈ DM :=
    fun y => existsUnique_vadd_mem_fundamentalDomain_ofZLatticeBasis bM y
  -- A section `σ` of the second projection `L → M`.
  let σ : M → E₁ := fun m => Classical.choose ((hM (m : E₂)).mp m.2)
  have hσ : ∀ m : M, (σ m, (m : E₂)) ∈ L :=
    fun m => Classical.choose_spec ((hM (m : E₂)).mp m.2)
  -- `DΛ ×ˢ DM` is a fundamental domain of `L`.
  have huniqL : ∀ z : E₁ × E₂, ∃! g : L, g +ᵥ z ∈ DΛ ×ˢ DM := by
    rintro ⟨x, y⟩
    obtain ⟨m₀, hm₀, huniq_m⟩ := huniqM y
    obtain ⟨l₀, hl₀, huniq_l⟩ := huniqΛ (σ m₀ + x)
    have hmem : (((l₀ : E₁) + σ m₀), (m₀ : E₂)) ∈ L := by
      have h1 : ((l₀ : E₁), (0 : E₂)) ∈ L := (hΛ (l₀ : E₁)).mp l₀.2
      have h2 : (σ m₀, (m₀ : E₂)) ∈ L := hσ m₀
      have := add_mem h1 h2
      simpa using this
    refine ⟨⟨((l₀ : E₁) + σ m₀, (m₀ : E₂)), hmem⟩, ?_, ?_⟩
    · show ((((l₀ : E₁) + σ m₀, (m₀ : E₂)) : E₁ × E₂) + (x, y)) ∈ DΛ ×ˢ DM
      rw [Set.mem_prod]
      constructor
      · show ((l₀ : E₁) + σ m₀) + x ∈ DΛ
        rw [add_assoc]; exact hl₀
      · exact hm₀
    · rintro ⟨⟨a, b⟩, hab⟩ hab_mem
      have hab' : ((a, b) : E₁ × E₂) + (x, y) ∈ DΛ ×ˢ DM := by
        rwa [Submodule.vadd_def] at hab_mem
      have h1 : a + x ∈ DΛ := hab'.1
      have h2 : b + y ∈ DM := hab'.2
      have hbM : b ∈ M := (hM b).mpr ⟨a, hab⟩
      have hb_eq : (⟨b, hbM⟩ : M) = m₀ := by
        apply huniq_m
        show (⟨b, hbM⟩ : M) +ᵥ y ∈ DM
        rw [Submodule.vadd_def]
        exact h2
      have hb : b = (m₀ : E₂) := congrArg (fun w : M => (w : E₂)) hb_eq
      have hker : a - σ m₀ ∈ Λ := by
        rw [hΛ]
        have hsub : (a - σ m₀, (0 : E₂)) = (a, b) - (σ m₀, (m₀ : E₂)) := by
          ext <;> simp [hb]
        rw [hsub]
        exact sub_mem hab (hσ m₀)
      have hl_eq : (⟨a - σ m₀, hker⟩ : Λ) = l₀ := by
        apply huniq_l
        show (a - σ m₀) + (σ m₀ + x) ∈ DΛ
        have h : a - σ m₀ + (σ m₀ + x) = a + x := by rw [← add_assoc, sub_add_cancel]
        rw [h]; exact h1
      have ha : a = (l₀ : E₁) + σ m₀ :=
        sub_eq_iff_eq_add.mp (congrArg (fun w : Λ => (w : E₁)) hl_eq)
      exact Subtype.ext (Prod.ext ha hb)
  haveI : Measure.IsAddHaarMeasure (volume : Measure (E₁ × E₂)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hmeasΛ : MeasurableSet DΛ := ZSpan.fundamentalDomain_measurableSet (bΛ.ofZLatticeBasis ℝ)
  have hmeasM : MeasurableSet DM := ZSpan.fundamentalDomain_measurableSet (bM.ofZLatticeBasis ℝ)
  have hmeas : MeasurableSet (DΛ ×ˢ DM) := hmeasΛ.prod hmeasM
  have hfundL : IsAddFundamentalDomain L (DΛ ×ˢ DM) volume :=
    IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet huniqL
  have hfundΛ : IsAddFundamentalDomain Λ DΛ volume := ZLattice.isAddFundamentalDomain bΛ volume
  have hfundM : IsAddFundamentalDomain M DM volume := ZLattice.isAddFundamentalDomain bM volume
  -- The covolume is the volume of any fundamental domain.
  have hcovL : ZLattice.covolume L = volume.real (DΛ ×ˢ DM) :=
    ZLattice.covolume_eq_measure_fundamentalDomain L volume hfundL
  have hcovΛ : ZLattice.covolume Λ = volume.real DΛ :=
    ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hfundΛ
  have hcovM : ZLattice.covolume M = volume.real DM :=
    ZLattice.covolume_eq_measure_fundamentalDomain M volume hfundM
  -- The volume is multiplicative on products of sets.
  have hvol : volume.real (DΛ ×ˢ DM) = volume.real DΛ * volume.real DM := by
    rw [Measure.volume_eq_prod E₁ E₂, measureReal_prod_prod]
  rw [hcovL, hcovΛ, hcovM, hvol]

end Work.BW

end

/- SOURCE: Submission.Work.BW.pi_existsUnique_vadd_mem_fundamentalDomain -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Product form of the pointwise fundamental-domain reduction: for a finite family of full
`ℤ`-lattices `L i ⊆ E`, each equipped with a `ℤ`-basis `b i`, and a point `x : ι → E`, there is
exactly one element `g` of the product lattice `∏ i, L i` such that `g +ᵥ x` lies in the product
of the fundamental domains of the individual bases.  This is the coordinatewise
`existsUnique_vadd_mem_fundamentalDomain_ofZLatticeBasis`, assembled over the index type. -/
theorem pi_existsUnique_vadd_mem_fundamentalDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (L : ι → Submodule ℤ E)
    [∀ i, DiscreteTopology (L i)] [∀ i, IsZLattice ℝ (L i)]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (b : ∀ i, Module.Basis (κ i) ℤ (L i)) (x : ι → E) :
    ∃! g : ↥(Submodule.pi Set.univ L), g +ᵥ x ∈ Set.pi Set.univ
      (fun i => ZSpan.fundamentalDomain ((b i).ofZLatticeBasis ℝ)) := by
  classical
  have h : ∀ i, ∃! v : L i, v +ᵥ x i ∈ ZSpan.fundamentalDomain ((b i).ofZLatticeBasis ℝ) :=
    fun i => existsUnique_vadd_mem_fundamentalDomain_ofZLatticeBasis (b i) (x i)
  let v : ∀ i, L i := fun i => (h i).choose
  have hv : ∀ i, v i +ᵥ x i ∈ ZSpan.fundamentalDomain ((b i).ofZLatticeBasis ℝ) :=
    fun i => (h i).choose_spec.1
  have huniq : ∀ i (y : L i),
      y +ᵥ x i ∈ ZSpan.fundamentalDomain ((b i).ofZLatticeBasis ℝ) → y = v i :=
    fun i => (h i).choose_spec.2
  let g₀ : ↥(Submodule.pi Set.univ L) := ⟨fun i => v i, by
    rw [Submodule.mem_pi]; intro i _; exact (v i).2⟩
  refine ⟨g₀, ?_, ?_⟩
  · show g₀ +ᵥ x ∈ Set.pi Set.univ (fun i => ZSpan.fundamentalDomain ((b i).ofZLatticeBasis ℝ))
    rw [Set.mem_pi]
    intro i _
    exact hv i
  · intro g hg
    apply Subtype.ext
    funext i
    have hgi : (g : ι → E) i ∈ L i := by
      have hgg := g.2
      rw [Submodule.mem_pi] at hgg
      exact hgg i trivial
    have h1 : (g +ᵥ x) i ∈ ZSpan.fundamentalDomain ((b i).ofZLatticeBasis ℝ) := by
      have hg' := hg
      rw [Set.mem_pi] at hg'
      exact hg' i trivial
    have h2 : ((⟨(g : ι → E) i, hgi⟩ : L i)) +ᵥ x i
        ∈ ZSpan.fundamentalDomain ((b i).ofZLatticeBasis ℝ) := by
      rw [Submodule.vadd_def]
      rw [Submodule.vadd_def] at h1
      exact h1
    have := huniq i ⟨(g : ι → E) i, hgi⟩ h2
    exact congrArg (fun w : L i => (w : E)) this

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_covolume_pi -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Covolume of a product of `ℤ`-lattices

Let `L i` (`i : ι`, `ι` finite) be full `ℤ`-lattices in a finite-dimensional real inner product
space `E`.  Then the product lattice `∏ i, L i ⊆ ι → E` (Mathlib's `Submodule.pi Set.univ L`) is
again a full `ℤ`-lattice, and its covolume is the product of the covolumes of the factors:

  `covolume (∏ i, L i) = ∏ i, covolume (L i)`.

This is the `ι`-ary form of the multiplicativity of the covolume for split products (the binary
case is `Work.BW.covolume_prod`).

Proof outline.  For each `i` choose a `ℤ`-basis `b i` of `L i` and let
`F i := ZSpan.fundamentalDomain ((b i).ofZLatticeBasis ℝ) ⊆ E` be the associated fundamental
domain, so that `covolume (L i) = volume.real (F i)`.

* Each point `x : ι → E` has a *unique* representative modulo `L i` inside `F i`; hence
  `F := ∏ i, F i` is an additive fundamental domain of `∏ i, L i` in `ι → E`
  (`Work.BW.pi_existsUnique_vadd_mem_fundamentalDomain` and
  `MeasureTheory.IsAddFundamentalDomain.mk'`).  The product lattice spans `ι → E` over `ℝ`
  (`Work.BW.pi_span_top`), so `IsZLattice` applies and the covolume is the volume of `F`.
* The volume on `ι → E` *is* the product measure: `MeasureTheory.volume_pi` holds by `rfl`.  So
  `volume.real (∏ i, F i) = ∏ i, volume.real (F i)` by `Measure.pi_pi` and
  `ENNReal.toReal_prod`.

Note that the `volumes` are not finite, so one cannot use a finiteness argument: the identity
`Measure.real (pi univ F) = ∏ i, Measure.real (F i)` is proved by `ENNReal.toReal_prod`, which
needs no finiteness hypothesis.
-/

set_option linter.style.haveILetI false

open MeasureTheory

namespace Work.BW

theorem sieg2_covolume_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (L : ι → Submodule ℤ E)
    [∀ i, DiscreteTopology (L i)] [∀ i, IsZLattice ℝ (L i)]
    [DiscreteTopology ↥(Submodule.pi Set.univ L)] :
    ZLattice.covolume (Submodule.pi Set.univ L) = ∏ i, ZLattice.covolume (L i) := by
  classical
  -- The product lattice spans the whole space over `ℝ`, hence is a full `ℤ`-lattice.
  haveI : IsZLattice ℝ (Submodule.pi Set.univ L) :=
    ⟨pi_span_top L fun i => (inferInstance : IsZLattice ℝ (L i)).span_top⟩
  -- A `ℤ`-basis of each factor and the attached `ZSpan` fundamental domain.
  let b : ∀ i, Module.Basis (Module.Free.ChooseBasisIndex ℤ (L i)) ℤ (L i) :=
    fun i => Module.Free.chooseBasis ℤ (L i)
  let F : ι → Set E := fun i => ZSpan.fundamentalDomain ((b i).ofZLatticeBasis ℝ)
  have hF : ∀ i, IsAddFundamentalDomain ↥(L i) (F i) (volume : Measure E) :=
    fun i => ZLattice.isAddFundamentalDomain (b i) volume
  -- The product of the fundamental domains is a fundamental domain of the product lattice.
  have huniq : ∀ x : ι → E, ∃! g : ↥(Submodule.pi Set.univ L), g +ᵥ x ∈ Set.pi Set.univ F :=
    fun x => pi_existsUnique_vadd_mem_fundamentalDomain L b x
  have hmeas : MeasurableSet (Set.pi Set.univ F) :=
    MeasurableSet.pi Set.countable_univ fun i _ =>
      ZSpan.fundamentalDomain_measurableSet ((b i).ofZLatticeBasis ℝ)
  have hprod : IsAddFundamentalDomain ↥(Submodule.pi Set.univ L) (Set.pi Set.univ F)
      (volume : Measure (ι → E)) :=
    IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet huniq
  -- The covolume is the volume of any fundamental domain.
  have hcov : ZLattice.covolume (Submodule.pi Set.univ L)
      = (volume : Measure (ι → E)).real (Set.pi Set.univ F) :=
    ZLattice.covolume_eq_measure_fundamentalDomain (Submodule.pi Set.univ L) volume hprod
  -- `volume` on `ι → E` is the product measure, and `real` commutes with the product.
  have hreal : (volume : Measure (ι → E)).real (Set.pi Set.univ F)
      = ∏ i, (volume : Measure E).real (F i) := by
    rw [Measure.real, volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
    simp [Measure.real]
  have hfac : ∀ i, (volume : Measure E).real (F i) = ZLattice.covolume (L i) := fun i =>
    (ZLattice.covolume_eq_measure_fundamentalDomain (L i) volume (hF i)).symm
  rw [hcov, hreal]
  exact Finset.prod_congr rfl fun i _ => hfac i

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_denom_tuple -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Clearing denominators in a finite tuple in a number field

Given a finite family `a : Fin n → F` of elements of a number field `F`, there is a
nonzero element `d` of the ring of integers `𝓞 F` which clears all denominators at
once: `d * a j ∈ 𝓞 F` for every `j`.

This is the statement that `F` is the fraction field of `𝓞 F`, together with the
standard "clear denominators of a finite family" construction
(`IsLocalization.exist_integer_multiples`).
-/

namespace Work.BW

open NumberField

theorem sieg2_denom_tuple {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (a : Fin n → F) :
    ∃ d : NumberField.RingOfIntegers F, d ≠ 0 ∧
      ∃ b : Fin n → NumberField.RingOfIntegers F,
        ∀ j, ((b j : NumberField.RingOfIntegers F) : F) = (d : F) * a j := by
  classical
  -- `F` is the fraction field of its ring of integers, so finitely many denominators
  -- can be cleared simultaneously.
  obtain ⟨d, hd⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) Finset.univ a
  -- `hd j` states that `(d : 𝓞 F) • a j` lies in the image of `𝓞 F → F`.
  have hd' : ∀ j : Fin n, ∃ c : 𝓞 F,
      algebraMap (𝓞 F) F c = (d : 𝓞 F) • a j :=
    fun j => RingHom.mem_rangeS.mp (hd j (Finset.mem_univ j))
  choose b hb using hd'
  refine ⟨d, ?_, b, ?_⟩
  · exact mem_nonZeroDivisors_iff_ne_zero.mp d.2
  · intro j
    rw [RingOfIntegers.coe_eq_algebraMap, hb j, Algebra.smul_def]

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_spanFinset_mul_spanSingleton -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Multiplying a principal fractional ideal `spanSingleton S x` by the fractional ideal
`spanFinset R s f` generated by the image of `f` gives the fractional ideal generated by
the image of `fun i => x * f i`. -/
theorem spanSingleton_mul_spanFinset {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {ι : Type*} (s : Finset ι) (f : ι → K) (x : K) :
    FractionalIdeal.spanSingleton (nonZeroDivisors R) x * FractionalIdeal.spanFinset R s f
      = FractionalIdeal.spanFinset R s (fun i => x * f i) := by
  rw [← FractionalIdeal.coeToSubmodule_inj, FractionalIdeal.coe_mul,
    FractionalIdeal.coe_spanSingleton, FractionalIdeal.spanFinset_coe,
    FractionalIdeal.spanFinset_coe, Submodule.span_mul_span]
  congr 1
  rw [Set.singleton_mul, Set.image_image]

theorem sieg2_spanFinset_mul_spanSingleton {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (a : Fin n → F) (b : Fin n → NumberField.RingOfIntegers F)
    (d : NumberField.RingOfIntegers F)
    (hb : ∀ j, ((b j : NumberField.RingOfIntegers F) : F) = (d : F) * a j) :
    FractionalIdeal.spanFinset (NumberField.RingOfIntegers F) Finset.univ a *
        FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers F)) (d : F)
      = FractionalIdeal.spanFinset (NumberField.RingOfIntegers F) Finset.univ
          (fun j => ((b j : NumberField.RingOfIntegers F) : F)) := by
  rw [mul_comm]
  rw [spanSingleton_mul_spanFinset]
  rw [show (fun i => (d : F) * a i) =
      (fun j => ((b j : NumberField.RingOfIntegers F) : F)) from
    funext (fun j => (hb j).symm)]

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_spanFinset_integral_eq_coeIdeal -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The fractional ideal generated by the images in `F` of the integral elements `b j`
equals the integral ideal spanned by the `b j`, regarded as a fractional ideal. -/
theorem sieg2_spanFinset_integral_eq_coeIdeal {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (b : Fin n → NumberField.RingOfIntegers F) :
    FractionalIdeal.spanFinset (NumberField.RingOfIntegers F) Finset.univ
        (fun j => ((b j : NumberField.RingOfIntegers F) : F))
      = ((Ideal.span (Set.range b) : Ideal (NumberField.RingOfIntegers F)) :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) := by
  rw [← FractionalIdeal.coeToSubmodule_inj]
  rw [FractionalIdeal.spanFinset_coe, FractionalIdeal.coe_coeIdeal,
    IsLocalization.coeSubmodule_span]
  congr 1
  ext x
  simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_finprod_iSup_scaling -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The Siegel/Bombieri coordinate sup, scaled by an algebraic integer `d`

For a number field `F`, a tuple `a : Fin n → F` and a tuple `b : Fin n → 𝓞 F` with
`(b j : F) = (d : F) * a j` for a nonzero algebraic integer `d`, the finite places' supremum
of the `v`-adic absolute values scales by `v d`:

`∏ᶠ v, (⨆ j, v (a j)) = (∏ᶠ v, v (d : F))⁻¹ * ∏ᶠ v, (⨆ j, v ((b j : 𝓞 F) : F))`.

The substance is the pointwise identity `⨆ j, v (b j) = v d * ⨆ j, v (a j)` (`v` is
multiplicative and `v d ≥ 0`, so multiplication by `v d` commutes with the finite supremum),
together with the fact that all three `finprod`s have finite multiplicative support. The
latter is the only non-formal input: `fun v ↦ v (a j)` has finite multiplicative support only
for `a j ≠ 0`, so the supremum has to be recognised as the maximum over the *nonzero* entries.
-/

namespace Work.BW

open NumberField

set_option linter.style.haveILetI false

/-- For a tuple `a : Fin n → F` with a nonzero entry, the function
`v ↦ ⨆ j, v (a j)` on the finite places has finite multiplicative support.

Indeed, away from finitely many places every nonzero `a j` is a `v`-adic unit and every zero
entry contributes `0 ≤ 1` to the supremum, so the supremum is `1` there. -/
theorem hasFiniteMulSupport_iSup_finitePlace {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (a : Fin n → F) (h : ∃ j, a j ≠ 0) :
    Function.HasFiniteMulSupport (fun v : NumberField.FinitePlace F => ⨆ j : Fin n, v (a j)) := by
  classical
  obtain ⟨j0, hj0⟩ := h
  haveI : Nonempty (Fin n) := ⟨j0⟩
  -- the set of indices carrying a nonzero entry
  set s : Finset (Fin n) := Finset.univ.filter (fun j => a j ≠ 0) with hs_def
  have hs : s.Nonempty := ⟨j0, by simp [hs_def, hj0]⟩
  have hmem : ∀ j : Fin n, a j ≠ 0 → j ∈ s := fun j hj => by simp [hs_def, hj]
  -- the full supremum is the maximum over the nonzero entries
  have hptSa : ∀ v : NumberField.FinitePlace F,
      (⨆ j : Fin n, v (a j)) = s.sup' hs (fun j => v (a j)) := by
    intro v
    refine le_antisymm ?_ ?_
    · refine ciSup_le (fun j => ?_)
      by_cases haj : a j = 0
      · rw [haj, map_zero]
        exact le_trans (AbsoluteValue.nonneg v.1 (a j0))
          (Finset.le_sup' (fun j => v (a j)) (hmem j0 hj0))
      · exact Finset.le_sup' (fun j => v (a j)) (hmem j haj)
    · refine Finset.sup'_le hs _ (fun j hj => ?_)
      exact le_ciSup (f := fun j : Fin n => v (a j)) (Set.finite_range _).bddAbove j
  have hf1 : Function.HasFiniteMulSupport
      (fun v : NumberField.FinitePlace F => s.sup' hs (fun j => v (a j))) := by
    refine Function.HasFiniteMulSupport.sup' s (fun j hj => ?_) hs
    exact NumberField.FinitePlace.hasFiniteMulSupport (by simpa [hs_def] using hj : a j ≠ 0)
  rw [show (fun v : NumberField.FinitePlace F => ⨆ j : Fin n, v (a j))
        = (fun v => s.sup' hs (fun j => v (a j))) from funext hptSa]
  exact hf1

theorem sieg2_finprod_iSup_scaling {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (a : Fin n → F) (b : Fin n → NumberField.RingOfIntegers F)
    (d : NumberField.RingOfIntegers F) (hd : d ≠ 0) (h : ∃ j, a j ≠ 0)
    (hb : ∀ j, ((b j : NumberField.RingOfIntegers F) : F) = (d : F) * a j) :
    (∏ᶠ v : NumberField.FinitePlace F, (⨆ j : Fin n, v (a j))) =
      (∏ᶠ v : NumberField.FinitePlace F, v (d : F))⁻¹ *
        ∏ᶠ v : NumberField.FinitePlace F,
          (⨆ j : Fin n, v ((b j : NumberField.RingOfIntegers F) : F)) := by
  classical
  -- `d` is nonzero as an element of `F`
  have hdF : (d : F) ≠ 0 := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hd
  -- the three multiplicative supports are finite
  have hfSd : Function.HasFiniteMulSupport (fun v : NumberField.FinitePlace F => v (d : F)) :=
    NumberField.FinitePlace.hasFiniteMulSupport hdF
  have hfSa : Function.HasFiniteMulSupport
      (fun v : NumberField.FinitePlace F => ⨆ j : Fin n, v (a j)) :=
    hasFiniteMulSupport_iSup_finitePlace a h
  -- pointwise identity, from multiplicativity and `0 ≤ v d`
  have hpt : ∀ v : NumberField.FinitePlace F,
      (⨆ j : Fin n, v ((b j : NumberField.RingOfIntegers F) : F))
        = v (d : F) * ⨆ j : Fin n, v (a j) := by
    intro v
    have hmul : ∀ j : Fin n,
        v ((b j : NumberField.RingOfIntegers F) : F) = v (d : F) * v (a j) := by
      intro j; rw [hb j, map_mul]
    rw [show (⨆ j : Fin n, v ((b j : NumberField.RingOfIntegers F) : F))
          = (⨆ j : Fin n, v (d : F) * v (a j)) from iSup_congr hmul]
    exact (Real.mul_iSup_of_nonneg (AbsoluteValue.nonneg v.1 (d : F)) (fun j => v (a j))).symm
  -- the finprod of the `b`-supremum splits
  have hprod : (∏ᶠ v : NumberField.FinitePlace F,
        (⨆ j : Fin n, v ((b j : NumberField.RingOfIntegers F) : F)))
       = (∏ᶠ v : NumberField.FinitePlace F, v (d : F)) *
          (∏ᶠ v : NumberField.FinitePlace F, (⨆ j : Fin n, v (a j))) := by
    rw [show (∏ᶠ v : NumberField.FinitePlace F,
            (⨆ j : Fin n, v ((b j : NumberField.RingOfIntegers F) : F)))
          = ∏ᶠ v : NumberField.FinitePlace F, (v (d : F) * ⨆ j : Fin n, v (a j))
        from finprod_congr (fun v => hpt v)]
    exact finprod_mul_distrib hfSd hfSa
  have hSd_ne : (∏ᶠ v : NumberField.FinitePlace F, v (d : F)) ≠ 0 :=
    finprod_ne_zero (fun v => by
      intro hv
      exact hdF (eq_zero_of_map_eq_zero _ hv))
  rw [hprod, ← mul_assoc, inv_mul_cancel₀ hSd_ne, one_mul]

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_finprod_sup_absNorm -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The finite-place product of the sup-absolute-value of a tuple

For a number field `F` and a tuple `a : Fin n → F` with at least one nonzero entry, the product
over the finite places `v` of `F` of `⨆ j, v (a j)` equals the inverse of the absolute norm of the
fractional ideal generated by the tuple.  This is the finite half of the product formula for the
multiplicative height of a tuple, expressed through the absolute norm of a fractional ideal.

The proof clears denominators: pick `d ∈ 𝓞 F` nonzero with `b j := d * a j ∈ 𝓞 F` for all `j`
(`Work.BW.sieg2_denom_tuple`).  Then `⨆ j, v (a j) = v d⁻¹ * ⨆ j, v (b j)` and the product splits;
the two factors are evaluated by Mathlib's
`NumberField.absNorm_mul_finprod_finitePlace_eq_one` for the tuple `b` and for the singleton `d`.
On the ideal side, `spanFinset univ a * spanSingleton d = spanFinset univ b`
(`Work.BW.sieg2_spanFinset_mul_spanSingleton`) and `spanFinset univ b` is the fractional ideal
associated with the integral ideal `span (range b)`
(`Work.BW.sieg2_spanFinset_integral_eq_coeIdeal`), so multiplicativity of `absNorm` gives the
matching identity.
-/

namespace Work.BW

open NumberField

theorem sieg2_finprod_sup_absNorm {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (a : Fin n → F) (h : ∃ j, a j ≠ 0) :
    ∏ᶠ v : NumberField.FinitePlace F, (⨆ j : Fin n, v (a j)) =
      ((FractionalIdeal.absNorm
        (FractionalIdeal.spanFinset (NumberField.RingOfIntegers F) Finset.univ a) : ℚ) : ℝ)⁻¹ := by
  classical
  -- Clear denominators: `b j = d * a j` is integral for a single nonzero `d`.
  obtain ⟨d, hd, b, hb⟩ := sieg2_denom_tuple a
  have hdF : (d : F) ≠ 0 := by
    intro hc
    exact hd (IsFractionRing.injective (NumberField.RingOfIntegers F) F
      (hc.trans (map_zero (algebraMap (NumberField.RingOfIntegers F) F)).symm))
  -- The tuple `b` is nonzero, hence so is the ideal it generates.
  have hkeep := h
  obtain ⟨j0, hj0⟩ := h
  have hbj0 : b j0 ≠ 0 := by
    intro hc
    apply hj0
    have h1 : (d : F) * a j0 = 0 := by
      have hh := hb j0
      rw [hc] at hh
      simpa using hh.symm
    exact (mul_eq_zero.mp h1).resolve_left hdF
  have hbne : b ≠ 0 := Function.ne_iff.mpr ⟨j0, hbj0⟩
  -- The four quantities `A d`, `A b`, and the two finite-place products.
  have hs_raw := NumberField.absNorm_mul_finprod_finitePlace_eq_one (K := F)
      (x := fun _ : Unit => d) (by intro hh; exact hd (congrFun hh Unit.unit))
  have hprod : (∏ᶠ v : NumberField.FinitePlace F, ⨆ _ : Unit, v (d : F)) =
      ∏ᶠ v : NumberField.FinitePlace F, v (d : F) := by
    apply finprod_congr
    intro v
    exact ciSup_const
  have hs_mul : (Ideal.absNorm (Ideal.span ({d} : Set (NumberField.RingOfIntegers F))) : ℝ) *
      (∏ᶠ v : NumberField.FinitePlace F, v (d : F)) = 1 := by
    have hh := hs_raw
    rw [Set.range_const, hprod] at hh
    exact hh
  have hsingle : (∏ᶠ v : NumberField.FinitePlace F, v (d : F)) =
      (Ideal.absNorm (Ideal.span ({d} : Set (NumberField.RingOfIntegers F))) : ℝ)⁻¹ :=
    (inv_eq_of_mul_eq_one_right hs_mul).symm
  have ht_raw := NumberField.absNorm_mul_finprod_finitePlace_eq_one (K := F) (x := b) hbne
  have htuple : (∏ᶠ v : NumberField.FinitePlace F,
        ⨆ j : Fin n, v ((b j : NumberField.RingOfIntegers F) : F)) =
      (Ideal.absNorm (Ideal.span (Set.range b)) : ℝ)⁻¹ :=
    (inv_eq_of_mul_eq_one_right ht_raw).symm
  -- The ideal-theoretic side: `I * (d) = (b)`, and `absNorm` of the latter.
  have h2 := sieg2_spanFinset_mul_spanSingleton a b d hb
  have hJeq := sieg2_spanFinset_integral_eq_coeIdeal (F := F) b
  have hspanSingle : FractionalIdeal.absNorm
        (FractionalIdeal.spanSingleton (nonZeroDivisors (NumberField.RingOfIntegers F)) (d : F))
      = (Ideal.absNorm (Ideal.span ({d} : Set (NumberField.RingOfIntegers F))) : ℚ) := by
    rw [← FractionalIdeal.coeIdeal_span_singleton
        (S := nonZeroDivisors (NumberField.RingOfIntegers F)) d,
      FractionalIdeal.coeIdeal_absNorm]
  have hABQ : FractionalIdeal.absNorm
          (FractionalIdeal.spanFinset (NumberField.RingOfIntegers F) Finset.univ a) *
        (Ideal.absNorm (Ideal.span ({d} : Set (NumberField.RingOfIntegers F))) : ℚ)
      = (Ideal.absNorm (Ideal.span (Set.range b)) : ℚ) := by
    have hh := congrArg FractionalIdeal.absNorm h2
    rw [map_mul] at hh
    rw [hJeq, FractionalIdeal.coeIdeal_absNorm, hspanSingle] at hh
    exact hh
  have hABR : ((FractionalIdeal.absNorm
          (FractionalIdeal.spanFinset (NumberField.RingOfIntegers F) Finset.univ a) : ℚ) : ℝ) *
        (Ideal.absNorm (Ideal.span ({d} : Set (NumberField.RingOfIntegers F))) : ℝ)
      = (Ideal.absNorm (Ideal.span (Set.range b)) : ℝ) := by
    have hh := congrArg (fun q : ℚ => (q : ℝ)) hABQ
    simp only [Rat.cast_mul, Rat.cast_natCast] at hh
    exact hh
  have hA0 : (Ideal.absNorm (Ideal.span ({d} : Set (NumberField.RingOfIntegers F))) : ℝ) ≠ 0 := by
    intro hc
    rw [hc, zero_mul] at hs_mul
    exact zero_ne_one hs_mul
  -- Final algebra.
  rw [sieg2_finprod_iSup_scaling a b d hd hkeep hb, hsingle, htuple, inv_inv]
  rw [← hABR, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hA0, one_mul]

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_PhiE_aux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Auxiliary definitions for `sieg2_PhiE_surjective`

`psiAssemble F N` assembles coordinates indexed by `Fin N × index F` into a tuple of `N` vectors
of the Euclidean mixed space `KE F`, by expanding in the orthonormal basis
`mixedEmbedding.euclidean.stdOrthonormalBasis F`.  It is the linear isomorphism that makes the
matrix model `PhiE a` conjugate to the mixed-space model `Phi a`.
-/

open scoped Classical
open NumberField

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- Assemble coordinates `(j, c) ↦ ℝ` into a tuple of `N` vectors of the Euclidean mixed space,
expanding in the orthonormal basis `stdOrthonormalBasis F`. -/
def psiAssemble (N : ℕ) :
    (Fin N × NumberField.mixedEmbedding.index F → ℝ) →ₗ[ℝ] (Fin N → KE F) where
  toFun x := fun j =>
    ∑ c, x (j, c) • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

/-- The inverse of `psiAssemble`: the coordinates of a tuple of mixed-space vectors in the
orthonormal basis `stdOrthonormalBasis F`. -/
def psiAssembleInv (N : ℕ) :
    (Fin N → KE F) →ₗ[ℝ] (Fin N × NumberField.mixedEmbedding.index F → ℝ) where
  toFun y := fun p =>
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr (y p.1) p.2
  map_add' y z := by
    ext p
    simp only [Pi.add_apply, map_add, WithLp.ofLp_add]
  map_smul' r y := by
    ext p
    simp only [Pi.smul_apply, map_smul, WithLp.ofLp_smul, RingHom.id_apply]

@[simp]
theorem psiAssemble_apply (N : ℕ)
    (x : Fin N × NumberField.mixedEmbedding.index F → ℝ) (j : Fin N) :
    psiAssemble (F := F) N x j =
      ∑ c, x (j, c) • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c := rfl

@[simp]
theorem psiAssembleInv_apply (N : ℕ) (y : Fin N → KE F)
    (p : Fin N × NumberField.mixedEmbedding.index F) :
    psiAssembleInv (F := F) N y p =
      (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr (y p.1) p.2 := rfl

theorem psiAssembleInv_psiAssemble (N : ℕ)
    (x : Fin N × NumberField.mixedEmbedding.index F → ℝ) :
    psiAssembleInv (F := F) N (psiAssemble (F := F) N x) = x := by
  ext p
  simp only [psiAssemble_apply, psiAssembleInv_apply, map_sum, map_smul, WithLp.ofLp_sum,
    Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_smul, OrthonormalBasis.repr_self,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem psiAssemble_psiAssembleInv (N : ℕ) (y : Fin N → KE F) :
    psiAssemble (F := F) N (psiAssembleInv (F := F) N y) = y := by
  ext j
  simp only [psiAssemble_apply, psiAssembleInv_apply]
  exact OrthonormalBasis.sum_repr (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F) (y j)

theorem psiAssemble_injective (N : ℕ) :
    Function.Injective (psiAssemble (F := F) N) := by
  intro x y h
  have h' := congrArg (psiAssembleInv (F := F) N) h
  rwa [psiAssembleInv_psiAssemble, psiAssembleInv_psiAssemble] at h'

theorem psiAssemble_surjective (N : ℕ) :
    Function.Surjective (psiAssemble (F := F) N) := fun y =>
  ⟨psiAssembleInv (F := F) N y, psiAssemble_psiAssembleInv N y⟩

/-- The linear equivalence assembling coordinates into tuples of the Euclidean mixed space. -/
def psiEquiv (N : ℕ) :
    (Fin N × NumberField.mixedEmbedding.index F → ℝ) ≃ₗ[ℝ] (Fin N → KE F) where
  toLinearMap := psiAssemble N
  invFun := psiAssembleInv N
  left_inv := psiAssembleInv_psiAssemble N
  right_inv := psiAssemble_psiAssembleInv N

/-! ## Algebra of `mulK` -/

theorem mulK_add (x y : F) : mulK (x + y) = mulK x + mulK y := by
  ext z
  simp only [LinearMap.add_apply, mulK_apply, map_add, add_mul]

theorem mulK_mul (x y : F) : mulK (x * y) = (mulK x).comp (mulK y) := by
  ext z
  simp [mulK]

theorem mulK_zero : mulK (0 : F) = 0 := by
  ext z
  simp [mulK]

theorem mulK_sum {ι : Type*} (s : Finset ι) (f : ι → F) (y : KE F) :
    mulK (∑ i ∈ s, f i) y = ∑ i ∈ s, mulK (f i) y := by
  classical
  induction s using Finset.induction with
  | empty => simp [mulK_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mulK_add, LinearMap.add_apply, ih]

/-! ## Basic evaluations of `Phi`, `PhiMat` -/

theorem Phi_single {M N : ℕ} (a : Fin M → Fin N → F) (j : Fin N) (v : KE F) (i : Fin M) :
    Phi a (Pi.single j v) i = mulK (a i j) v := by
  rw [Phi_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem PhiMat_apply_coe {M N : ℕ} (a : Fin M → Fin N → F) (i : Fin M)
    (c : NumberField.mixedEmbedding.index F) (j : Fin N)
    (c' : NumberField.mixedEmbedding.index F) :
    PhiMat a (i, c) (j, c') =
      inner ℝ (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c)
        (mulK (a i j) (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c')) := by
  simp only [PhiMat, Phi_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem psiAssemble_single (N : ℕ) (q : Fin N × NumberField.mixedEmbedding.index F) :
    psiAssemble (F := F) N (Pi.single q 1) =
      Pi.single q.1 (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F q.2) := by
  ext j
  rw [psiAssemble_apply]
  by_cases h : j = q.1
  · subst h
    rw [Finset.sum_eq_single q.2]
    · simp
    · intro c _ hc
      rw [Pi.single_eq_of_ne (show (q.1, c) ≠ (q.1, q.2) from fun hh => hc (Prod.mk.inj hh).2)]
      simp
    · intro hh; exact absurd (Finset.mem_univ q.2) hh
  · rw [Pi.single_eq_of_ne h]
    exact Finset.sum_eq_zero (fun c _ => by
      rw [Pi.single_eq_of_ne (show (j, c) ≠ q from fun hh => h (Prod.mk.inj hh).1)]
      simp)

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.PhiE_ofLp_mulVec -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `PhiE a` is `PhiMat a` on coordinates

`PhiE a` is defined as `Matrix.toEuclideanLin (PhiMat a)`; unfolding `toEuclideanLin = toLpLin 2 2`
and the two `rfl`-lemmas `Matrix.ofLp_toLpLin` and `Matrix.toLpLin_apply` shows that on the
underlying coordinate spaces `PhiE a` is exactly multiplication by the matrix `PhiMat a`.
-/

namespace Work.BW

theorem PhiE_ofLp_mulVec {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F)
    (x : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) :
    (PhiE a x).ofLp = (PhiMat a).mulVec x.ofLp := by
  rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.sic_kcbEquiv_PhiE -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `kcbEquiv` intertwines `PhiE` and `Phi`

`kcbEquiv F N` is the `ℝ`-linear coordinate equivalence between the Euclidean coordinate model
`kcbE F N = EuclideanSpace ℝ (Fin N × index F)` and the product model `Fin N → KE F`, given by
expanding the coordinates in the orthonormal basis `stdOrthonormalBasis F` of the mixed space.

`PhiE a` is the matrix model (`PhiMat a`, the matrix of `Phi a` in that orthonormal basis) of the
mixed-space map `Phi a` given by the rows `a i`.  This file proves that the two are intertwined:
`kcbEquiv F M ∘ PhiE a = Phi a ∘ kcbEquiv F N`.
-/

open NumberField

namespace Work.BW

variable {F : Type*} [Field F] [NumberField F]

/-- Coordinates of `kcbEquiv F N x` in the orthonormal basis of the mixed space. -/
theorem kcbEquiv_apply {N : ℕ} (x : kcbE F N) (i : Fin N) :
    kcbEquiv F N x i =
      ∑ k, x.ofLp (i, k) • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F k := by
  rw [kcbEquiv]
  simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    WithLp.coe_linearEquiv, WithLp.coe_symm_linearEquiv, LinearIsometryEquiv.coe_toLinearEquiv]
  rw [← OrthonormalBasis.sum_repr_symm]
  simp

/-- `kcbEquiv` is the expansion of the coordinates in the orthonormal basis. -/
theorem kcbEquiv_eq_psiAssemble {N : ℕ} (x : kcbE F N) :
    kcbEquiv F N x = psiAssemble (F := F) N x.ofLp := by
  ext i
  rw [kcbEquiv_apply, psiAssemble_apply]

/-- Coordinate form of `kcbEquiv F M ∘ PhiE a = Phi a ∘ kcbEquiv F N`:  the coordinates of both
sides agree. -/
theorem kcbEquiv_PhiE_coord {M N : ℕ} (a : Fin M → Fin N → F) (z : kcbE F N) (p : Fin M)
    (c : NumberField.mixedEmbedding.index F) :
    (PhiMat a).mulVec z.ofLp (p, c) =
      psiAssembleInv (F := F) M (Phi a (psiAssemble (F := F) N z.ofLp)) (p, c) := by
  rw [psiAssembleInv_apply, OrthonormalBasis.repr_apply_apply, Phi_apply]
  rw [inner_sum]
  simp only [psiAssemble_apply, map_sum, map_smul, inner_sum, inner_smul_right,
    Matrix.mulVec_apply, dotProduct, Matrix.row_apply, ← PhiMat_apply_coe]
  rw [← Fintype.sum_prod_type (fun q : Fin N × NumberField.mixedEmbedding.index F =>
        z.ofLp q * PhiMat a (p, c) q)]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The coordinate equivalence `kcbEquiv` intertwines the matrix model `PhiE` of the row map with
the mixed-space model `Phi`. -/
theorem sic_kcbEquiv_PhiE {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) (z : Work.BW.kcbE F N) :
    Work.BW.kcbEquiv F M (Work.BW.PhiE a z) = Work.BW.Phi a (Work.BW.kcbEquiv F N z) := by
  rw [kcbEquiv_eq_psiAssemble, kcbEquiv_eq_psiAssemble, PhiE_ofLp_mulVec]
  rw [← psiAssemble_psiAssembleInv M (Phi a (psiAssemble (F := F) N z.ofLp))]
  congr 1
  funext q
  obtain ⟨p, c⟩ := q
  exact kcbEquiv_PhiE_coord a z p c

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_intLatE_basis -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# An `ℝ`-basis of `EuclideanSpace ℝ (Fin N × index F)` with `ℤ`-span `intLatE F N`

The lattice `intLatE F N` of `sieg2KernelDefs` is *defined* as the `ℤ`-span of the family
`g` of vectors indexed by `Fin N × 𝓞 F`-coordinates,

`g (n, i) = WithLp.toLp 2 (fun p => if p.1 = n then coords p.2 else 0)`,

`coords` being the mixed coordinates of the image of the `i`-th element of the integral basis
of `F`.  The content of `sieg2_intLatE_basis` is that this family is in fact the image of an
`ℝ`-basis of `EuclideanSpace ℝ (Fin N × index F)`: the product of the `N` copies of the single
`ℝ`-basis `intLatBasis F` of `EuclideanSpace ℝ (index F)` whose `i`-th vector is the mixed
coordinate vector of `meK (integralBasis F i)`.

Mathlib supplies the single-factor input: `mixedEmbedding.latticeBasis F` is an `ℝ`-basis of
the mixed space whose `i`-th vector is `mixedEmbedding F (integralBasis F i)`, and its `ℤ`-span
is the image of `𝓞 F` (`mixedEmbedding.span_latticeBasis`).  Transporting it through the
coordinate identification `stdBasis F` (an `ℝ`-linear isomorphism onto `ℝ^{index F}`) gives
`intLatBasis F`.  The product basis and the currying isomorphism between
`Fin N → EuclideanSpace ℝ (index F)` and `EuclideanSpace ℝ (Fin N × index F)` then assemble
the desired basis.
-/

open NumberField
open scoped Classical

namespace Work.BW

noncomputable section

/-- The `ℝ`-basis of `EuclideanSpace ℝ (index F)` whose `i`-th vector is the vector of mixed
coordinates of `meK (integralBasis F i)`.  It is the one-factor version of the lattice basis
underlying `intLatE`. -/
def intLatBasis (F : Type*) [Field F] [NumberField F] :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) ℝ
      (EuclideanSpace ℝ (NumberField.mixedEmbedding.index F)) :=
  (NumberField.mixedEmbedding.latticeBasis F).map
    ((NumberField.mixedEmbedding.stdBasis F).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (NumberField.mixedEmbedding.index F → ℝ)).symm)

/-- The defining property of `intLatBasis`: its vectors are the mixed coordinates of the images
of the integral basis of `F`. -/
theorem intLatBasis_apply (F : Type*) [Field F] [NumberField F]
    (i : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) :
    intLatBasis F i = WithLp.toLp 2 (fun p => (NumberField.mixedEmbedding.stdBasis F).repr
      (NumberField.mixedEmbedding F (NumberField.integralBasis F i)) p) := by
  simp [intLatBasis, Module.Basis.map_apply, Module.Basis.equivFun_apply, LinearEquiv.trans_apply]

/-- The currying isomorphism between `Fin N → EuclideanSpace ℝ (index F)` and
`EuclideanSpace ℝ (Fin N × index F)`.  This is not an isometry in Mathlib's product norm
(which is the sup norm), but it is exactly the `ℝ`-linear identification used to put the
product basis on `EuclideanSpace ℝ (Fin N × index F)`. -/
def curryingE (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    (Fin N → EuclideanSpace ℝ (NumberField.mixedEmbedding.index F)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) where
  toFun f := WithLp.toLp 2 (fun p => WithLp.ofLp (f p.1) p.2)
  invFun g := fun n => WithLp.toLp 2 (fun i => WithLp.ofLp g (n, i))
  left_inv f := by
    funext n
    rw [WithLp.ext_iff]
  right_inv g := by
    rw [WithLp.ext_iff]
  map_add' f g := by
    rw [WithLp.ext_iff]
    funext p
    simp
  map_smul' c f := by
    rw [WithLp.ext_iff]
    funext p
    simp

@[simp] theorem curryingE_apply (F : Type*) [Field F] [NumberField F] (N : ℕ)
    (f : Fin N → EuclideanSpace ℝ (NumberField.mixedEmbedding.index F)) :
    curryingE F N f = WithLp.toLp 2 (fun p : Fin N × NumberField.mixedEmbedding.index F =>
      WithLp.ofLp (f p.1) p.2) := rfl

/-- The `ℝ`-basis of `EuclideanSpace ℝ (Fin N × index F)` whose `ℤ`-span is `intLatE F N`. -/
def intLatEBasis (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Module.Basis (Fin N × Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) ℝ
      (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) :=
  ((Pi.basis (fun _ : Fin N => intLatBasis F)).reindex
    (Equiv.sigmaEquivProd (Fin N)
      (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)))).map (curryingE F N)

/-- The vectors of `intLatEBasis` are the generators of `intLatE`. -/
theorem intLatEBasis_apply (F : Type*) [Field F] [NumberField F] (N : ℕ)
    (q : Fin N × Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) :
    intLatEBasis F N q = WithLp.toLp 2 (fun p : Fin N × NumberField.mixedEmbedding.index F =>
      if p.1 = q.1 then ((NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F (NumberField.integralBasis F q.2))) p.2 else 0) := by
  rw [WithLp.ext_iff]
  funext p
  simp only [intLatEBasis, Module.Basis.map_apply, Module.Basis.reindex_apply, Pi.basis_apply,
    intLatBasis_apply]
  split_ifs <;> simp_all

theorem sieg2_intLatE_basis {F : Type*} [Field F] [NumberField F] (N : ℕ) :
    ∃ b : Module.Basis (Fin N × Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) ℝ
        (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)),
      Submodule.span ℤ (Set.range b) = intLatE F N := by
  refine ⟨intLatEBasis F N, ?_⟩
  have hb : ⇑(intLatEBasis F N) = (fun q : Fin N ×
      Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F) =>
      WithLp.toLp 2 (fun p : Fin N × NumberField.mixedEmbedding.index F =>
        if p.1 = q.1 then ((NumberField.mixedEmbedding.stdBasis F).repr
          (NumberField.mixedEmbedding F (NumberField.integralBasis F q.2))) p.2 else 0)) :=
    funext (intLatEBasis_apply F N)
  rw [hb]
  rfl

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_lattice_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The product model of `(KE F)^N` and the lattice `intLatE`

This file sets up the vocabulary used by `Work.BW.sieg2_lattice_instances` and the lemmas it
delegates.

* `pe F N` is the `ℝ`-linear equivalence between the Euclidean coordinate model
  `EuclideanSpace ℝ (Fin N × index F)` (in which `PhiE`, `intLatE`, `kerLatE`, `imgLatE` live)
  and the product model `Fin N → KE F` (in which `Phi` and its algebra live); it sends a family
  of coordinates to the family of vectors of `KE F` obtained by expanding in the orthonormal
  basis `stdOrthonormalBasis F`.

* `PLat F N = (euclidean.integerLattice F)^N` is the product lattice in the product model; it is
  the image of `intLatE F N` under `pe F N`.
-/

open scoped Classical
open NumberField

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The `ℝ`-linear equivalence between the Euclidean coordinate model and the product model. -/
def pe (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) ≃ₗ[ℝ] (Fin N → KE F) :=
  (WithLp.linearEquiv 2 ℝ (Fin N × NumberField.mixedEmbedding.index F → ℝ)).trans
    (psiEquiv (F := F) N)

@[simp]
theorem pe_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F))
    (j : Fin N) :
    pe F N x j = ∑ c, x (j, c) • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c :=
  rfl

/-- The product lattice `(𝓞 F)^N` in the product model. -/
def PLat (F : Type*) [Field F] [NumberField F] (N : ℕ) : Submodule ℤ (Fin N → KE F) :=
  Submodule.pi Set.univ (fun _ : Fin N => NumberField.mixedEmbedding.euclidean.integerLattice F)

@[simp]
theorem mem_PLat {N : ℕ} (y : Fin N → KE F) :
    y ∈ PLat F N ↔ ∀ j, y j ∈ NumberField.mixedEmbedding.euclidean.integerLattice F := by
  simp [PLat, Submodule.mem_pi]

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.sic_kcbEquiv_intLatE -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The coordinate equivalence carries the integral lattice `intLatE` onto `intLat`

The Euclidean coordinate model `kcbE F N = ℝ^{[F:ℚ]·N}` and the product model
`(Fin N → KE F)` of `(KE F)^N` are identified by the `ℝ`-linear equivalence `kcbEquiv F N`,
which expands a family of coordinates in the orthonormal basis
`mixedEmbedding.euclidean.stdOrthonormalBasis F` of each factor.

The lattice `intLatE F N` is the `ℤ`-span in the coordinate model of the coordinate vectors of
the images `meK (integralBasis F i)` of the integral basis, while `intLat F N` is the product of
the integral lattices `mixedEmbedding.euclidean.integerLattice F`.  The theorem
`Work.BW.sic_kcbEquiv_intLatE` -- needed for the covolume computations of the
Bombieri–Vaaler kernel-lattice bound -- states that `kcbEquiv F N` maps `intLatE F N` *onto*
`intLat F N`.

The proof proceeds by identifying `kcbEquiv` with the product-model equivalence `pe` of
`Work.BW.sieg2_lattice_defs`, computing its value on the basis `intLatEBasis` (which requires the
single-factor identity `meK_eq_sum`: the expansion of `meK x` in the orthonormal basis), and
identifying the resulting `ℤ`-span with the product of the integral lattices via
`integerLattice_eq_span_meK`.
-/

open NumberField
open scoped Classical
open Module

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The single-factor identity underlying the computation: the expansion of `meK x` in the
orthonormal basis `stdOrthonormalBasis F` has as its coefficients the mixed coordinates of
`mixedEmbedding F x` in the standard basis. -/
theorem kcb_theta (g : NumberField.mixedEmbedding.index F → ℝ) :
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr.symm.toLinearEquiv
        (WithLp.toLp 2 g)
      = ∑ c, g c • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c := by
  change (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr.symm
      (WithLp.toLp 2 g)
    = ∑ c, g c • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c
  have h := OrthonormalBasis.sum_repr
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F)
    ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr.symm (WithLp.toLp 2 g))
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [← h, WithLp.ofLp_toLp]

/-- The coordinate equivalence `kcbEquiv F N` of `kcb_lat_defs` agrees with the product-model
equivalence `pe F N` of `sieg2_lattice_defs`; both expand coordinates in the orthonormal basis
of each factor. -/
theorem kcbEquiv_eq_pe (N : ℕ) : kcbEquiv F N = pe F N := by
  ext x n
  simp only [kcbEquiv, pe, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    LinearEquiv.coe_curry]
  rw [show Function.curry ((WithLp.linearEquiv 2 ℝ
        (Fin N × NumberField.mixedEmbedding.index F → ℝ)) x) n
      = (fun c => (WithLp.linearEquiv 2 ℝ
        (Fin N × NumberField.mixedEmbedding.index F → ℝ)) x (n, c)) from by
    funext c; rw [Function.curry_apply]]
  rw [show (WithLp.linearEquiv 2 ℝ (NumberField.mixedEmbedding.index F → ℝ)).symm
      (fun c => (WithLp.linearEquiv 2 ℝ (Fin N × NumberField.mixedEmbedding.index F → ℝ)) x
        (n, c)) = WithLp.toLp 2 (fun c => (WithLp.linearEquiv 2 ℝ
          (Fin N × NumberField.mixedEmbedding.index F → ℝ)) x (n, c)) from rfl]
  rw [kcb_theta]
  rfl

/-- `meK x` is the expansion of the mixed image of `x` in the orthonormal basis. -/
theorem meK_eq_sum (x : F) :
    meK x = ∑ c, ((NumberField.mixedEmbedding.stdBasis F).repr
      (NumberField.mixedEmbedding F x)) c
      • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c := by
  rw [meK]
  apply (NumberField.mixedEmbedding.euclidean.toMixed F).injective
  have hmap : ∀ c, NumberField.mixedEmbedding.euclidean.toMixed F
      (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c)
      = (NumberField.mixedEmbedding.stdBasis F) c := by
    intro c
    have h := congrFun (congrArg (fun b : Basis (NumberField.mixedEmbedding.index F) ℝ
      (NumberField.mixedEmbedding.mixedSpace F) =>
      (b : NumberField.mixedEmbedding.index F → NumberField.mixedEmbedding.mixedSpace F))
      (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis_map_eq F)) c
    rw [Basis.map_apply, OrthonormalBasis.coe_toBasis] at h
    exact h
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_sum, map_smul, hmap]
  exact (Basis.sum_repr (NumberField.mixedEmbedding.stdBasis F) _).symm

/-- The value of `pe F N` on the lattice basis `intLatEBasis F N`. -/
theorem pe_intLatEBasis (N : ℕ)
    (q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
    pe F N (intLatEBasis F N q) = Pi.single q.1 (meK (NumberField.integralBasis F q.2)) := by
  ext j
  rw [pe_apply]
  have hcoords : (intLatEBasis F N q).ofLp
      = (fun p : Fin N × NumberField.mixedEmbedding.index F =>
      if p.1 = q.1 then ((NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F (NumberField.integralBasis F q.2))) p.2 else 0) := by
    rw [intLatEBasis_apply]
  rw [hcoords]
  by_cases hj : j = q.1
  · rw [hj, Pi.single_eq_same]
    rw [show (∑ c, (fun p : Fin N × NumberField.mixedEmbedding.index F =>
          if p.1 = q.1 then ((NumberField.mixedEmbedding.stdBasis F).repr
            (NumberField.mixedEmbedding F (NumberField.integralBasis F q.2))) p.2 else 0)
            (q.1, c) • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c)
        = ∑ c, ((NumberField.mixedEmbedding.stdBasis F).repr
            (NumberField.mixedEmbedding F (NumberField.integralBasis F q.2))) c
            • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c
        from Finset.sum_congr rfl (fun c _ => by simp)]
    exact (meK_eq_sum (NumberField.integralBasis F q.2)).symm
  · rw [Pi.single_eq_of_ne hj]
    rw [show (∑ c, (fun p : Fin N × NumberField.mixedEmbedding.index F =>
          if p.1 = q.1 then ((NumberField.mixedEmbedding.stdBasis F).repr
            (NumberField.mixedEmbedding F (NumberField.integralBasis F q.2))) p.2 else 0)
            (j, c) • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c)
        = ∑ c, (0 : KE F) • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c
        from Finset.sum_congr rfl (fun c _ => by simp [hj])]
    simp

/-- The Euclidean integral lattice is the `ℤ`-span of the images `meK (integralBasis F i)` of the
integral basis. -/
theorem integerLattice_eq_span_meK :
    NumberField.mixedEmbedding.euclidean.integerLattice F =
      Submodule.span ℤ (Set.range (fun i : Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
        meK (NumberField.integralBasis F i))) := by
  have hmem : ∀ x : NumberField.mixedEmbedding.euclidean.mixedSpace F,
      x ∈ NumberField.mixedEmbedding.euclidean.integerLattice F ↔
        (NumberField.mixedEmbedding.euclidean.toMixed F) x ∈
          NumberField.mixedEmbedding.integerLattice F := by
    intro x
    rw [NumberField.mixedEmbedding.euclidean.integerLattice]
    simp only [ZLattice.comap, Submodule.mem_comap, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_toLinearMap]
    rfl
  have h1 : Submodule.span ℤ (Set.range (fun i : Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
        meK (NumberField.integralBasis F i)))
      = Submodule.map
          (((NumberField.mixedEmbedding.euclidean.toMixed F).symm).toLinearMap.restrictScalars ℤ)
          (NumberField.mixedEmbedding.integerLattice F) := by
    rw [← NumberField.mixedEmbedding.span_latticeBasis, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨NumberField.mixedEmbedding.latticeBasis F i, ⟨i, rfl⟩, by
        rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
          NumberField.mixedEmbedding.latticeBasis_apply]; rfl⟩
    · rintro ⟨w, ⟨i, rfl⟩, hw⟩
      refine ⟨i, ?_⟩
      rw [← hw, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
        NumberField.mixedEmbedding.latticeBasis_apply]; rfl
  rw [h1]
  apply Submodule.ext
  intro x
  rw [hmem, Submodule.mem_map]
  change (NumberField.mixedEmbedding.euclidean.toMixed F) x ∈
      NumberField.mixedEmbedding.integerLattice F ↔
    ∃ y ∈ NumberField.mixedEmbedding.integerLattice F,
      (NumberField.mixedEmbedding.euclidean.toMixed F).symm y = x
  constructor
  · intro hx
    exact ⟨(NumberField.mixedEmbedding.euclidean.toMixed F) x, hx, by
      rw [ContinuousLinearEquiv.symm_apply_apply]⟩
  · rintro ⟨z, hz, hzx⟩
    have hthis : (NumberField.mixedEmbedding.euclidean.toMixed F) x = z := by
      rw [← hzx, ContinuousLinearEquiv.apply_symm_apply]
    rwa [hthis]

/-- `pe F N` maps the coordinate lattice `intLatE F N` onto the product lattice `PLat F N`. -/
theorem pe_image_intLatE (N : ℕ) :
    Submodule.map ((pe F N).toLinearMap.restrictScalars ℤ) (intLatE F N) = PLat F N := by
  have hint : intLatE F N = Submodule.span ℤ (Set.range (intLatEBasis F N)) := by
    have hb : ⇑(intLatEBasis F N) = (fun q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
        WithLp.toLp 2 (fun p : Fin N × NumberField.mixedEmbedding.index F =>
          if p.1 = q.1 then ((NumberField.mixedEmbedding.stdBasis F).repr
            (NumberField.mixedEmbedding F (NumberField.integralBasis F q.2))) p.2 else 0)) :=
      funext (intLatEBasis_apply F N)
    rw [hb]; rfl
  rw [hint, Submodule.map_span]
  have hg : ((pe F N).toLinearMap.restrictScalars ℤ) '' Set.range (intLatEBasis F N)
      = Set.range (fun q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
          (Pi.single q.1 (meK (NumberField.integralBasis F q.2)) : Fin N → KE F)) := by
    rw [← Set.range_comp]
    congr 1
    funext q
    rw [Function.comp_apply]
    change pe F N (intLatEBasis F N q) = _
    exact pe_intLatEBasis N q
  rw [hg]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨q, rfl⟩
    refine (mem_PLat (F := F) (N := N) _).mpr ?_
    intro j
    dsimp only
    by_cases hj : j = q.1
    · rw [hj, Pi.single_eq_same, integerLattice_eq_span_meK]
      exact Submodule.subset_span ⟨q.2, rfl⟩
    · rw [Pi.single_eq_of_ne hj]
      exact Submodule.zero_mem _
  · intro y hy
    rw [mem_PLat] at hy
    have key : ∀ (j : Fin N) (z : KE F),
        z ∈ Submodule.span ℤ (Set.range (fun i : Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
          meK (NumberField.integralBasis F i))) →
        (Pi.single j z : Fin N → KE F) ∈ Submodule.span ℤ (Set.range (fun q : Fin N ×
          Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
          (Pi.single q.1 (meK (NumberField.integralBasis F q.2)) : Fin N → KE F))) := by
      intro j z hz
      refine Submodule.span_induction (p := fun x _ =>
          (Pi.single j x : Fin N → KE F) ∈ Submodule.span ℤ
          (Set.range (fun q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
            (Pi.single q.1 (meK (NumberField.integralBasis F q.2)) : Fin N → KE F))))
        ?_ ?_ ?_ ?_ hz
      · rintro z' ⟨i, rfl⟩
        exact Submodule.subset_span ⟨(j, i), rfl⟩
      · rw [Pi.single_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [Pi.single_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [Pi.single_smul]; exact Submodule.smul_mem _ c ha
    rw [← Finset.univ_sum_single y]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    exact key j (y j) ((integerLattice_eq_span_meK (F := F)) ▸ hy j)

end

end Work.BW

namespace Work.BW

/-- The coordinate equivalence `kcbEquiv F N` carries the coordinate lattice `intLatE F N`
onto the integral lattice `intLat F N`. -/
theorem sic_kcbEquiv_intLatE {F : Type*} [Field F] [NumberField F] (N : ℕ) :
    Work.BW.kcbEquiv F N '' (Work.BW.intLatE F N : Set (Work.BW.kcbE F N))
      = (Work.BW.intLat F N : Set (Fin N → Work.BW.KE F)) := by
  rw [kcbEquiv_eq_pe]
  have h := pe_image_intLatE (F := F) N
  have hL : (intLat F N : Set (Fin N → KE F)) = (PLat F N : Set (Fin N → KE F)) := rfl
  rw [hL, ← h, Submodule.map_coe]
  rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.sic_covolume_kcbIdealCoord -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Covolume of the coordinate lattice `kcbIdealCoord`

Let `F` be a number field and `I : Fin M → (FractionalIdeal (𝓞 F)⁰ F)ˣ` a finite family of
fractional ideals.  `Work.BW.kcbIdealCoord I` is the model of `∏ᵢ Iᵢ ⊆ (F^M)` in the Euclidean
coordinate space `EuclideanSpace ℝ (Fin M × index F)`, obtained from the product lattice
`kcbIdealProd I ⊆ (Fin M → KE F)` by transporting along the coordinate equivalence `kcbEquiv F M`.

The main result of this file computes its covolume:

  `covolume (kcbIdealCoord I) = (∏ᵢ N(Iᵢ)) · c^M`,
  `c = 2^{-r₂}·√|disc F|` being the covolume of the ring of integers (`r₂` = number of complex
  places).

The proof has three independent inputs:

* `covolume_kcbIdealE`: the covolume of a single ideal lattice `kcbIdealE J` in `KE F` is
  `N(J) · c`; this is `NumberField.mixedEmbedding.covolume_idealLattice` combined with the
  invariance of the covolume under the volume-preserving map `toMixed`.
* `sieg2_covolume_pi`: the covolume of a product of `ℤ`-lattices is the product of the covolumes
  (`Work.BW.sieg2_covolume_pi`), applied to `kcbIdealProd I`.
* `kcbEquiv_measurePreserving`: the coordinate equivalence `kcbEquiv F M` is volume preserving,
  so `ZLattice.covolume_comap` shows that passing from the product model to the coordinates does
  not change the covolume.  The measure-theoretic content is that currying
  `(ι × κ → ℝ) → (ι → κ → ℝ)` preserves the product Lebesgue measure
  (`volume_preserving_curry`) together with the fact that the standard orthonormal-basis
  equivalence and the `WithLp`-casts are measure preserving.
-/

open MeasureTheory NumberField
open scoped Classical nonZeroDivisors

namespace Work.BW

noncomputable section

/-! ## The currying map preserves the product Lebesgue measure -/

lemma volume_map_uncurry {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] :
    Measure.map (Function.uncurry : (ι → κ → X) → (ι × κ → X)) volume = volume := by
  change Measure.map Function.uncurry
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => (volume : Measure X))))
    = Measure.pi (fun _ : ι × κ => (volume : Measure X))
  refine (Measure.pi_eq (μ := fun _ : ι × κ => (volume : Measure X)) fun s hs => ?_).symm
  rw [Measure.map_apply measurable_uncurry (MeasurableSet.pi Set.countable_univ (fun p _ => hs p))]
  rw [show Function.uncurry ⁻¹' Set.pi Set.univ s
      = Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => s (i, j))) by
    ext f; simp [Function.uncurry, Set.mem_pi]]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : ι × κ => (volume : Measure X) (s p))).symm

lemma volume_preserving_curry {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] :
    MeasurePreserving (Function.curry : (ι × κ → X) → (ι → κ → X)) volume volume := by
  have h : Measure.map (Function.uncurry : (ι → κ → X) → (ι × κ → X)) volume = volume :=
    volume_map_uncurry
  refine ⟨measurable_curry, ?_⟩
  have h' : (Measure.pi (fun _ : ι × κ => (volume : Measure X)))
      = Measure.map (⇑(MeasurableEquiv.curry ι κ X).symm)
          (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => (volume : Measure X)))) := by
    rw [MeasurableEquiv.coe_curry_symm]
    exact h.symm
  exact (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq (MeasurableEquiv.curry ι κ X)).mpr h'

/-! ## Discreteness of a product of lattices -/

/-- The product `Submodule.pi Set.univ L` of discrete `ℤ`-submodules of `E` is discrete in the
product topology on `ι → E`. -/
lemma discreteTopology_submodulePi {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]
    (L : ι → Submodule ℤ E) [∀ i, DiscreteTopology ↥(L i)] :
    DiscreteTopology ↥(Submodule.pi Set.univ L) := by
  have hφ : Continuous
      (fun x : ↥(Submodule.pi Set.univ L) => fun i => (⟨x.1 i, x.2 i trivial⟩ : ↥(L i))) :=
    continuous_pi fun i =>
      Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _
  have hφi : Function.Injective
      (fun x : ↥(Submodule.pi Set.univ L) => fun i => (⟨x.1 i, x.2 i trivial⟩ : ↥(L i))) := by
    intro a b h
    exact Subtype.ext (funext fun i => congrArg (fun f => (f i : E)) h)
  exact DiscreteTopology.of_continuous_injective hφ hφi

/-! ## `kcbEquiv` is volume preserving -/

lemma kcbEquiv_measurePreserving {F : Type*} [Field F] [NumberField F] (N : ℕ) :
    MeasurePreserving (kcbEquiv F N) volume volume := by
  have hcurry : MeasurePreserving
      (Function.curry : (Fin N × NumberField.mixedEmbedding.index F → ℝ) →
        (Fin N → NumberField.mixedEmbedding.index F → ℝ)) volume volume :=
    volume_preserving_curry
  have h1 : MeasurePreserving (WithLp.ofLp : kcbE F N →
      (Fin N × NumberField.mixedEmbedding.index F → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp _
  let H : (NumberField.mixedEmbedding.index F → ℝ) → KE F :=
    fun b => (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr.symm
      (WithLp.toLp 2 b)
  have hH : MeasurePreserving H volume volume :=
    (OrthonormalBasis.measurePreserving_repr_symm
      (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F)).comp
    (PiLp.volume_preserving_toLp (NumberField.mixedEmbedding.index F))
  have hsf : ∀ _ : Fin N, SigmaFinite
      (Measure.map (fun b : NumberField.mixedEmbedding.index F → ℝ => H b)
        (volume : Measure (NumberField.mixedEmbedding.index F → ℝ))) :=
    fun _ => by
      rw [show Measure.map (fun b : NumberField.mixedEmbedding.index F → ℝ => H b)
          (volume : Measure (NumberField.mixedEmbedding.index F → ℝ)) = volume from hH.map_eq]
      infer_instance
  have h3 : MeasurePreserving (fun (g : Fin N → NumberField.mixedEmbedding.index F → ℝ) =>
      fun i : Fin N => H (g i)) volume volume := by
    refine ⟨?_, ?_⟩
    · exact measurable_pi_iff.mpr (fun i => hH.measurable.comp (measurable_pi_apply i))
    · show Measure.map
          (fun (g : Fin N → NumberField.mixedEmbedding.index F → ℝ) (i : Fin N) => H (g i))
          (Measure.pi (fun _ : Fin N =>
            (volume : Measure (NumberField.mixedEmbedding.index F → ℝ))))
        = Measure.pi (fun _ : Fin N => (volume : Measure (KE F)))
      have key := Measure.pi_map_pi
        (μ := fun _ : Fin N => (volume : Measure (NumberField.mixedEmbedding.index F → ℝ)))
        (Y := fun _ : Fin N => KE F)
        (f := fun (_ : Fin N) (b : NumberField.mixedEmbedding.index F → ℝ) => H b)
        (hμ := hsf)
        (fun _ => hH.aemeasurable)
      rw [key]
      exact congrArg Measure.pi (funext fun _ => hH.map_eq)
  have hcomp := h3.comp (hcurry.comp h1)
  have hfun : ⇑(kcbEquiv F N) =
      (fun (g : Fin N → NumberField.mixedEmbedding.index F → ℝ) =>
        fun i : Fin N => H (g i)) ∘
      (Function.curry : (Fin N × NumberField.mixedEmbedding.index F → ℝ) →
        (Fin N → NumberField.mixedEmbedding.index F → ℝ)) ∘ WithLp.ofLp := by
    funext x
    simp only [Function.comp_apply, kcbEquiv, LinearEquiv.trans_apply]
    rfl
  rw [hfun]
  exact hcomp

/-! ## Covolume of a single ideal lattice -/

lemma covolume_kcbIdealE {F : Type*} [Field F] [NumberField F]
    (J : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)ˣ) :
    ZLattice.covolume (kcbIdealE (F := F) J) MeasureTheory.volume =
      ((FractionalIdeal.absNorm (J : FractionalIdeal
          (nonZeroDivisors (NumberField.RingOfIntegers F)) F) : ℚ) : ℝ) *
        ((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
          Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) := by
  rw [kcbIdealE, ZLattice.covolume_comap
      (L := NumberField.mixedEmbedding.idealLattice F J)
      (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
      (e := NumberField.mixedEmbedding.euclidean.toMixed F)
      (NumberField.mixedEmbedding.euclidean.volumePreserving_toMixed F)]
  rw [NumberField.mixedEmbedding.covolume_idealLattice]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  ring

/-! ## The main theorem -/

theorem sic_covolume_kcbIdealCoord {F : Type*} [Field F] [NumberField F] {M : ℕ}
    (I : Fin M → (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)ˣ) :
    ZLattice.covolume (Work.BW.kcbIdealCoord (F := F) I) MeasureTheory.volume =
      (∏ i, ((FractionalIdeal.absNorm (I i : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) : ℚ) : ℝ)) *
        ((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
          Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ M := by
  haveI hEdisc : ∀ i : Fin M, DiscreteTopology ↥(kcbIdealE (F := F) (I i)) := fun i =>
    ZLattice.comap_discreteTopology ℝ (NumberField.mixedEmbedding.idealLattice F (I i))
      (NumberField.mixedEmbedding.euclidean.toMixed F).continuous
      (NumberField.mixedEmbedding.euclidean.toMixed F).injective
  haveI hEzl : ∀ i : Fin M, IsZLattice ℝ (kcbIdealE (F := F) (I i)) := fun i =>
    inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ
      (NumberField.mixedEmbedding.idealLattice F (I i))
      (NumberField.mixedEmbedding.euclidean.toMixed F).toLinearMap))
  haveI hPdisc : DiscreteTopology
      ↥(Submodule.pi Set.univ (fun i => kcbIdealE (F := F) (I i))) :=
    discreteTopology_submodulePi (fun i => kcbIdealE (F := F) (I i))
  haveI hPzl : IsZLattice ℝ
      (Submodule.pi Set.univ (fun i => kcbIdealE (F := F) (I i))) :=
    ⟨pi_span_top (fun i => kcbIdealE (F := F) (I i)) (fun i => (hEzl i).span_top)⟩
  haveI hPdisc' : DiscreteTopology ↥(kcbIdealProd (F := F) I) := hPdisc
  haveI hPzl' : IsZLattice ℝ (kcbIdealProd (F := F) I) := hPzl
  haveI hBor : BorelSpace (Fin M → KE F) := inferInstance
  haveI hHaar : Measure.IsAddHaarMeasure (volume : Measure (Fin M → KE F)) := by
    change Measure.IsAddHaarMeasure
      (Measure.pi (fun _ : Fin M => (volume : Measure (KE F))))
    exact Measure.pi.isAddHaarMeasure _
  have hmp : MeasurePreserving (kcbEquiv F M) volume volume := kcbEquiv_measurePreserving M
  have hstep1 : ZLattice.covolume (kcbIdealCoord (F := F) I) volume
      = ZLattice.covolume (kcbIdealProd (F := F) I) volume := by
    rw [kcbIdealCoord]
    exact ZLattice.covolume_comap (L := kcbIdealProd (F := F) I) (μ := volume) (ν := volume)
      (e := (kcbEquiv F M).toContinuousLinearEquiv) hmp
  have hstep2 : ZLattice.covolume (kcbIdealProd (F := F) I) volume
      = ∏ i, ZLattice.covolume (kcbIdealE (F := F) (I i)) volume :=
    sieg2_covolume_pi (E := KE F) (fun i => kcbIdealE (F := F) (I i))
  rw [hstep1, hstep2]
  rw [Finset.prod_congr rfl (fun i _ => covolume_kcbIdealE (F := F) (I i))]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.sic_Phi_intLat_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `Phi` maps the integral lattice into the product of the row ideals

The rows `a i` of `a : Fin M → Fin N → F` cut out, in each output coordinate, the fractional
ideal `kcbRowIdeal a hne i` generated by their entries.  This file proves that the integral
lattice `(𝓞 F)^N` is mapped by the multiplication map
`Phi a : (KE F)^N → (KE F)^M`, `y ↦ (∑_j meK (a i j) * y j)_i`
into the product of these ideals.

The proof is a direct computation with the two structural facts

* `mulK a (meK b) = meK (a * b)` — multiplication by an element of `F` sends the image of `𝓞 F`
  into the image of the principal ideal it generates, and
* `x ∈ euclidean.integerLattice F ↔ ∃ c : 𝓞 F, meK c = x`,
* `meK z ∈ kcbIdealE I` for every `z ∈ I`,
* the sum `∑_j a i j * c_j` (with `c_j ∈ 𝓞 F`) lies in the ideal spanned by the row `a i`.
-/

open NumberField
open scoped Classical nonZeroDivisors

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- `meK` is additive, and in particular commutes with finite sums. -/
theorem meK_sum {ι : Type*} (s : Finset ι) (f : ι → F) :
    meK (∑ i ∈ s, f i) = ∑ i ∈ s, meK (f i) := by
  simp only [meK, map_sum]

/-- Multiplication by `a : F` sends the image of `b ∈ F` under `meK` to the image of `a * b`. -/
theorem mulK_meK (a b : F) : mulK a (meK b) = meK (a * b) := by
  simp only [mulK_apply, meK]; simp

/-- The Euclidean integral lattice of `F` is exactly the image of `𝓞 F` under `meK`. -/
theorem mem_euclidean_integerLattice_iff (x : KE F) :
    x ∈ NumberField.mixedEmbedding.euclidean.integerLattice F ↔
      ∃ c : 𝓞 F, meK (c : F) = x := by
  rw [NumberField.mixedEmbedding.euclidean.integerLattice]
  constructor
  · intro hx
    rw [ZLattice.comap] at hx
    simp only [Submodule.mem_comap, NumberField.mixedEmbedding.integerLattice,
      LinearMap.mem_range] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, ?_⟩
    rw [meK]
    rw [show NumberField.mixedEmbedding F (algebraMap (𝓞 F) F c) =
      NumberField.mixedEmbedding.euclidean.toMixed F x from hc]
    simp
  · rintro ⟨c, hc⟩
    rw [ZLattice.comap]
    simp only [Submodule.mem_comap, NumberField.mixedEmbedding.integerLattice,
      LinearMap.mem_range]
    refine ⟨c, ?_⟩
    rw [← hc]
    simp [meK]

/-- `meK` of an element of a fractional ideal lies in its image lattice in `KE F`. -/
theorem meK_mem_kcbIdealE (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {z : F}
    (hz : z ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) : meK z ∈ kcbIdealE I := by
  rw [kcbIdealE, ZLattice.comap, Submodule.mem_comap]
  exact (NumberField.mixedEmbedding.mem_idealLattice F I).mpr ⟨z, hz, by simp [meK]⟩

/-- The row sum `∑_j a i j * c_j` with `c_j ∈ 𝓞 F` lies in the ideal generated by the row. -/
theorem sum_mul_mem_kcbRowIdeal {M N : ℕ} (a : Fin M → Fin N → F) (hne : ∀ i, a i ≠ 0)
    (i : Fin M) (c : Fin N → 𝓞 F) :
    (∑ j, a i j * ((c j : 𝓞 F) : F)) ∈ (kcbRowIdeal a hne i : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [kcbRowIdeal_coe]
  change (∑ j, a i j * ((c j : 𝓞 F) : F)) ∈
    ((FractionalIdeal.spanFinset (𝓞 F) Finset.univ (a i) : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F)
  rw [FractionalIdeal.spanFinset_coe]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  have hmem : a i j ∈ ((a i) '' (↑(Finset.univ : Finset (Fin N)) : Set (Fin N))) :=
    Set.mem_image_of_mem (a i) (Finset.mem_univ j)
  have h3 : ((c j : 𝓞 F) : F) * a i j ∈
      Submodule.span (𝓞 F) ((a i) '' (↑(Finset.univ : Finset (Fin N)) : Set (Fin N))) :=
    Submodule.smul_mem _ (c j) (Submodule.subset_span hmem)
  simpa [mul_comm] using h3

end

end Work.BW

namespace Work.BW

noncomputable section

theorem sic_Phi_intLat_le {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) (hne : ∀ i, a i ≠ 0) :
    Submodule.map ((Work.BW.Phi (F := F) a).restrictScalars ℤ) (Work.BW.intLat (F := F) N) ≤
      Work.BW.kcbIdealProd (F := F) (Work.BW.kcbRowIdeal (F := F) a hne) := by
  intro z hz
  rw [Submodule.mem_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  change Phi a y ∈ kcbIdealProd (kcbRowIdeal a hne)
  rw [kcbIdealProd, Submodule.mem_pi]
  intro i _
  choose c hc using fun j =>
    (mem_euclidean_integerLattice_iff (F := F) (y j)).mp (((mem_intLat y).mp hy) j)
  have hkey : Phi a y i = meK (∑ j, a i j * ((c j : 𝓞 F) : F)) := by
    rw [Phi_apply]
    have h1 : ∀ j, mulK (a i j) (y j) = meK (a i j * ((c j : 𝓞 F) : F)) := by
      intro j; rw [← hc j, mulK_meK]
    rw [Finset.sum_congr rfl (fun j _ => h1 j), ← meK_sum]
  rw [hkey]
  exact meK_mem_kcbIdealE (kcbRowIdeal a hne i) (sum_mul_mem_kcbRowIdeal a hne i c)

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.sic_kcbIdealProd_discrete -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Discreteness of the ideal-product lattice `kcbIdealProd`

For a number field `F` and a finite family `I : Fin M → (FractionalIdeal (𝓞 F)⁰ F)ˣ` of
fractional ideals, the product lattice

  `kcbIdealProd I = ∏ i, kcbIdealE (I i) ⊆ Fin M → KE F`

is discrete.

Each factor `kcbIdealE (I i)` is the pullback of the ideal lattice `idealLattice F (I i)`
(Mathlib's `NumberField.mixedEmbedding.idealLattice`, which is a full `ℤ`-lattice of the mixed
space, hence discrete) along the continuous linear equivalence
`NumberField.mixedEmbedding.euclidean.toMixed F`; by
`ZLattice.comap_discreteTopology` it is discrete as well.

A finite product of discrete lattices is discrete: the natural coordinate map from
`↥(kcbIdealProd I)` onto `∏ i, ↥(kcbIdealE (I i))` is continuous and injective, the latter is
discrete by `Pi.discreteTopology`, and a space admitting a continuous injective map into a
discrete space is discrete (`DiscreteTopology.of_continuous_injective`).
-/

set_option linter.style.haveILetI false

open scoped Classical
open NumberField MeasureTheory

namespace Work.BW

theorem sic_kcbIdealProd_discrete {F : Type*} [Field F] [NumberField F] {M : ℕ}
    (I : Fin M → (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F)ˣ) :
    DiscreteTopology ↥(Work.BW.kcbIdealProd (F := F) I) := by
  -- Each factor of the product is a lattice, hence discrete.
  have hS : ∀ i, DiscreteTopology ↥(kcbIdealE (F := F) (I i)) := fun i =>
    ZLattice.comap_discreteTopology ℝ (NumberField.mixedEmbedding.idealLattice F (I i))
      (NumberField.mixedEmbedding.euclidean.toMixed F).continuous
      (NumberField.mixedEmbedding.euclidean.toMixed F).injective
  haveI := hS
  -- A finite product of discrete spaces is discrete.
  haveI hpi : DiscreteTopology (∀ i, ↥(kcbIdealE (F := F) (I i))) := inferInstance
  -- The coordinate map `↥(∏ i, kcbIdealE (I i)) → ∏ i, ↥(kcbIdealE (I i))`.
  let f : ↥(Work.BW.kcbIdealProd (F := F) I) → (∀ i, ↥(kcbIdealE (F := F) (I i))) :=
    fun x i => ⟨(x : Fin M → KE F) i, (Submodule.mem_pi.mp x.2) i (Set.mem_univ i)⟩
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    exact Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val)
      (fun x => (Submodule.mem_pi.mp x.2) i (Set.mem_univ i))
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hxy i)
  exact DiscreteTopology.of_continuous_injective hc hinj

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_image_covolume -/
section


/-!
# Covolume of the image of the second Siegel map

`Work.BW.sieg2_image_covolume` is the lower bound

  `(2^{-r₂}·√|disc F|)^M · ∏_i (∏ᶠ_v (⨆_j v (a i j)))⁻¹ ≤ covolume (im (PhiE a))`

for the image `im (PhiE a) = PhiE a '' (𝓞 F)^N ⊆ (KE F)^M` of the integral lattice under the
second Siegel map given by the `F`-independent rows `a i`.  The right hand side is (up to the
infinite-place bookkeeping) the product of the absolute norms of the ideals generated by the rows
of `a`, and the inequality is `step 4` of the sharp Bombieri–Vaaler kernel-lattice bound: the
image lattice `PhiE a '' (𝓞 F)^N` is contained in the product `∏_i meK (𝔞_i)` of the row ideals,
whose covolume is exactly the right hand side.

The strategy is therefore:

* `Work.BW.sic_Phi_intLat_le` : in the product model, `Phi a '' (𝓞 F)^N ⊆ ∏_i meK (𝔞_i)`;
* `Work.BW.sic_kcbEquiv_PhiE` / `Work.BW.sic_kcbEquiv_intLatE` : the coordinate equivalence
  `kcbEquiv` intertwines `PhiE a` with `Phi a` and carries `intLatE F N` onto `intLat F N`, so the
  containment transfers to `PhiE a '' (intLatE F N) ⊆ kcbIdealCoord (kcbRowIdeal a)`;
* `Work.BW.sic_covolume_kcbIdealCoord` : the covolume of the ideal-product lattice is the right
  hand side;
* `Work.BW.sic_covolume_mono` : covolume is antitone for full lattices, so the containment gives
  the inequality;
* `Work.BW.sic_finprod_inv_eq_absNorm` : the finite-place product is the inverse absolute norm.
-/

set_option linter.style.haveILetI false

open scoped Classical
open NumberField MeasureTheory

namespace Work.BW

/-- The finite places contribute the inverse of the absolute norm of the ideal generated by the
row: the product over the rows of `(∏ᶠ_v (⨆_j v (a i j)))⁻¹` equals the product of the absolute
norms of the row ideals. -/
theorem sic_finprod_inv_eq_absNorm {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) (hne : ∀ i, a i ≠ 0) :
    ∏ i : Fin M, (∏ᶠ v : NumberField.FinitePlace F, (⨆ j : Fin N, v (a i j)))⁻¹
      = ∏ i : Fin M, ((FractionalIdeal.absNorm
            (FractionalIdeal.spanFinset (NumberField.RingOfIntegers F) Finset.univ (a i)) :
          ℚ) : ℝ) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hne i)
  rw [sieg2_finprod_sup_absNorm (a i) ⟨j, hj⟩, inv_inv]

/-- Covolume is antitone for full `ℤ`-lattices: a larger lattice has smaller covolume. -/
theorem sic_covolume_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L₁ L₂ : Submodule ℤ E) [DiscreteTopology ↥L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology ↥L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    ZLattice.covolume L₂ volume ≤ ZLattice.covolume L₁ volume := by
  have hpos1 : 0 < ZLattice.covolume L₁ volume := ZLattice.covolume_pos L₁ volume
  have hpos2 : 0 < ZLattice.covolume L₂ volume := ZLattice.covolume_pos L₂ volume
  have hrel : ZLattice.covolume L₁ volume / ZLattice.covolume L₂ volume
      = (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) :=
    ZLattice.covolume_div_covolume_eq_relIndex' L₁ L₂ h
  have hgt : (0 : ℝ) < (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
    rw [← hrel]
    exact div_pos hpos1 hpos2
  have hge1 : (1 : ℝ) ≤ ZLattice.covolume L₁ volume / ZLattice.covolume L₂ volume := by
    rw [hrel]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hgt.ne')
  rwa [le_div_iff₀ hpos2, one_mul] at hge1

theorem sieg2_image_covolume {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) (hli : LinearIndependent F a)
    [DiscreteTopology ↥(intLatE F N)]
    [DiscreteTopology ↥(Submodule.map ((PhiE a).restrictScalars ℤ) (intLatE F N))]
    [IsZLattice ℝ (Submodule.map ((PhiE a).restrictScalars ℤ) (intLatE F N))] :
    ((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
        Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ M *
      ∏ i : Fin M, (∏ᶠ v : NumberField.FinitePlace F, (⨆ j : Fin N, v (a i j)))⁻¹
      ≤ ZLattice.covolume (Submodule.map ((PhiE a).restrictScalars ℤ) (intLatE F N))
        (MeasureTheory.volume) := by
  have hne : ∀ i, a i ≠ 0 := fun i => hli.ne_zero i
  -- the image lattice is contained in the lattice of the row ideals
  have hsub : Submodule.map ((PhiE a).restrictScalars ℤ) (intLatE F N) ≤
      kcbIdealCoord (F := F) (kcbRowIdeal (F := F) a hne) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
    change kcbEquiv F M (PhiE a z) ∈ kcbIdealProd (F := F) (kcbRowIdeal (F := F) a hne)
    rw [sic_kcbEquiv_PhiE a z]
    have hz' : kcbEquiv F N z ∈ (intLat (F := F) N : Set (Fin N → KE F)) :=
      (sic_kcbEquiv_intLatE (F := F) N) ▸ (⟨z, hz, rfl⟩ : kcbEquiv F N z ∈
        (kcbEquiv F N '' (intLatE F N : Set (kcbE F N))))
    exact sic_Phi_intLat_le a hne (Submodule.mem_map.mpr ⟨kcbEquiv F N z, hz', rfl⟩)
  -- the lattices involved are full `ℤ`-lattices
  haveI hdis : DiscreteTopology ↥(kcbIdealProd (F := F) (kcbRowIdeal (F := F) a hne)) :=
    sic_kcbIdealProd_discrete (F := F) (kcbRowIdeal (F := F) a hne)
  haveI hED : ∀ i, DiscreteTopology ↥(kcbIdealE (F := F) (kcbRowIdeal (F := F) a hne i)) :=
    fun i => ZLattice.comap_discreteTopology ℝ
      (NumberField.mixedEmbedding.idealLattice F (kcbRowIdeal (F := F) a hne i))
      (NumberField.mixedEmbedding.euclidean.toMixed F).continuous
      (NumberField.mixedEmbedding.euclidean.toMixed F).injective
  haveI hEL : ∀ i, IsZLattice ℝ (kcbIdealE (F := F) (kcbRowIdeal (F := F) a hne i)) :=
    fun i => ⟨ZLattice.comap_span_top ℝ
      (NumberField.mixedEmbedding.idealLattice F (kcbRowIdeal (F := F) a hne i))
      (inferInstance : IsZLattice ℝ
        (NumberField.mixedEmbedding.idealLattice F (kcbRowIdeal (F := F) a hne i))).span_top
      (by rw [LinearMap.range_eq_top.mpr (NumberField.mixedEmbedding.euclidean.toMixed F).surjective]
          exact Set.subset_univ _)⟩
  haveI hzlat : IsZLattice ℝ (kcbIdealProd (F := F) (kcbRowIdeal (F := F) a hne)) :=
    ⟨pi_span_top _ (fun i => (inferInstance : IsZLattice ℝ
      (kcbIdealE (F := F) (kcbRowIdeal (F := F) a hne i))).span_top)⟩
  haveI : DiscreteTopology ↥(kcbIdealCoord (F := F) (kcbRowIdeal (F := F) a hne)) :=
    ZLattice.comap_discreteTopology ℝ (kcbIdealProd (F := F) (kcbRowIdeal (F := F) a hne))
      ((kcbEquiv F M).toContinuousLinearEquiv.continuous) (kcbEquiv F M).injective
  haveI : IsZLattice ℝ (kcbIdealCoord (F := F) (kcbRowIdeal (F := F) a hne)) :=
    ⟨ZLattice.comap_span_top ℝ (kcbIdealProd (F := F) (kcbRowIdeal (F := F) a hne)) hzlat.span_top
      (by intro x _; exact ⟨(kcbEquiv F M).symm x, by simp⟩)⟩
  -- monotonicity and the covolume of the ideal-product lattice
  have hmono := sic_covolume_mono (Submodule.map ((PhiE a).restrictScalars ℤ) (intLatE F N))
    (kcbIdealCoord (F := F) (kcbRowIdeal (F := F) a hne)) hsub
  have hcov := sic_covolume_kcbIdealCoord (F := F) (kcbRowIdeal (F := F) a hne)
  have hfin : ∏ i : Fin M, (∏ᶠ v : NumberField.FinitePlace F, (⨆ j : Fin N, v (a i j)))⁻¹
      = ∏ i : Fin M, ((FractionalIdeal.absNorm (kcbRowIdeal (F := F) a hne i :
          FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) : ℚ) : ℝ) := by
    rw [sic_finprod_inv_eq_absNorm a hne]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [kcbRowIdeal_coe]
  calc ((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
          Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ M *
        ∏ i : Fin M, (∏ᶠ v : NumberField.FinitePlace F, (⨆ j : Fin N, v (a i j)))⁻¹
      = (∏ i : Fin M, ((FractionalIdeal.absNorm (kcbRowIdeal (F := F) a hne i :
            FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers F)) F) : ℚ) : ℝ)) *
          ((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
            Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ M := by
        rw [hfin]; ring
    _ = ZLattice.covolume (kcbIdealCoord (F := F) (kcbRowIdeal (F := F) a hne)) volume :=
        hcov.symm
    _ ≤ ZLattice.covolume (Submodule.map ((PhiE a).restrictScalars ℤ) (intLatE F N)) volume :=
        hmono

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2AdjDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The place underlying a coordinate of the mixed embedding

The index type of the standard orthonormal basis of the mixed space of a number field `F` is
`NumberField.mixedEmbedding.index F = {w : InfinitePlace F // IsReal w} ⊕ ({w // IsComplex w} × Fin 2)`:
a real place contributes one real coordinate, while a complex place contributes two real
coordinates (real and imaginary part).  `stdPlace` is the map back to the infinite place.

This file is imported by `Submission.Work.BW.sieg2_det_adjoint_le` and by the lemmas delegated
for it.
-/

open NumberField

namespace Work.BW

noncomputable section

/-- The infinite place underlying a coordinate index of the mixed embedding. -/
def stdPlace {F : Type*} [Field F] [NumberField F]
    (s : NumberField.mixedEmbedding.index F) : NumberField.InfinitePlace F :=
  match s with
  | Sum.inl w => w.1
  | Sum.inr z => z.1.1

@[simp]
theorem stdPlace_inl {F : Type*} [Field F] [NumberField F]
    (w : {w : NumberField.InfinitePlace F // w.IsReal}) :
    stdPlace (Sum.inl w) = w.1 := rfl

@[simp]
theorem stdPlace_inr {F : Type*} [Field F] [NumberField F]
    (w : {w : NumberField.InfinitePlace F // w.IsComplex}) (k : Fin 2) :
    stdPlace (Sum.inr (w, k)) = w.1 := rfl

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.cardIndexEqFinrank -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

theorem cardIndexEqFinrank {F : Type*} [Field F] [NumberField F] :
    Fintype.card (NumberField.mixedEmbedding.index F) = Module.finrank ℚ F := by
  rw [← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F]
  simp [NumberField.mixedEmbedding.index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    NumberField.InfinitePlace.nrRealPlaces, NumberField.InfinitePlace.nrComplexPlaces,
    Nat.mul_comm]

end Work.BW

end

/- SOURCE: Submission.Work.BW.siegBlockRow -/
section
/-
Copyright: work of the Baker–Wüstholz formalisation team.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The place-block of multiplication on the mixed space

The mixed space `mixedSpace F = (∏_{w real} ℝ) × (∏_{w complex} ℂ)` is a product ring, so
multiplication by the mixed embedding `me α` of `α : F` acts place by place.  Consequently the
matrix of that multiplication in the standard basis `stdBasis F` has, in each row belonging to an
infinite place `w`, sum of squares equal to `(w α)²`.  This is the arithmetic input of the
"Hadamard per place" step of the sharp Bombieri–Vaaler kernel-lattice bound
(`Work.BW.sieg2_kernel_family`, step 3): it produces the sharp factor `N^{d/2}·∏_w (⨆_j w(a i j))`
with no loss.
-/

open NumberField
open scoped Classical

namespace Work.BW

noncomputable def siegPlaceOf {F : Type*} [Field F] [NumberField F] :
    NumberField.mixedEmbedding.index F → NumberField.InfinitePlace F :=
  Sum.elim (fun w => w.1) (fun p => p.1.1)

@[simp] lemma siegPlaceOf_inl {F : Type*} [Field F] [NumberField F]
    (w : {w : NumberField.InfinitePlace F // w.IsReal}) :
    siegPlaceOf (F := F) (Sum.inl w) = w.1 := rfl

@[simp] lemma siegPlaceOf_inr {F : Type*} [Field F] [NumberField F]
    (w : {w : NumberField.InfinitePlace F // w.IsComplex}) (j : Fin 2) :
    siegPlaceOf (F := F) (Sum.inr (w, j)) = w.1 := rfl

lemma sieg_stdBasis_repr_self_apply {F : Type*} [Field F] [NumberField F]
    (q' r : NumberField.mixedEmbedding.index F) :
    ((NumberField.mixedEmbedding.stdBasis F).repr (NumberField.mixedEmbedding.stdBasis F q')) r
      = if q' = r then 1 else 0 :=
  Module.Basis.repr_self_apply _ _ _

lemma sieg_real_coord {F : Type*} [Field F] [NumberField F] (α : F)
    (q' : NumberField.mixedEmbedding.index F) (w : {w : NumberField.InfinitePlace F // w.IsReal}) :
    ((NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q')) (Sum.inl w)
      = NumberField.InfinitePlace.embedding_of_isReal w.2 α
          * (if q' = (Sum.inl w : NumberField.mixedEmbedding.index F) then 1 else 0) := by
  rw [NumberField.mixedEmbedding.stdBasis_apply_isReal]
  rw [show (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q').1 w
      = (NumberField.mixedEmbedding F α).1 w * (NumberField.mixedEmbedding.stdBasis F q').1 w
      from by simp]
  rw [NumberField.mixedEmbedding.mixedEmbedding_apply_isReal]
  rw [← NumberField.mixedEmbedding.stdBasis_apply_isReal
        (NumberField.mixedEmbedding.stdBasis F q') w]
  congr 1
  exact sieg_stdBasis_repr_self_apply q' (Sum.inl w)

lemma sieg_complex_coord_fst {F : Type*} [Field F] [NumberField F] (α : F)
    (q' : NumberField.mixedEmbedding.index F) (w : {w : NumberField.InfinitePlace F // w.IsComplex}) :
    ((NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q'))
        (Sum.inr (w, 0))
      = Complex.re (w.1.embedding α) *
          (if q' = (Sum.inr (w, 0) : NumberField.mixedEmbedding.index F) then 1 else 0)
        - Complex.im (w.1.embedding α) *
          (if q' = (Sum.inr (w, 1) : NumberField.mixedEmbedding.index F) then 1 else 0) := by
  rw [NumberField.mixedEmbedding.stdBasis_apply_isComplex_fst]
  rw [show (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q').2 w
      = (NumberField.mixedEmbedding F α).2 w * (NumberField.mixedEmbedding.stdBasis F q').2 w
      from by simp]
  rw [NumberField.mixedEmbedding.mixedEmbedding_apply_isComplex]
  rw [Complex.mul_re]
  rw [← NumberField.mixedEmbedding.stdBasis_apply_isComplex_fst
        (NumberField.mixedEmbedding.stdBasis F q') w]
  rw [← NumberField.mixedEmbedding.stdBasis_apply_isComplex_snd
        (NumberField.mixedEmbedding.stdBasis F q') w]
  rw [sieg_stdBasis_repr_self_apply q' (Sum.inr (w, 0)),
      sieg_stdBasis_repr_self_apply q' (Sum.inr (w, 1))]

lemma sieg_complex_coord_snd {F : Type*} [Field F] [NumberField F] (α : F)
    (q' : NumberField.mixedEmbedding.index F) (w : {w : NumberField.InfinitePlace F // w.IsComplex}) :
    ((NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q'))
        (Sum.inr (w, 1))
      = Complex.re (w.1.embedding α) *
          (if q' = (Sum.inr (w, 1) : NumberField.mixedEmbedding.index F) then 1 else 0)
        + Complex.im (w.1.embedding α) *
          (if q' = (Sum.inr (w, 0) : NumberField.mixedEmbedding.index F) then 1 else 0) := by
  rw [NumberField.mixedEmbedding.stdBasis_apply_isComplex_snd]
  rw [show (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q').2 w
      = (NumberField.mixedEmbedding F α).2 w * (NumberField.mixedEmbedding.stdBasis F q').2 w
      from by simp]
  rw [NumberField.mixedEmbedding.mixedEmbedding_apply_isComplex]
  rw [Complex.mul_im]
  rw [← NumberField.mixedEmbedding.stdBasis_apply_isComplex_fst
        (NumberField.mixedEmbedding.stdBasis F q') w]
  rw [← NumberField.mixedEmbedding.stdBasis_apply_isComplex_snd
        (NumberField.mixedEmbedding.stdBasis F q') w]
  rw [sieg_stdBasis_repr_self_apply q' (Sum.inr (w, 0)),
      sieg_stdBasis_repr_self_apply q' (Sum.inr (w, 1))]

theorem sieg_block_row {F : Type*} [Field F] [NumberField F] (α : F)
    (q : NumberField.mixedEmbedding.index F) :
    ∑ q' : NumberField.mixedEmbedding.index F,
        ((NumberField.mixedEmbedding.stdBasis F).repr
          (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q')) q ^ 2
      = ‖(siegPlaceOf (F := F) q).embedding α‖ ^ 2 := by
  classical
  rcases q with w | ⟨w, j⟩
  · rw [siegPlaceOf_inl, NumberField.InfinitePlace.norm_embedding_eq,
      ← NumberField.InfinitePlace.norm_embedding_of_isReal w.2 α, Real.norm_eq_abs, sq_abs]
    have h : ∀ q', ((NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q')) (Sum.inl w)
        = NumberField.InfinitePlace.embedding_of_isReal w.2 α
            * (if q' = (Sum.inl w : NumberField.mixedEmbedding.index F) then 1 else 0) :=
      fun q' => sieg_real_coord α q' w
    rw [Finset.sum_congr rfl (fun q' _ => by rw [h q'])]
    rw [Finset.sum_eq_single (Sum.inl w)]
    · simp
    · intro b _ hb; simp [hb]
    · intro hh; exact absurd (Finset.mem_univ (Sum.inl w)) hh
  · fin_cases j
    · show (∑ q' : NumberField.mixedEmbedding.index F,
          ((NumberField.mixedEmbedding.stdBasis F).repr
            (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q'))
            (Sum.inr (w, (0 : Fin 2))) ^ 2)
        = ‖w.1.embedding α‖ ^ 2
      have h : ∀ q', ((NumberField.mixedEmbedding.stdBasis F).repr
          (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q'))
            (Sum.inr (w, (0 : Fin 2)))
          = Complex.re (w.1.embedding α)
              * (if q' = (Sum.inr (w, 0) : NumberField.mixedEmbedding.index F) then 1 else 0)
            - Complex.im (w.1.embedding α)
              * (if q' = (Sum.inr (w, 1) : NumberField.mixedEmbedding.index F) then 1 else 0) :=
        fun q' => sieg_complex_coord_fst α q' w
      rw [Finset.sum_congr rfl (fun q' _ => by rw [h q'])]
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hpt : ∀ q' : NumberField.mixedEmbedding.index F,
          (Complex.re (w.1.embedding α)
              * (if q' = (Sum.inr (w, 0) : NumberField.mixedEmbedding.index F) then 1 else 0)
            - Complex.im (w.1.embedding α)
              * (if q' = (Sum.inr (w, 1) : NumberField.mixedEmbedding.index F) then 1 else 0)) ^ 2
          = Complex.re (w.1.embedding α) ^ 2
              * (if q' = (Sum.inr (w, 0) : NumberField.mixedEmbedding.index F) then 1 else 0)
            + Complex.im (w.1.embedding α) ^ 2
              * (if q' = (Sum.inr (w, 1) : NumberField.mixedEmbedding.index F) then 1 else 0) := by
        intro q'
        by_cases h0 : q' = (Sum.inr (w, 0) : NumberField.mixedEmbedding.index F) <;>
          by_cases h1 : q' = (Sum.inr (w, 1) : NumberField.mixedEmbedding.index F) <;>
          simp_all <;> ring
      rw [Finset.sum_congr rfl (fun q' _ => hpt q'), Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [sq]
      simp
    · show (∑ q' : NumberField.mixedEmbedding.index F,
          ((NumberField.mixedEmbedding.stdBasis F).repr
            (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q'))
            (Sum.inr (w, (1 : Fin 2))) ^ 2)
        = ‖w.1.embedding α‖ ^ 2
      have h : ∀ q', ((NumberField.mixedEmbedding.stdBasis F).repr
          (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F q'))
            (Sum.inr (w, (1 : Fin 2)))
          = Complex.re (w.1.embedding α)
              * (if q' = (Sum.inr (w, 1) : NumberField.mixedEmbedding.index F) then 1 else 0)
            + Complex.im (w.1.embedding α)
              * (if q' = (Sum.inr (w, 0) : NumberField.mixedEmbedding.index F) then 1 else 0) :=
        fun q' => sieg_complex_coord_snd α q' w
      rw [Finset.sum_congr rfl (fun q' _ => by rw [h q'])]
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hpt : ∀ q' : NumberField.mixedEmbedding.index F,
          (Complex.re (w.1.embedding α)
              * (if q' = (Sum.inr (w, 1) : NumberField.mixedEmbedding.index F) then 1 else 0)
            + Complex.im (w.1.embedding α)
              * (if q' = (Sum.inr (w, 0) : NumberField.mixedEmbedding.index F) then 1 else 0)) ^ 2
          = Complex.re (w.1.embedding α) ^ 2
              * (if q' = (Sum.inr (w, 1) : NumberField.mixedEmbedding.index F) then 1 else 0)
            + Complex.im (w.1.embedding α) ^ 2
              * (if q' = (Sum.inr (w, 0) : NumberField.mixedEmbedding.index F) then 1 else 0) := by
        intro q'
        by_cases h0 : q' = (Sum.inr (w, 1) : NumberField.mixedEmbedding.index F) <;>
          by_cases h1 : q' = (Sum.inr (w, 0) : NumberField.mixedEmbedding.index F) <;>
          simp_all <;> ring
      rw [Finset.sum_congr rfl (fun q' _ => hpt q'), Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [sq]
      simp

end Work.BW

end

/- SOURCE: Submission.Work.BW.sumSqInnerMulK -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Sum of squares of one row of the matrix of `mulK`

Let `v = stdOrthonormalBasis F` be the orthonormal basis of the Euclidean mixed space
`KE F = mixedEmbedding.euclidean.mixedSpace F`.  For `α : F` and `ζ : index F`, the `ζ`-th row of
the matrix of the `ℝ`-linear map `mulK α` in this basis has sum of squares `(siegPlaceOf ζ α)²`:
this is the sharp "per place" arithmetic input of the Bombieri–Vaaler kernel-lattice bound.

The proof identifies the matrix entry with the corresponding entry of the matrix of
multiplication by `mixedEmbedding F α` in the basis `stdBasis F` (the two bases are intertwined by
the linear equivalence `toMixed F`), and then applies `Work.BW.sieg_block_row`.
-/

namespace Work.BW

open NumberField
open scoped Classical

/-- The `(ζ, η)` entry of the matrix of `mulK α` in the orthonormal basis equals the `(ζ, η)`
entry of the matrix of multiplication by `mixedEmbedding F α` in `stdBasis F`. -/
theorem inner_stdOrthonormalBasis_mulK {F : Type*} [Field F] [NumberField F] (α : F)
    (ζ η : NumberField.mixedEmbedding.index F) :
    inner ℝ ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F) ζ)
        (mulK α ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F) η))
      = ((NumberField.mixedEmbedding.stdBasis F).repr
          (NumberField.mixedEmbedding F α * NumberField.mixedEmbedding.stdBasis F η)) ζ := by
  set v := NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F with hv
  set V := NumberField.mixedEmbedding.stdBasis F with hV
  set e := NumberField.mixedEmbedding.euclidean.toMixed F with he
  have hmap : ∀ c, e (v c) = V c := by
    intro c
    have h := NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis_map_eq F
    have := congrArg (fun (b : Module.Basis (NumberField.mixedEmbedding.index F) ℝ
        (NumberField.mixedEmbedding.mixedSpace F)) => b c) h
    simpa [hv, hV, he] using this
  have hesymm : ∀ c, e.symm (V c) = v c :=
    fun c => by rw [← hmap c, ContinuousLinearEquiv.symm_apply_apply]
  have hmul : e (mulK α (v η)) = NumberField.mixedEmbedding F α * V η := by
    rw [mulK_apply, ContinuousLinearEquiv.apply_symm_apply, hmap η]
  have hexp : mulK α (v η) = e.symm (NumberField.mixedEmbedding F α * V η) := by
    rw [← hmul, ContinuousLinearEquiv.symm_apply_apply]
  have hrepr : (∑ c, (V.repr (NumberField.mixedEmbedding F α * V η)) c • V c)
      = NumberField.mixedEmbedding F α * V η := Module.Basis.sum_repr _ _
  have hsum : mulK α (v η) = ∑ c, (V.repr (NumberField.mixedEmbedding F α * V η)) c • v c := by
    rw [hexp]
    conv_lhs => rw [← hrepr]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [map_smul, hesymm c]
  rw [hsum]
  exact v.orthonormal.inner_right_fintype _ _

theorem sumSqInnerMulK {F : Type*} [Field F] [NumberField F] (α : F)
    (ζ : NumberField.mixedEmbedding.index F) :
    ∑ η : NumberField.mixedEmbedding.index F,
        (inner ℝ ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F) ζ)
          (Work.BW.mulK α ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F) η))) ^ 2
      = (Work.BW.siegPlaceOf ζ α) ^ 2 := by
  classical
  rw [Finset.sum_congr rfl (fun η _ => by rw [inner_stdOrthonormalBasis_mulK α ζ η])]
  rw [sieg_block_row α ζ]
  rw [NumberField.InfinitePlace.norm_embedding_eq]

end Work.BW

end

/- SOURCE: Submission.Work.BW.PhiMat_diag -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The diagonal of `PhiMat a * (PhiMat a)ᵀ`

`PhiMat a` is the matrix of the `ℝ`-linear map `Phi a` in the orthonormal basis
`stdOrthonormalBasis F` of the Euclidean mixed space.  Hence the `(p, p)` entry of
`PhiMat a * (PhiMat a)ᵀ` is the sum of squares of the entries of the `p`-th row of `PhiMat a`,
which is exactly the sum over `j` of the sums of squares of the entries of the matrix of
`mulK (a p.1 j)`.  By `Work.BW.sumSqInnerMulK` each of those per-`j` sums is
`(stdPlace p.2 (a p.1 j))²`.

The statement uses `stdPlace`, which is definitionally the same place map as `siegPlaceOf`.
-/

open NumberField

namespace Work.BW

theorem PhiMat_diag {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) (p : Fin M × NumberField.mixedEmbedding.index F) :
    ((Work.BW.PhiMat a) * (Work.BW.PhiMat a).transpose) p p =
      ∑ j : Fin N, (Work.BW.stdPlace p.2 (a p.1 j)) ^ 2 := by
  classical
  have hplace : ∀ q : NumberField.mixedEmbedding.index F,
      siegPlaceOf (F := F) q = stdPlace (F := F) q := by
    intro q
    rcases q with w | ⟨w, k⟩ <;> simp [siegPlaceOf, stdPlace]
  have hA : ∀ q : Fin N × NumberField.mixedEmbedding.index F,
      PhiMat a p q = inner ℝ
        (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F p.2)
        (mulK (a p.1 q.1)
          (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F q.2)) := by
    rintro ⟨j, s⟩
    simp only [PhiMat, Phi_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have h1 : ∀ q : Fin N × NumberField.mixedEmbedding.index F,
      PhiMat a p q * PhiMat a p q
        = (inner ℝ (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F p.2)
            (mulK (a p.1 q.1)
              (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F q.2))) ^ 2 := by
    intro q
    rw [hA q, sq]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_congr rfl (fun q _ => h1 q)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sumSqInnerMulK (a p.1 j) p.2, hplace p.2]

end Work.BW

end

/- SOURCE: Submission.Work.BW.prod_index_eq_prod_mult -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open NumberField

namespace Work.BW

noncomputable section

/-- For a function on the infinite places of a number field, the product over the index of the
mixed embedding (a real place contributes one coordinate, a complex place contributes two)
equals the product over the places weighted by their multiplicity. -/
lemma prod_index_eq_prod_mult_place {F : Type*} [Field F] [NumberField F]
    (g : NumberField.InfinitePlace F → ℝ) :
    ∏ s : NumberField.mixedEmbedding.index F, g (stdPlace s) =
      ∏ w : NumberField.InfinitePlace F, g w ^ w.mult := by
  rw [Fintype.prod_sum_type]
  simp only [stdPlace_inl]
  rw [Fintype.prod_prod_type]
  simp only [stdPlace_inr]
  rw [NumberField.InfinitePlace.prod_eq_prod_mul_prod]
  simp only [NumberField.InfinitePlace.mult_isReal, NumberField.InfinitePlace.mult_isComplex,
    Fin.prod_univ_two, pow_one, pow_two]

theorem prod_index_eq_prod_mult {F : Type*} [Field F] [NumberField F] {M : ℕ}
    (f : Fin M × NumberField.InfinitePlace F → ℝ) :
    ∏ p : Fin M × NumberField.mixedEmbedding.index F, f (p.1, Work.BW.stdPlace p.2) =
      ∏ i : Fin M, ∏ w : NumberField.InfinitePlace F, (f (i, w)) ^ w.mult := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl ?_
  intro i _
  exact prod_index_eq_prod_mult_place (fun w => f (i, w))

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.sum_sq_le_card_mul_sup_sq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For a number field `F`, an infinite place `w`, and any finite family `c : Fin N → F`, the sum
of the squares of the values `w (c j)` is bounded by `N` times the square of the supremum of those
values. Each value is nonnegative and bounded by the supremum, so term-wise squaring is monotone. -/
theorem sum_sq_le_card_mul_sup_sq {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (w : NumberField.InfinitePlace F) (c : Fin N → F) :
    ∑ j : Fin N, (w (c j)) ^ 2 ≤ (N : ℝ) * (⨆ j : Fin N, w (c j)) ^ 2 := by
  have hle : ∀ j : Fin N, w (c j) ≤ ⨆ j : Fin N, w (c j) := fun j =>
    le_ciSup (Set.finite_range (fun j : Fin N => w (c j))).bddAbove j
  calc ∑ j : Fin N, (w (c j)) ^ 2
      ≤ ∑ _j : Fin N, (⨆ j : Fin N, w (c j)) ^ 2 :=
        Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (apply_nonneg w (c j)) (hle j) 2)
    _ = (N : ℝ) * (⨆ j : Fin N, w (c j)) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_det_adjoint_le -/
section


/-!
# The Gram-determinant bound `√det (A Aᵀ) ≤ N^{M·[F:ℚ]/2} ∏ᵢ ∏_w (sup_j w(aᵢⱼ))^{mult w}`

For a number field `F` and a matrix `a : Fin M → Fin N → F`, let
`A = PhiE a : ℝ^{N·d} → ℝ^{M·d}` be the matrix of the `ℝ`-linear map `Φ a` in the orthonormal
basis of the Euclidean mixed space (`d = [F : ℚ]`, so `A = PhiMat a`).  This file shows

`√det (A Aᵀ) ≤ N^{M·d/2} ∏ᵢ ∏_w (⨆ⱼ w (aᵢⱼ))^{w.mult}`,

the archimedean factor in Bombieri–Vaaler type kernel-lattice estimates.

The proof is Hadamard's inequality for the positive semidefinite matrix `A Aᵀ` together with the
computation of its diagonal entries: in the mixed space, multiplication by `aᵢⱼ` acts
componentwise on the coordinates of the infinite places, so the `(i,c)`-row of `A` has squared
norm `∑ⱼ (w (aᵢⱼ))²` where `w` is the place of the coordinate `c`.  Each such row norm is at most
`N · (⨆ⱼ w (aᵢⱼ))²`, and the product over `Fin M × index F` of `⨆ⱼ w (aᵢⱼ)` is the product over
the places weighted by `w.mult`.
-/

open scoped Classical
open NumberField

namespace Work.BW

/-- For a real matrix `A`, the determinant of the endomorphism `A Aᵀ` of `ℝ^m` (computed as
`A.toEuclideanLin ∘ (A.toEuclideanLin)†`) equals the determinant of the matrix `A * Aᵀ`. -/
theorem toEuclideanLin_det_comp_adjoint {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    LinearMap.det (((A.toEuclideanLin).toContinuousLinearMap.comp
        (A.toEuclideanLin).toContinuousLinearMap.adjoint) :
        EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m) = (A * A.transpose).det := by
  have hcomp : (((A.toEuclideanLin).toContinuousLinearMap.comp
        (A.toEuclideanLin).toContinuousLinearMap.adjoint) :
        EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m)
      = A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin := by
    rw [ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.adjoint_toLinearMap]
    rfl
  rw [hcomp]
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← Matrix.toLpLin_mul 2 2 2 A A.transpose]
  change LinearMap.det (Matrix.toEuclideanLin (A * A.transpose)) = (A * A.transpose).det
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.det_toLin _ _

theorem sieg2_det_adjoint_le {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) :
    Real.sqrt (LinearMap.det (((PhiE a).toContinuousLinearMap.comp
        (PhiE a).toContinuousLinearMap.adjoint) :
        EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))) ≤
      (N : ℝ) ^ ((M : ℝ) * (Module.finrank ℚ F : ℝ) / 2) *
        ∏ i : Fin M, ∏ w : NumberField.InfinitePlace F,
          (⨆ j : Fin N, w (a i j)) ^ w.mult := by
  -- Reduce the left-hand side to the determinant of the matrix `PhiMat a * (PhiMat a)ᵀ`.
  rw [show PhiE a = Matrix.toEuclideanLin (PhiMat a) from rfl]
  rw [toEuclideanLin_det_comp_adjoint (PhiMat a)]
  have hpsd : (PhiMat a * (PhiMat a).transpose).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (PhiMat a)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  -- Hadamard's inequality for the positive semidefinite matrix `A Aᵀ`.
  have hhad : (PhiMat a * (PhiMat a).transpose).det ≤
      ∏ p, (PhiMat a * (PhiMat a).transpose) p p :=
    gramHadamard_posSemidef _ hpsd
  refine le_trans (Real.sqrt_le_sqrt hhad) ?_
  rw [Real.sqrt_prod Finset.univ (fun p _ => hpsd.diag_nonneg (i := p))]
  -- The arithmetic of the exponents.
  have hsqrtpow : (Real.sqrt (N : ℝ)) ^
        (M * Fintype.card (NumberField.mixedEmbedding.index F))
      = (N : ℝ) ^ ((M : ℝ) * (Module.finrank ℚ F : ℝ) / 2) := by
    rw [cardIndexEqFinrank]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1
    push_cast
    ring
  -- The product over `Fin M × index F` grouped by place.
  have hprodidx : (∏ p : Fin M × NumberField.mixedEmbedding.index F,
        ⨆ j : Fin N, stdPlace p.2 (a p.1 j))
      = ∏ i : Fin M, ∏ w : NumberField.InfinitePlace F,
          (⨆ j : Fin N, w (a i j)) ^ w.mult :=
    prod_index_eq_prod_mult (fun z : Fin M × NumberField.InfinitePlace F =>
      ⨆ j : Fin N, z.2 (a z.1 j))
  -- Row norm bound.
  have hstep : (∏ p : Fin M × NumberField.mixedEmbedding.index F,
        Real.sqrt ((PhiMat a * (PhiMat a).transpose) p p))
      ≤ ∏ p : Fin M × NumberField.mixedEmbedding.index F,
          (Real.sqrt (N : ℝ) * (⨆ j : Fin N, stdPlace p.2 (a p.1 j))) := by
    refine Finset.prod_le_prod (fun p _ => Real.sqrt_nonneg _) (fun p _ => ?_)
    rw [PhiMat_diag a p]
    refine le_trans (Real.sqrt_le_sqrt
      (sum_sq_le_card_mul_sup_sq (stdPlace p.2) (fun j => a p.1 j))) ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg N),
      Real.sqrt_sq (Real.iSup_nonneg (fun j => apply_nonneg _ _))]
  refine le_trans hstep ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, hsqrtpow, hprodidx]

end Work.BW

end

/- SOURCE: Submission.Work.BW.covolume_comap_linearEquiv -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- For a continuous linear equivalence `T` between finite-dimensional real inner product spaces,
`√(det (T.adjoint ∘ T))` is the norm-determinant of `T` (the volume scaling factor of `T`). -/
theorem sqrt_det_adjoint_comp_eq_normDet {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E ≃L[ℝ] F) :
    Real.sqrt (LinearMap.det
        (((T : E →L[ℝ] F).adjoint.comp (T : E →L[ℝ] F) : E →L[ℝ] E) : E →ₗ[ℝ] E))
      = ((T : E →L[ℝ] F) : E →ₗ[ℝ] F).normDet := by
  have hsq : ((T : E →L[ℝ] F) : E →ₗ[ℝ] F).normDet ^ 2
      = LinearMap.det
          (((T : E →L[ℝ] F).adjoint.comp (T : E →L[ℝ] F) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    have h := LinearMap.normDet_sq (f := ((T : E →L[ℝ] F) : E →ₗ[ℝ] F))
    simp only [ContinuousLinearMap.adjoint_toLinearMap] at h
    simpa using h
  rw [← Real.sqrt_sq (LinearMap.normDet_nonneg _), hsq]

/-- **Change of variables for the covolume of a ℤ-lattice.**  Pulling back a ℤ-lattice `N` along a
continuous linear equivalence `T` multiplies its covolume by the norm-determinant (the volume
scaling factor) of `T`. -/
theorem covolume_comap_mul_normDet {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F]
    (T : E ≃L[ℝ] F) (N : Submodule ℤ F) [DiscreteTopology ↥N] [IsZLattice ℝ N] :
    ZLattice.covolume (ZLattice.comap ℝ N T.toLinearMap) MeasureTheory.volume *
      ((T : E →L[ℝ] F) : E →ₗ[ℝ] F).normDet = ZLattice.covolume N MeasureTheory.volume := by
  classical
  -- A ℤ-basis of `N`, transported to a ℤ-basis of `T ⁻¹' N`, and the associated ℝ-bases.
  let b := Module.Free.chooseBasis ℤ ↥N
  let bE : Module.Basis (Module.Free.ChooseBasisIndex ℤ ↥N) ℝ F := b.ofZLatticeBasis ℝ N
  let b' : Module.Basis (Module.Free.ChooseBasisIndex ℤ ↥N) ℤ ↥(ZLattice.comap ℝ N T.toLinearMap) :=
    b.ofZLatticeComap ℝ N T.toLinearEquiv
  let bE' : Module.Basis (Module.Free.ChooseBasisIndex ℤ ↥N) ℝ E :=
    b'.ofZLatticeBasis ℝ (ZLattice.comap ℝ N T.toLinearMap)
  -- The ℝ-basis of `E` is the image of the ℝ-basis of `F` under `T.symm`.
  have hbE' : bE' = bE.map (T.symm : F ≃ₗ[ℝ] E) := Module.Basis.ofZLatticeBasis_comap ℝ N T b
  -- hence `T` maps it back to the ℝ-basis of `F`.
  have hbmap : bE'.map (T : E ≃ₗ[ℝ] F) = bE := by
    rw [hbE']
    ext i
    simp [Module.Basis.map_apply]
  -- consequently `T` maps the fundamental domain of `T ⁻¹' N` onto that of `N`.
  have himg1 := ZSpan.map_fundamentalDomain bE' (T : E ≃ₗ[ℝ] F)
  have himg : ⇑((T : E →L[ℝ] F) : E →ₗ[ℝ] F) '' ZSpan.fundamentalDomain bE' =
      ZSpan.fundamentalDomain bE := by
    rw [show ⇑((T : E →L[ℝ] F) : E →ₗ[ℝ] F) = ⇑(T : E ≃ₗ[ℝ] F) from rfl, himg1, hbmap]
  -- the volume of the image is the volume scaled by the norm-determinant.
  have hvol := LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
      (((T : E →L[ℝ] F)) : E →ₗ[ℝ] F) (ZSpan.fundamentalDomain bE')
  rw [himg] at hvol
  have hvol' : (MeasureTheory.Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) :
      MeasureTheory.Measure F) =
      MeasureTheory.volume := by
    rw [LinearEquiv.finrank_eq (T : E ≃ₗ[ℝ] F)]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [hvol'] at hvol
  have hvolfin : MeasureTheory.volume (ZSpan.fundamentalDomain bE') ≠ ⊤ :=
    ne_of_lt (ZSpan.fundamentalDomain_isBounded bE').measure_lt_top
  -- pass to real-valued measures
  have hreal : MeasureTheory.volume.real (ZSpan.fundamentalDomain bE) =
      ((T : E →L[ℝ] F) : E →ₗ[ℝ] F).normDet *
        MeasureTheory.volume.real (ZSpan.fundamentalDomain bE') := by
    have h := congrArg ENNReal.toReal hvol
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _)] at h
    simpa only [MeasureTheory.Measure.real] using h
  -- both covolumes are the volumes of the corresponding fundamental domains
  have hN : ZLattice.covolume N MeasureTheory.volume =
      MeasureTheory.volume.real (ZSpan.fundamentalDomain bE) :=
    ZLattice.covolume_eq_measure_fundamentalDomain N MeasureTheory.volume
      (ZLattice.isAddFundamentalDomain b MeasureTheory.volume)
  have hcomap : ZLattice.covolume (ZLattice.comap ℝ N T.toLinearMap) MeasureTheory.volume =
      MeasureTheory.volume.real (ZSpan.fundamentalDomain bE') :=
    ZLattice.covolume_eq_measure_fundamentalDomain _ MeasureTheory.volume
      (ZLattice.isAddFundamentalDomain b' MeasureTheory.volume)
  rw [hcomap, hN, hreal, mul_comm]

theorem covolume_comap_linearEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F]
    (T : E ≃L[ℝ] F) (N : Submodule ℤ F) [DiscreteTopology ↥N] [IsZLattice ℝ N] :
    ZLattice.covolume (ZLattice.comap ℝ N T.toLinearMap) MeasureTheory.volume *
      Real.sqrt (LinearMap.det (((T : E →L[ℝ] F).adjoint.comp (T : E →L[ℝ] F) : E →L[ℝ] E) : E →ₗ[ℝ] E))
      = ZLattice.covolume N MeasureTheory.volume := by
  rw [sqrt_det_adjoint_comp_eq_normDet]
  exact covolume_comap_mul_normDet T N

end Work.BW

end

/- SOURCE: Submission.Work.BW.covolume_prodEquivOfIsCompl_measurePreserving -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The linear isomorphism `K × Kᗮ ≃ E`, `(x, y) ↦ x + y`, is measure preserving for the
Lebesgue (Haar) volumes. This is because it is the composition of the linear isometry
equivalence `K.orthogonalDecomposition.symm` with the `L²`-product identification, both of
which are volume preserving. -/
theorem covolume_prodEquivOfIsCompl_measurePreserving {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (h : IsCompl K Kᗮ) :
    MeasureTheory.MeasurePreserving (K.prodEquivOfIsCompl Kᗮ h : ↥K × ↥Kᗮ → E)
      MeasureTheory.volume MeasureTheory.volume := by
  -- `prodEquivOfIsCompl` is the map `(x, y) ↦ x + y`.
  have hfval : (K.prodEquivOfIsCompl Kᗮ h : ↥K × ↥Kᗮ → E)
      = fun x => (x.1 : E) + x.2 := rfl
  rw [hfval]
  -- It factors as `K.orthogonalDecomposition.symm ∘ WithLp.ofLp`.
  have hfeq : (⇑K.orthogonalDecomposition.symm : WithLp 2 (↥K × ↥Kᗮ) → E)
      = (fun x : ↥K × ↥Kᗮ => (x.1 : E) + x.2) ∘ WithLp.ofLp := by
    funext a
    simp [Submodule.orthogonalDecomposition_symm_apply]
  -- `K.orthogonalDecomposition.symm` is a linear isometry equivalence, hence measure preserving.
  have hm : MeasureTheory.MeasurePreserving
      (⇑K.orthogonalDecomposition.symm : WithLp 2 (↥K × ↥Kᗮ) → E)
      MeasureTheory.volume MeasureTheory.volume :=
    LinearIsometryEquiv.measurePreserving K.orthogonalDecomposition.symm
  -- The `L²`-product identification is measure preserving.
  have ho : MeasureTheory.MeasurePreserving
      (WithLp.ofLp : WithLp 2 (↥K × ↥Kᗮ) → ↥K × ↥Kᗮ)
      MeasureTheory.volume MeasureTheory.volume :=
    WithLp.volume_preserving_ofLp ↥K ↥Kᗮ
  have hmapo : MeasureTheory.Measure.map
      (WithLp.ofLp : WithLp 2 (↥K × ↥Kᗮ) → ↥K × ↥Kᗮ)
      (MeasureTheory.volume : MeasureTheory.Measure (WithLp 2 (↥K × ↥Kᗮ)))
      = (MeasureTheory.volume : MeasureTheory.Measure (↥K × ↥Kᗮ)) := ho.map_eq
  refine ⟨?_, ?_⟩
  · fun_prop
  · have h1 : MeasureTheory.Measure.map (fun x : ↥K × ↥Kᗮ => (x.1 : E) + x.2)
          (MeasureTheory.volume : MeasureTheory.Measure (↥K × ↥Kᗮ))
        = MeasureTheory.Measure.map
            ((fun x : ↥K × ↥Kᗮ => (x.1 : E) + x.2) ∘ WithLp.ofLp)
            (MeasureTheory.volume : MeasureTheory.Measure (WithLp 2 (↥K × ↥Kᗮ))) := by
      rw [← hmapo]
      exact MeasureTheory.Measure.map_map
        (f := (WithLp.ofLp : WithLp 2 (↥K × ↥Kᗮ) → ↥K × ↥Kᗮ))
        (g := fun x : ↥K × ↥Kᗮ => (x.1 : E) + x.2) (by fun_prop) ho.measurable
    have h2 : MeasureTheory.Measure.map
            ((fun x : ↥K × ↥Kᗮ => (x.1 : E) + x.2) ∘ WithLp.ofLp)
            (MeasureTheory.volume : MeasureTheory.Measure (WithLp 2 (↥K × ↥Kᗮ)))
        = (MeasureTheory.volume : MeasureTheory.Measure E) := by
      rw [← hfeq]
      exact hm.map_eq
    exact h1.trans h2

end Work.BW

end

/- SOURCE: Submission.Work.BW.covolume_kernel_mul_image -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace Work.BW

open MeasureTheory

/-- For a linear isomorphism `T` between finite-dimensional real inner product spaces,
the two composites of the adjoint with `T` have the same determinant. -/
theorem det_adjoint_comp_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (T : E ≃L[ℝ] F) :
    LinearMap.det (((T : E →L[ℝ] F).comp (T : E →L[ℝ] F).adjoint : F →L[ℝ] F) : F →ₗ[ℝ] F) =
      LinearMap.det (((T : E →L[ℝ] F).adjoint.comp (T : E →L[ℝ] F) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  rw [← LinearMap.det_conj
    (f := (((T : E →L[ℝ] F).adjoint.comp (T : E →L[ℝ] F) : E →L[ℝ] E) : E →ₗ[ℝ] E))
    (e := (T : E ≃ₗ[ℝ] F))]
  congr 1
  ext x
  simp [LinearMap.comp_apply]

theorem covolume_kernel_mul_image_aux {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      [MeasurableSpace W] [BorelSpace W]
    (f : V →L[ℝ] W) (hf : Function.Surjective f)
    (K : Submodule ℝ V) (hK : K = LinearMap.ker (f : V →ₗ[ℝ] W))
    (L : Submodule ℤ V) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    (Λ : Submodule ℤ ↥K) (hΛ : ∀ x : ↥K, x ∈ Λ ↔ (x : V) ∈ L)
    [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
    (M : Submodule ℤ W) (hM : ∀ y : W, y ∈ M ↔ ∃ x ∈ L, f x = y)
    [DiscreteTopology ↥M] [IsZLattice ℝ M] :
    ZLattice.covolume Λ MeasureTheory.volume * ZLattice.covolume M MeasureTheory.volume
      = ZLattice.covolume L MeasureTheory.volume *
        Real.sqrt (LinearMap.det ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W)) := by
  haveI : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  have hmemK : ∀ x : V, x ∈ K ↔ f x = 0 := by
    intro x
    rw [hK, LinearMap.mem_ker]
    rfl
  -- A : the restriction of `f` to `Kᗮ`
  have hkerA : (f.comp Kᗮ.subtypeL).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx1 : (x : V) ∈ K := (hmemK _).mpr (by simpa using LinearMap.mem_ker.mp hx)
    have hx2 : (x : V) ∈ K ⊓ Kᗮ := ⟨hx1, x.2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hx2
    simpa using hx2
  have hrangeA : (f.comp Kᗮ.subtypeL).range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    obtain ⟨v, hv⟩ := hf w
    obtain ⟨κ, hκ, p, hp, hvp⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) v
    refine ⟨⟨p, hp⟩, ?_⟩
    have hκ0 : f κ = 0 := (hmemK κ).mp hκ
    show (f.comp Kᗮ.subtypeL) ⟨p, hp⟩ = w
    rw [← hv, hvp, map_add, hκ0, zero_add]
    rfl
  let Ae : ↥(Kᗮ) ≃L[ℝ] W := ContinuousLinearEquiv.ofBijective (f.comp Kᗮ.subtypeL) hkerA hrangeA
  have hAefn : ∀ y : ↥(Kᗮ), Ae y = f (y : V) := by
    intro y
    rw [show Ae = ContinuousLinearEquiv.ofBijective (f.comp Kᗮ.subtypeL) hkerA hrangeA from rfl,
      ContinuousLinearEquiv.coeFn_ofBijective]
    rfl
  have hAAc : ((Ae : ↥(Kᗮ) →L[ℝ] W).comp (Ae : ↥(Kᗮ) →L[ℝ] W).adjoint : W →L[ℝ] W)
      = (f.comp f.adjoint : W →L[ℝ] W) := by
    have h1 : (Ae : ↥(Kᗮ) →L[ℝ] W) = f.comp Kᗮ.subtypeL :=
      ContinuousLinearEquiv.coe_ofBijective ..
    rw [h1, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL]
    ext w
    have hmem : (f.adjoint w : V) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [ContinuousLinearMap.adjoint_inner_right, (hmemK u).mp hu, inner_zero_left]
    have hproj : ((Kᗮ).subtypeL ((Kᗮ).orthogonalProjectionOnto (f.adjoint w)) : V)
        = (f.adjoint w : V) :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := Kᗮ)
        (v := (⟨(f.adjoint w : V), hmem⟩ : ↥(Kᗮ))))
    show f ((Kᗮ).subtypeL ((Kᗮ).orthogonalProjectionOnto (f.adjoint w))) = f (f.adjoint w)
    rw [hproj]
  have hAA : (((Ae : ↥(Kᗮ) →L[ℝ] W).comp (Ae : ↥(Kᗮ) →L[ℝ] W).adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W)
      = ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W) := by
    rw [hAAc]
  -- the product lattice
  let Θ : (↥K × ↥(Kᗮ)) ≃L[ℝ] V :=
    (K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal).toContinuousLinearEquiv
  let L' : Submodule ℤ (↥K × ↥(Kᗮ)) := ZLattice.comap ℝ L Θ.toLinearMap
  let M' : Submodule ℤ ↥(Kᗮ) := ZLattice.comap ℝ M Ae.toLinearMap
  have hΘapply : ∀ x : ↥K × ↥(Kᗮ), Θ x = (x.1 : V) + (x.2 : V) := by
    intro x
    simp [Θ, Submodule.coe_prodEquivOfIsCompl']
  have hΛ' : ∀ x : ↥K, x ∈ Λ ↔ (x, 0) ∈ L' := by
    intro x
    rw [hΛ x]
    show (x : V) ∈ L ↔ Θ (x, 0) ∈ L
    rw [hΘapply]
    simp
  have hM' : ∀ y : ↥(Kᗮ), y ∈ M' ↔ ∃ x : ↥K, (x, y) ∈ L' := by
    intro y
    have hM'eq : y ∈ M' ↔ Ae y ∈ M := by
      have h := (Submodule.mem_comap (p := M)
        (f := (Ae.toLinearMap.restrictScalars ℤ)) (x := y))
      exact h
    rw [hM'eq, hM]
    constructor
    · rintro ⟨v, hvL, hfv⟩
      obtain ⟨κ, hκ, p, hp, hvp⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) v
      have hpy : (⟨p, hp⟩ : ↥(Kᗮ)) = y := by
        apply Ae.injective
        rw [hAefn, ← hfv, hvp, map_add, (hmemK κ).mp hκ, zero_add]
      refine ⟨⟨κ, hκ⟩, ?_⟩
      show Θ ((⟨κ, hκ⟩ : ↥K), y) ∈ L
      rw [hΘapply]
      rw [show ((⟨κ, hκ⟩ : ↥K) : V) + (y : V) = v from by rw [hvp, ← congrArg Subtype.val hpy]]
      exact hvL
    · rintro ⟨x, hx⟩
      have hxL : Θ (x, y) ∈ L := hx
      refine ⟨Θ (x, y), hxL, ?_⟩
      rw [hΘapply, map_add, (hmemK (x : V)).mp x.2, zero_add]
      exact (hAefn y).symm
  haveI : Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure (↥K × ↥(Kᗮ))) := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    infer_instance
  have hprod : ZLattice.covolume L' MeasureTheory.volume
      = ZLattice.covolume Λ MeasureTheory.volume * ZLattice.covolume M' MeasureTheory.volume :=
    covolume_prod L' Λ hΛ' M' hM'
  have hMP : MeasureTheory.MeasurePreserving Θ MeasureTheory.volume MeasureTheory.volume := by
    have h := covolume_prodEquivOfIsCompl_measurePreserving K K.isCompl_orthogonal
    simpa [Θ, LinearEquiv.coe_toContinuousLinearEquiv] using h
  have htrans : ZLattice.covolume L' MeasureTheory.volume
      = ZLattice.covolume L MeasureTheory.volume :=
    ZLattice.covolume_comap (L := L) (μ := (MeasureTheory.volume : MeasureTheory.Measure V))
      (ν := (MeasureTheory.volume : MeasureTheory.Measure (↥K × ↥(Kᗮ)))) (e := Θ) hMP
  have hscale := covolume_comap_linearEquiv Ae M
  have hdet : LinearMap.det (((Ae : ↥(Kᗮ) →L[ℝ] W).adjoint.comp (Ae : ↥(Kᗮ) →L[ℝ] W)
        : ↥(Kᗮ) →L[ℝ] ↥(Kᗮ)) : ↥(Kᗮ) →ₗ[ℝ] ↥(Kᗮ))
      = LinearMap.det ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W) := by
    rw [← det_adjoint_comp_eq Ae]
    exact congrArg (fun g => LinearMap.det (g : W →ₗ[ℝ] W)) hAA
  have hscale' : ZLattice.covolume M' MeasureTheory.volume *
      Real.sqrt (LinearMap.det ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W))
      = ZLattice.covolume M MeasureTheory.volume := by
    rw [← hdet]
    exact hscale
  calc ZLattice.covolume Λ MeasureTheory.volume * ZLattice.covolume M MeasureTheory.volume
      = ZLattice.covolume Λ MeasureTheory.volume *
          (ZLattice.covolume M' MeasureTheory.volume *
            Real.sqrt (LinearMap.det ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W))) := by
        rw [hscale']
    _ = (ZLattice.covolume Λ MeasureTheory.volume * ZLattice.covolume M' MeasureTheory.volume) *
          Real.sqrt (LinearMap.det ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W)) := by ring
    _ = ZLattice.covolume L' MeasureTheory.volume *
          Real.sqrt (LinearMap.det ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W)) := by
        rw [hprod]
    _ = ZLattice.covolume L MeasureTheory.volume *
          Real.sqrt (LinearMap.det ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W)) := by
        rw [htrans]

/-- **Kernel-lattice covolume (duality).**

Let `V`, `W` be finite-dimensional real inner product spaces, `f : V →L[ℝ] W` surjective with kernel
`K`, `L ⊆ V` a ℤ-lattice, `Λ = L ∩ K` (assumed to *span* `K` over `ℝ`, i.e. "rational with respect
to `K`" — this is exactly the `IsZLattice ℝ Λ` instance below) and `M = f '' L`.  Then

  `covol(Λ) · covol(M) = covol(L) · √det(f ∘ f†)`,

where `f†` is the adjoint of `f`; `√det(f ∘ f†)` is the Jacobian of `f` on `(ker f)ᵖᵉʳᵖ`, i.e. the
ℓ² coarea constant.  All three covolumes are those of the *Lebesgue* (Haar) measures of the inner
product structures: this is what makes the identity true, and it is precisely where the earlier
attempt at this statement (`BW/covolumeKernel`, declared FALSE) went wrong — the kernel must be
measured with the ℓ² structure inherited from `V`, which is why `e` below is an isometry from
`EuclideanSpace ℝ (Fin k)` onto `↥K`, so that `Measure.map e volume` is the Lebesgue measure of `K`
inherited from `V` (not the sup-norm normalisation).  The two default measures are the canonical
inner-product Haar measures (`MeasureTheory.volume`).

Proof: take a ℤ-basis `λ₁,…,λ_k` of `Λ` and lifts `v₁,…,v_m ∈ L` whose `f`-images form a ℤ-basis of
`M`; the exact sequence `0 → Λ → L → M → 0` splits (`M` is free), so `(λ, v)` is a ℤ-basis of `L`;
in orthonormal coordinates adapted to `V = K ⊕ Kᵖᵉʳᵖ` its coordinate matrix is block upper
triangular, and `det = det(K-part) · det(Kᵖᵉʳᵖ-part)` is the identity.  Usable interfaces:
`Real.sqrt (B.det)` (the Gram determinant) for an explicit matrix, `ZLattice.covolume_eq_measure_fundamentalDomain`
to compute `covol(L)` and `covol(M)`. -/
theorem covolume_kernel_mul_image {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      [MeasurableSpace W] [BorelSpace W]
    (f : V →L[ℝ] W) (hf : Function.Surjective f) {k : ℕ}
    (e : EuclideanSpace ℝ (Fin k) ≃ᵢ ↥(LinearMap.ker (f : V →ₗ[ℝ] W)))
    (L : Submodule ℤ V) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    (Λ : Submodule ℤ ↥(LinearMap.ker (f : V →ₗ[ℝ] W)))
    (hΛ : ∀ x : ↥(LinearMap.ker (f : V →ₗ[ℝ] W)), x ∈ Λ ↔ (x : V) ∈ L)
    [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
    (M : Submodule ℤ W) (hM : ∀ y : W, y ∈ M ↔ ∃ x ∈ L, f x = y)
    [DiscreteTopology ↥M] [IsZLattice ℝ M] :
    ZLattice.covolume Λ (MeasureTheory.Measure.map e MeasureTheory.volume) * ZLattice.covolume M
      = ZLattice.covolume L *
        Real.sqrt (LinearMap.det ((f.comp f.adjoint : W →L[ℝ] W) : W →ₗ[ℝ] W)) := by
  rw [covolume_isometry_map_volume e]
  exact covolume_kernel_mul_image_aux f hf (LinearMap.ker (f : V →ₗ[ℝ] W)) rfl L Λ hΛ M hM

end Work.BW

end

/- SOURCE: Submission.Work.BW.covolume_span_eq_sqrt_gram_det -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Module MeasureTheory

/-- **Covolume of the ℤ-span of a real basis = `√|det Gram|`** (abstract form).

Let `E` be a finite-dimensional real inner product space and `b : Fin k → E` a real basis (so
`k = dim E`).  Then the covolume of the ℤ-lattice `∑ ℤ·bᵢ` with respect to the Lebesgue (ℓ²)
measure of `E` is the square root of the absolute value of the Gram determinant of `b`.

The proof uses an orthonormal basis `c` of `E`, rewrites `covolume` as the measure of the
fundamental domain `ZSpan.fundamentalDomain b`, changes the basis of that fundamental domain to
`c` (picking up `|det|` of the change-of-basis matrix), uses that the fundamental domain of an
orthonormal basis has measure `1`, and finally identifies `|det|` of the change-of-basis matrix
with `√|det Gram|` through `Matrix.gram_eq_conjTranspose_mul`. -/
theorem covolume_span_basis_eq_sqrt_gram_det {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (b : Basis (Fin k) ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range ⇑b)) (MeasureTheory.volume : Measure E)
      = Real.sqrt |(Matrix.gram ℝ ⇑b).det| := by
  classical
  -- an orthonormal basis indexed by `Fin k`
  have hfr : Module.finrank ℝ E = k := by
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  let e : Fin (Module.finrank ℝ E) ≃ Fin k := Fintype.equivOfCardEq (by simp [hfr])
  let c : OrthonormalBasis (Fin k) ℝ E := (stdOrthonormalBasis ℝ E).reindex e
  have hdisc : DiscreteTopology ↥(Submodule.span ℤ (Set.range (⇑b : Fin k → E))) :=
    inferInstance
  have hzlat : IsZLattice ℝ (Submodule.span ℤ (Set.range (⇑b : Fin k → E))) := inferInstance
  -- covolume = volume of the fundamental domain of `b`
  have h1 : ZLattice.covolume (Submodule.span ℤ (Set.range ⇑b)) (MeasureTheory.volume : Measure E)
      = (MeasureTheory.volume : Measure E).real (ZSpan.fundamentalDomain b) :=
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain b _)
  -- change of basis to the orthonormal basis `c`
  have h2 : (MeasureTheory.volume : Measure E).real (ZSpan.fundamentalDomain b)
      = |c.toBasis.det ⇑b| *
        (MeasureTheory.volume : Measure E).real (ZSpan.fundamentalDomain c.toBasis) :=
    ZSpan.measureReal_fundamentalDomain b _ c.toBasis
  -- the fundamental domain of an orthonormal basis has measure one
  -- (already in the tree: `Work.BW.volume_real_fundamentalDomain_orthonormalBasis`)
  have h3 : (MeasureTheory.volume : Measure E).real (ZSpan.fundamentalDomain c.toBasis) = 1 :=
    Work.BW.volume_real_fundamentalDomain_orthonormalBasis c
  -- the change-of-basis determinant is the square root of the Gram determinant
  have h4 : |c.toBasis.det ⇑b| = Real.sqrt |(Matrix.gram ℝ ⇑b).det| := by
    have hm : (Matrix.of fun i j => (c.repr (⇑b j)).ofLp i) = c.toBasis.toMatrix ⇑b := by
      ext i j
      simp [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rw [Basis.det_apply, Matrix.gram_eq_conjTranspose_mul c ⇑b, hm,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_mul, Matrix.det_transpose,
      abs_mul, ← sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (abs_nonneg _)]
  rw [h1, h2, h3, mul_one, h4]

/-- **Gram determinant = ℓ² covolume (the coordinate↔abstract bridge).**

Let `V` be a real subspace of a Euclidean space, `v : Fin k → V` a `ℝ`-basis of `V` (so
`k = dim V`), and `e : EuclideanSpace ℝ (Fin k) ≃ᵢ V` an isometry of the Euclidean model onto `V`
(whose norm is the one inherited from the ambient Euclidean space, so such an `e` exists as soon as
`V` is finite-dimensional).  Then

  `covol(ℤ-span(v)) = √|det (i j ↦ ⟪v i, v j⟫)|`,

the covolume on the left being taken with respect to the measure transported by the isometry `e`
from the Lebesgue measure of `EuclideanSpace ℝ (Fin k)` — i.e. the ℓ² (Lebesgue) measure of `V`
itself, *not* any sup-norm normalisation.

This is the bridge that makes the *duality identity* `Work.BW.covolume_kernel_mul_image` (proved,
stated for abstract inner product spaces) applicable to a coordinate model such as
`Work.BW.CoordSpace F N = ℝ^{dN}` of `Work.BW.kcb_defs`, where the covolume of a lattice spanned by
`v` is the explicit Gram determinant `Work.BW.covolumeOf v = √|gramDet v|`.  Concretely: a proof of
the Bombieri–Vaaler kernel-lattice covolume bound carried out with `covolumeOf`/`gramDet` can be
transported into the abstract inner product setting with this result and then closed with the
duality identity.  Proof: compute `covol` as the measure of a fundamental domain (Mathlib
`ZLattice.covolume_eq_measure_fundamentalDomain`, `ZSpan.volume_fundamentalDomain`) and identify
the determinant of the change-of-basis matrix against an orthonormal basis with `√det Gram`.
Note `Work.BW.covolume_isometry_map_volume` (in the tree) shows `map e volume = volume` for an
isometry between finite-dimensional real inner product spaces, and the prover must supply the
`DiscreteTopology`/`IsZLattice ℝ` instances that `hv`/`hspan` give. -/
theorem covolume_span_eq_sqrt_gram_det {n k : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (v : Fin k → ↥V) (hv : LinearIndependent ℝ v) (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (e : EuclideanSpace ℝ (Fin k) ≃ᵢ ↥V) :
    ZLattice.covolume (Submodule.span ℤ (Set.range v))
        (MeasureTheory.Measure.map e MeasureTheory.volume)
      = Real.sqrt |(Matrix.of (fun i j => inner ℝ (v i) (v j))).det| := by
  -- the given `ℤ`-lattice is the `ℤ`-span of an actual `ℝ`-basis of `↥V`
  have hcoe : ⇑(Basis.mk hv (top_le_iff.mpr hspan)) = v := Basis.coe_mk hv _
  rw [← hcoe, covolume_isometry_map_volume e]
  exact covolume_span_basis_eq_sqrt_gram_det (Basis.mk hv (top_le_iff.mpr hspan))

end Work.BW

end

/- SOURCE: Submission.Work.BW.covolume_sqrt_gram_det_arb -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Module MeasureTheory

/-- **Covolume of the ℤ-span of a real basis = `√|det Gram|`**, for a basis indexed by an
arbitrary finite type `ι` (the `Fin k` case is `Work.BW.covolume_span_basis_eq_sqrt_gram_det`). -/
theorem covolume_sqrt_gram_det_arb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range ⇑b)) (MeasureTheory.volume) =
      Real.sqrt |(Matrix.gram ℝ ⇑b).det| := by
  classical
  -- an orthonormal basis indexed by the same type `ι`
  let e : Fin (Module.finrank ℝ E) ≃ ι :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b])
  let c : OrthonormalBasis ι ℝ E := (stdOrthonormalBasis ℝ E).reindex e
  have hdisc : DiscreteTopology ↥(Submodule.span ℤ (Set.range (⇑b : ι → E))) := inferInstance
  have hzlat : IsZLattice ℝ (Submodule.span ℤ (Set.range (⇑b : ι → E))) := inferInstance
  -- covolume = volume of the fundamental domain of `b`
  have h1 : ZLattice.covolume (Submodule.span ℤ (Set.range ⇑b)) (MeasureTheory.volume : Measure E)
      = (MeasureTheory.volume : Measure E).real (ZSpan.fundamentalDomain b) :=
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain b _)
  -- change of basis to the orthonormal basis `c`
  have h2 : (MeasureTheory.volume : Measure E).real (ZSpan.fundamentalDomain b)
      = |c.toBasis.det ⇑b| *
        (MeasureTheory.volume : Measure E).real (ZSpan.fundamentalDomain c.toBasis) :=
    ZSpan.measureReal_fundamentalDomain b _ c.toBasis
  -- the fundamental domain of an orthonormal basis has measure one
  have h3 : (MeasureTheory.volume : Measure E).real (ZSpan.fundamentalDomain c.toBasis) = 1 :=
    volume_real_fundamentalDomain_orthonormalBasis c
  -- the change-of-basis determinant is the square root of the Gram determinant
  have h4 : |c.toBasis.det ⇑b| = Real.sqrt |(Matrix.gram ℝ ⇑b).det| := by
    have hm : (Matrix.of fun i j => (c.repr (⇑b j)).ofLp i) = c.toBasis.toMatrix ⇑b := by
      ext i j
      simp [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rw [Module.Basis.det_apply, Matrix.gram_eq_conjTranspose_mul c ⇑b, hm,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_mul, Matrix.det_transpose,
      abs_mul, ← sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (abs_nonneg _)]
  rw [h1, h2, h3, mul_one, h4]

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_gram_det_intLatEBasis -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The determinant of the Gram matrix of `intLatEBasis`

`Submission.Work.BW.sieg2_intLatE_basis` provides, for every number field `F` and every `N`,
an `ℝ`-basis `intLatEBasis F N` of `EuclideanSpace ℝ (Fin N × index F)` whose `ℤ`-span is
the lattice `intLatE F N`.  It is the `N`-fold product of the one-factor basis `intLatBasis F`
of `EuclideanSpace ℝ (index F)`, mapped through the currying identification.

Here we compute the determinant of the corresponding Gram matrix:

  `det (gram (intLatEBasis F N)) = (det (gram (intLatBasis F))) ^ N`.

The point is that in the product basis the Gram matrix is *block diagonal* with `N` identical
blocks `gram (intLatBasis F)`: two product basis vectors whose `Fin N`-coordinates differ are
orthogonal, and when those coordinates agree they contribute the corresponding entry of
`gram (intLatBasis F)`.  We prove this entrywise and then invoke the block-diagonal determinant
formula.
-/

open NumberField
open scoped Classical

namespace Work.BW

noncomputable section

/-- The mixed coordinates of the image of the `i`-th element of the integral basis of `F`. -/
def sieg2IntLatCoord (F : Type*) [Field F] [NumberField F]
    (i : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) :
    NumberField.mixedEmbedding.index F → ℝ :=
  fun p => (NumberField.mixedEmbedding.stdBasis F).repr
    (NumberField.mixedEmbedding F (NumberField.integralBasis F i)) p

/-- The inner product of two vectors of `EuclideanSpace ℝ ι` given by coordinate functions. -/
theorem sieg2_inner_toLp {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]

/-- The combinatorial core: a sum, over the product `Fin N × J`, of the pointwise product of two
"coordinate slices".  Only the terms whose `Fin N`-coordinate agrees survive. -/
theorem sieg2_sum_prod_ite_mul {ι J : Type*} [Fintype ι] [Fintype J] (N : ℕ) (c : ι → J → ℝ)
    (q q' : Fin N × ι) :
    (∑ p : Fin N × J,
        (if p.1 = q.1 then c q.2 p.2 else 0) * (if p.1 = q'.1 then c q'.2 p.2 else 0))
      = if q.1 = q'.1 then ∑ j, c q.2 j * c q'.2 j else 0 := by
  rw [Fintype.sum_prod_type]
  dsimp only
  by_cases h : q.1 = q'.1
  · rw [if_pos h, Finset.sum_eq_single q.1]
    · simp [h]
    · intro n _ hn
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg hn, zero_mul]
    · intro hn; simp at hn
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun n _ => ?_)
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hn : n = q.1
    · rw [if_pos hn, if_neg (by intro hc; exact h (hn.symm.trans hc))]
      simp
    · rw [if_neg hn, zero_mul]

/-- Block-diagonal determinant: the matrix whose `Fin N`-blocks on the diagonal are `G` and whose
off-diagonal blocks vanish has determinant `G.det ^ N`. -/
theorem sieg2_det_of_ite_mul_block {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (N : ℕ) (G : Matrix ι ι R) :
    (Matrix.of (fun (q q' : Fin N × ι) => if q.1 = q'.1 then G q.2 q'.2 else 0)).det
      = G.det ^ N := by
  have key : (Matrix.of (fun (q q' : Fin N × ι) => if q.1 = q'.1 then G q.2 q'.2 else 0))
      = (Matrix.blockDiagonal (fun _ : Fin N => G)).submatrix
          (Equiv.prodComm (Fin N) ι) (Equiv.prodComm (Fin N) ι) := by
    ext q q'
    simp [Matrix.blockDiagonal, Equiv.prodComm, Matrix.submatrix_apply]
  rw [key, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  simp [Fintype.card_fin]

/-- The inner product of two vectors of the one-factor basis `intLatBasis F`, in coordinates. -/
theorem sieg2_gram_intLatBasis_inner {F : Type*} [Field F] [NumberField F]
    (i i' : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) :
    inner ℝ (intLatBasis F i) (intLatBasis F i')
      = ∑ j, sieg2IntLatCoord F i j * sieg2IntLatCoord F i' j := by
  rw [intLatBasis_apply, intLatBasis_apply, PiLp.inner_apply]
  simp only [Real.inner_apply]
  rfl

theorem sieg2_gram_det_intLatEBasis {F : Type*} [Field F] [NumberField F] (N : ℕ) :
    (Matrix.gram ℝ (⇑(Work.BW.intLatEBasis F N))).det
      = (Matrix.gram ℝ (⇑(Work.BW.intLatBasis F))).det ^ N := by
  have hM : Matrix.gram ℝ (⇑(intLatEBasis F N))
      = Matrix.of (fun q q' : Fin N ×
            Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F) =>
          if q.1 = q'.1 then (Matrix.gram ℝ (⇑(intLatBasis F))) q.2 q'.2 else 0) := by
    ext q q'
    rw [Matrix.gram_apply, Matrix.of_apply, Matrix.gram_apply]
    rw [sieg2_gram_intLatBasis_inner]
    simp only [intLatEBasis_apply]
    rw [sieg2_inner_toLp]
    exact sieg2_sum_prod_ite_mul N (fun i j =>
      (NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F (NumberField.integralBasis F i)) j) q q'
  rw [hM, sieg2_det_of_ite_mul_block]

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_covolume_intLatE -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Covolume of the integral lattice `(𝓞 F)^N` in the Euclidean coordinate model

`Work.BW.intLatE F N` is the lattice `(𝓞 F)^N` inside the Euclidean coordinate model
`EuclideanSpace ℝ (Fin N × index F)` of `(KE F)^N` (see `Submission.Work.BW.sieg2KernelDefs`).
The main result of this file,

`Work.BW.sieg2_covolume_intLatE`,

computes its covolume:

  `covolume (intLatE F N) = ((1/2)^{r₂} · √|disc F|)^N`,

where `r₂` is the number of complex places of `F`.  Equivalently, the covolume of `(𝓞 F)^N` is
the `N`-th power of the covolume `(1/2)^{r₂} √|disc F|` of the lattice `𝓞 F` itself, computed by
Minkowski's theorem.

The proof goes through Gram determinants, so that the product structure of the lattice is visible
as the *block-diagonal* structure of the Gram matrix:

* `intLatE F N` is the `ℤ`-span of the `ℝ`-basis `intLatEBasis F N` (proved in
  `Submission.Work.BW.sieg2_intLatE_basis`), so its covolume is `√|det (gram (intLatEBasis F N))|`
  — this is `Work.BW.covolume_sqrt_gram_det_arb`.
* `det (gram (intLatEBasis F N)) = (det (gram (intLatBasis F))) ^ N`: the Gram matrix of the
  product basis is block diagonal with `N` identical blocks, the Gram matrix of the one-factor
  basis — `Work.BW.sieg2_gram_det_intLatEBasis`.
* `√|det (gram (intLatBasis F))|` is the covolume of the Euclidean integer lattice of `F`: the
  vectors of `intLatBasis F` are the orthonormal coordinates of the images of the integral basis
  (`Work.BW.sieg2_repr_meK_intLatBasis`), so their `ℤ`-span is the image of the Euclidean integer
  lattice under an isometry, and covolumes are preserved by isometries
  (`Work.BW.comap_coordEquiv_integerLattice`).  Mathlib's `covolume_integerLattice` then gives
  the value `(1/2)^{r₂} √|disc F|`.
* Finally `√|det (gram (intLatEBasis F N))| = (√|det (gram (intLatBasis F))|)^N`
  (`Work.BW.sqrt_abs_pow`), which raises the answer to the `N`-th power.
-/

open NumberField MeasureTheory
open scoped Classical

namespace Work.BW

/-- The orthonormal coordinates of `meK` of the integral basis are the vectors `intLatBasis`. -/
theorem sieg2_repr_meK_intLatBasis {F : Type*} [Field F] [NumberField F]
    (i : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) :
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr
        (meK ((NumberField.integralBasis F) i)) = intLatBasis F i := by
  rw [intLatBasis_apply, WithLp.ext_iff]
  funext p
  rw [← OrthonormalBasis.coe_toBasis_repr_apply,
    ← NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis_map_eq F]
  simp [meK, Module.Basis.map]

/-- The orthonormal-coordinate model of the Euclidean mixed space. -/
noncomputable def coordEquiv (F : Type*) [Field F] [NumberField F] :
    EuclideanSpace ℝ (NumberField.mixedEmbedding.index F) ≃L[ℝ]
      NumberField.mixedEmbedding.euclidean.mixedSpace F :=
  ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr.symm).toContinuousLinearEquiv

/-- The Euclidean integer lattice is the image of the lattice generated by `mixedEmbedding` of the
integral basis under the wrapping map `toMixed.symm`. -/
theorem euclidean_integerLattice_eq_map (F : Type*) [Field F] [NumberField F] :
    NumberField.mixedEmbedding.euclidean.integerLattice F
      = Submodule.map
          (((NumberField.mixedEmbedding.euclidean.toMixed F).symm.toLinearMap).restrictScalars ℤ)
          (Submodule.span ℤ (Set.range (⇑(NumberField.mixedEmbedding.latticeBasis F)))) := by
  rw [NumberField.mixedEmbedding.euclidean.integerLattice]
  change (NumberField.mixedEmbedding.integerLattice F).comap
      (((NumberField.mixedEmbedding.euclidean.toMixed F).toLinearMap).restrictScalars ℤ)
    = Submodule.map
        (((NumberField.mixedEmbedding.euclidean.toMixed F).symm.toLinearMap).restrictScalars ℤ)
        (Submodule.span ℤ (Set.range (⇑(NumberField.mixedEmbedding.latticeBasis F))))
  rw [← NumberField.mixedEmbedding.span_latticeBasis]
  ext x
  rw [Submodule.mem_comap, Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨(NumberField.mixedEmbedding.euclidean.toMixed F) x, hx, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    rw [← hyx]
    simpa using hy

/-- The `ℤ`-span of the vectors `intLatBasis` is the image of the Euclidean integer lattice under
the orthonormal-coordinate map. -/
theorem span_intLatBasis_eq_map_coordEquiv_symm (F : Type*) [Field F] [NumberField F] :
    Submodule.map (((coordEquiv F).symm.toLinearMap).restrictScalars ℤ)
        (NumberField.mixedEmbedding.euclidean.integerLattice F)
      = Submodule.span ℤ (Set.range (⇑(intLatBasis F))) := by
  have hleft : Submodule.span ℤ (Set.range (⇑(intLatBasis F)))
      = Submodule.span ℤ (Set.range (fun i : Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
          (coordEquiv F).symm ((NumberField.mixedEmbedding.euclidean.toMixed F).symm
            ((NumberField.mixedEmbedding.latticeBasis F) i)))) := by
    refine congrArg (Submodule.span ℤ) (congrArg Set.range (funext fun i => ?_))
    rw [← sieg2_repr_meK_intLatBasis (F := F) i, meK,
      NumberField.mixedEmbedding.latticeBasis_apply]
    rfl
  have hR : Submodule.map (((coordEquiv F).symm.toLinearMap).restrictScalars ℤ)
        (NumberField.mixedEmbedding.euclidean.integerLattice F)
      = Submodule.span ℤ (Set.range (fun i : Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
          (coordEquiv F).symm ((NumberField.mixedEmbedding.euclidean.toMixed F).symm
            ((NumberField.mixedEmbedding.latticeBasis F) i)))) := by
    rw [euclidean_integerLattice_eq_map, ← Submodule.map_comp, Submodule.map_span,
      ← Set.range_comp]
    rfl
  exact hR.trans hleft.symm

/-- The lattice `intLatBasis`-span pulled back along the coordinate equivalence. -/
theorem comap_coordEquiv_integerLattice (F : Type*) [Field F] [NumberField F] :
    ZLattice.comap ℝ (NumberField.mixedEmbedding.euclidean.integerLattice F)
        (coordEquiv F).toLinearMap
      = Submodule.span ℤ (Set.range (⇑(intLatBasis F))) := by
  rw [← span_intLatBasis_eq_map_coordEquiv_symm F]
  change (NumberField.mixedEmbedding.euclidean.integerLattice F).comap
      (((coordEquiv F).toLinearMap).restrictScalars ℤ)
    = Submodule.map (((coordEquiv F).symm.toLinearMap).restrictScalars ℤ)
        (NumberField.mixedEmbedding.euclidean.integerLattice F)
  ext x
  rw [Submodule.mem_comap, Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨(coordEquiv F) x, hx, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    rw [← hyx]
    simpa using hy

/-- `√|x ^ n| = (√|x|) ^ n`. -/
theorem sqrt_abs_pow (x : ℝ) (n : ℕ) :
    Real.sqrt |x ^ n| = (Real.sqrt |x|) ^ n := by
  have hx : 0 ≤ |x| := abs_nonneg x
  rw [abs_pow]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n) |x|, ih, pow_succ]

/-- **Covolume of the integral lattice `(𝓞 F)^N` in the Euclidean coordinate model.** -/
theorem sieg2_covolume_intLatE {F : Type*} [Field F] [NumberField F] (N : ℕ)
    [DiscreteTopology ↥(intLatE F N)] :
    ZLattice.covolume (intLatE F N) (MeasureTheory.volume) =
      ((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
        Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ N := by
  classical
  -- `intLatE F N` is the `ℤ`-span of the basis `intLatEBasis F N`
  have hspanE : Submodule.span ℤ (Set.range (⇑(intLatEBasis F N))) = intLatE F N := by
    have hb : ⇑(intLatEBasis F N) = (fun q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F) =>
        WithLp.toLp 2 (fun p : Fin N × NumberField.mixedEmbedding.index F =>
          if p.1 = q.1 then ((NumberField.mixedEmbedding.stdBasis F).repr
            (NumberField.mixedEmbedding F ((NumberField.integralBasis F) q.2))) p.2 else 0)) :=
      funext (intLatEBasis_apply F N)
    rw [hb]
    rfl
  -- covolume = `√|det Gram|`
  have h1 : ZLattice.covolume (intLatE F N) MeasureTheory.volume
      = Real.sqrt |(Matrix.gram ℝ (⇑(intLatEBasis F N))).det| := by
    rw [← hspanE]
    exact covolume_sqrt_gram_det_arb (intLatEBasis F N)
  -- the Gram matrix is block diagonal, with `N` blocks `gram (intLatBasis F)`
  have h2 : Real.sqrt |(Matrix.gram ℝ (⇑(intLatEBasis F N))).det|
      = (Real.sqrt |(Matrix.gram ℝ (⇑(intLatBasis F))).det|) ^ N := by
    rw [sieg2_gram_det_intLatEBasis, sqrt_abs_pow]
  -- the one-factor Gram determinant is the covolume of `𝓞 F`
  have h3 : Real.sqrt |(Matrix.gram ℝ (⇑(intLatBasis F))).det|
      = ZLattice.covolume (NumberField.mixedEmbedding.euclidean.integerLattice F)
          MeasureTheory.volume := by
    rw [← covolume_sqrt_gram_det_arb (intLatBasis F)]
    rw [← comap_coordEquiv_integerLattice F]
    exact ZLattice.covolume_comap
      (L := NumberField.mixedEmbedding.euclidean.integerLattice F)
      (μ := MeasureTheory.volume) (ν := MeasureTheory.volume) (e := coordEquiv F)
      (OrthonormalBasis.measurePreserving_repr_symm _)
  rw [h1, h2, h3, covolume_integerLattice]

end Work.BW

end

/- SOURCE: Submission.Work.BW.psiAssemble_mulVec -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Classical

namespace Work.BW

noncomputable section

/-- `PhiMat a` is the matrix of the mixed-space linear map `Phi a` in the orthonormal basis
`mixedEmbedding.euclidean.stdOrthonormalBasis F`: conjugating `Phi a` by the coordinate
isomorphisms `psiAssemble` gives `Matrix.mulVec` by `PhiMat a`.

This is the coordinate form of the definition `PhiMat a (i,c) (j,c') =
⟪e_c, mulK (a i j) e_{c'}⟫`. -/
theorem psiAssembleInv_Phi_eq_mulVec {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) :
    (psiAssembleInv (F := F) M).comp ((Phi a).comp (psiAssemble (F := F) N))
      = (PhiMat a).toLin' := by
  classical
  refine (Pi.basisFun ℝ (Fin N × NumberField.mixedEmbedding.index F)).ext ?_
  intro q
  obtain ⟨j, c'⟩ := q
  simp only [LinearMap.comp_apply, Pi.basisFun_apply]
  rw [psiAssemble_single]
  have h1 : (Phi a) (Pi.single j
        ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F) c'))
      = fun i : Fin M =>
          mulK (a i j) ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F) c') := by
    funext i
    exact Phi_single a j _ i
  rw [h1, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  funext p
  obtain ⟨i, c⟩ := p
  rw [Matrix.col_apply, psiAssembleInv_apply, OrthonormalBasis.repr_apply_apply,
    PhiMat_apply_coe]

theorem psiAssemble_mulVec {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) (x : Fin N × NumberField.mixedEmbedding.index F → ℝ) :
    psiAssemble (F := F) M ((PhiMat a).mulVec x) = Phi a (psiAssemble (F := F) N x) := by
  have h := LinearMap.congr_fun (psiAssembleInv_Phi_eq_mulVec (F := F) a) x
  rw [Matrix.toLin'_apply] at h
  rw [← h]
  exact psiAssemble_psiAssembleInv M (Phi a (psiAssemble (F := F) N x))

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.Phi_surjective -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped Classical

/--
**Surjectivity of `Phi`.**  Let `a : Fin M → Fin N → F` be a family of rows that is
`F`-linearly independent.  Then the `ℝ`-linear map
`Phi a : (Fin N → KE F) →ₗ[ℝ] (Fin M → KE F)`, `y ↦ (∑_j mulK (a i j) (y j))_i`,
sending a tuple of vectors of the Euclidean mixed space through the matrix `a`, is
surjective.

This is the `ℝ`-linear "scalar extension" of the `F`-linear map `F^N → F^M` given by the
matrix `a`: the rows of `a` being linearly independent, that map is surjective, and
surjectivity is preserved by extending scalars.  Concretely, for every `i` we pick a
preimage `y i ∈ F^N` of the standard basis vector `Pi.single i 1`; then
`j ↦ ∑_i mulK (y i j) (z i)` is a preimage of `z`.
-/
theorem Phi_surjective {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) (hli : LinearIndependent F a) :
    Function.Surjective (Phi a) := by
  -- The matrix of scalars `a` defines a surjective `F`-linear map `F^N → F^M`, because its
  -- rows are linearly independent (so the row rank is `M`, hence so is the column rank).
  have hsurj : Function.Surjective (Matrix.mulVecLin (Matrix.of a)) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols]
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    have hcol : (Matrix.of a).transpose.col = a := rfl
    rw [hcol, finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin]
  intro z
  choose y hy using fun i : Fin M => hsurj ((Pi.single i (1 : F)) : Fin M → F)
  refine ⟨fun j => ∑ i, mulK (y i j) (z i), ?_⟩
  ext i'
  rw [Phi_apply]
  -- `mulK` is multiplicative, so multiplication by the `i'`-th row commutes with the inner sum.
  have h1 : ∀ j, mulK (a i' j) (∑ i, mulK (y i j) (z i))
      = ∑ i, mulK (a i' j * y i j) (z i) := by
    intro j
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mulK_mul]
    rfl
  simp only [h1]
  rw [Finset.sum_comm]
  -- The `i`-th block reproduces the `i`-th coordinate `z i`, since `y i` solves `a *ᵥ y i = e_i`.
  have h2 : ∀ i, (∑ j, mulK (a i' j * y i j) (z i))
      = mulK ((Pi.single i (1 : F) : Fin M → F) i') (z i) := by
    intro i
    rw [← mulK_sum]
    have hh := congrFun (hy i) i'
    have hsum : ∑ j, a i' j * y i j = (Pi.single i (1 : F) : Fin M → F) i' := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.of_apply] using hh
    rw [hsum]
  simp only [h2]
  rw [Finset.sum_eq_single i']
  · rw [Pi.single_eq_same, mulK_one]
    rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne (Ne.symm hb), mulK_zero]
    simp
  · intro h
    exact absurd (Finset.mem_univ i') h

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_PhiE_surjective -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Surjectivity of `PhiE`

`PhiE a` is the matrix/coordinate model of the mixed-space map `Phi a`,
`y ↦ (∑_j mulK (a i j) (y j))_i`, in the orthonormal basis `stdOrthonormalBasis F` of the
Euclidean mixed space.  If the rows of `a` are `F`-linearly independent then `a` defines a
surjective `F`-linear map `F^N → F^M`; base-changing along `ℚ → ℝ` (equivalently, applying the
same matrix with `mulK`-entries) keeps it surjective, so `PhiE a` is surjective.
-/

open scoped Classical
open NumberField

namespace Work.BW

theorem sieg2_PhiE_surjective {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) (hli : LinearIndependent F a) :
    Function.Surjective (PhiE a) := by
  have hPhi : Function.Surjective (Phi a) := Phi_surjective a hli
  intro x
  obtain ⟨v, hv⟩ := hPhi (psiAssemble (F := F) M x.ofLp)
  refine ⟨WithLp.toLp 2 (psiAssembleInv (F := F) N v), ?_⟩
  -- The coordinate model of `Phi a` is `(PhiMat a).mulVec`.
  have h1 : (PhiE a (WithLp.toLp 2 (psiAssembleInv (F := F) N v))).ofLp
      = (PhiMat a).mulVec (psiAssembleInv (F := F) N v) := by
    rw [PhiE_ofLp_mulVec, WithLp.ofLp_toLp]
  -- `psiAssemble` conjugates `(PhiMat a).mulVec` to `Phi a`.
  have h2 : psiAssemble (F := F) M ((PhiMat a).mulVec (psiAssembleInv (F := F) N v))
      = psiAssemble (F := F) M x.ofLp := by
    rw [psiAssemble_mulVec, psiAssemble_psiAssembleInv]
    exact hv
  have h3 : (PhiMat a).mulVec (psiAssembleInv (F := F) N v) = x.ofLp :=
    psiAssemble_injective M h2
  exact (WithLp.equiv 2 (Fin M × NumberField.mixedEmbedding.index F → ℝ)).injective
    (h1.trans h3)

end Work.BW

end

/- SOURCE: Submission.Work.BW.TV.covolume_intLatE -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The covolume of `(𝓞 F)^N` in the Euclidean coordinate model

`Work.BW.intLatE F N` is the integral lattice `(𝓞 F)^N` inside the Euclidean coordinate model
`EuclideanSpace ℝ (Fin N × index F)` of `(KE F)^N`, defined in
`Submission.Work.BW.sieg2KernelDefs` as the `ℤ`-span of the vectors obtained by placing the mixed
coordinates of an integral basis in the `N` slots.

Here we compute its covolume:

  `covolume (intLatE F N) = ((1/2)^{r₂} · √|disc F|)^N`,  `r₂ = nrComplexPlaces F`.

Equivalently, the covolume of `(𝓞 F)^N` is the `N`-th power of the covolume of `𝓞 F` itself, whose
value `(1/2)^{r₂} √|disc F|` is Minkowski's theorem (as formalized in Mathlib as
`NumberField.mixedEmbedding.covolume_integerLattice`, restated for the Euclidean model of the
mixed space by `Work.BW.covolume_integerLattice`).  This is the reason the answer is a pure
`N`-th power: the covolume of a product of `N` copies of a lattice is the `N`-th power of its
covolume.

The argument has three structural inputs, and one genuine computation (the one-factor value),
which is carried out here.

* `Work.BW.covolume_sqrt_gram_det_arb`: the covolume of the `ℤ`-span of an `ℝ`-basis indexed by an
  arbitrary finite type is `√|det Gram|`.
* `Work.BW.sieg2_gram_det_intLatEBasis`: in the product basis `intLatEBasis F N` the Gram matrix
  is block diagonal with `N` identical blocks `gram (intLatBasis F)`, hence
  `det Gram (intLatEBasis F N) = (det Gram (intLatBasis F))^N`; taking square roots turns the
  `N` blocks into an `N`-th power.
* The one-factor value `√|det Gram (intLatBasis F)| = (1/2)^{r₂} √|disc F|`: the vectors of
  `intLatBasis F` are the orthonormal coordinates of the images `meK (integralBasis F i)` of the
  integral basis (`repr_meK_integralBasis`), so their `ℤ`-span is the image of the Euclidean
  integer lattice of `F` under the orthonormal-coordinate isomorphism (`coordEquiv`); covolumes
  are preserved by that isomorphism (`ZLattice.covolume_comap`), and the covolume of the Euclidean
  integer lattice of `F` is Minkowski's value (`Work.BW.covolume_integerLattice`).

Finally `intLatE F N` is the `ℤ`-span of the `ℝ`-basis `intLatEBasis F N`, so it is a discrete
`ℤ`-lattice and the covolume formula applies (this is not needed for the statement, in which the
covolume is the measure-theoretic one, but it identifies the two).
-/

open NumberField MeasureTheory
open scoped Classical

namespace Work.BW.TV

noncomputable section

/-- `intLatE F N` is the `ℤ`-span of the `ℝ`-basis `intLatEBasis F N`. -/
theorem intLatE_eq_span_intLatEBasis {F : Type*} [Field F] [NumberField F] (N : ℕ) :
    Submodule.span ℤ (Set.range ⇑(Work.BW.intLatEBasis F N)) = Work.BW.intLatE F N := by
  have hb : ⇑(Work.BW.intLatEBasis F N) = (fun q : Fin N ×
      Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F) =>
      WithLp.toLp 2 (fun p : Fin N × NumberField.mixedEmbedding.index F =>
        if p.1 = q.1 then ((NumberField.mixedEmbedding.stdBasis F).repr
          (NumberField.mixedEmbedding F ((NumberField.integralBasis F) q.2))) p.2 else 0)) :=
    funext (Work.BW.intLatEBasis_apply F N)
  rw [hb]
  rfl

/-- `intLatE F N` is discrete: it is the `ℤ`-span of an `ℝ`-basis. -/
theorem discreteTopology_intLatE {F : Type*} [Field F] [NumberField F] (N : ℕ) :
    DiscreteTopology ↥(Work.BW.intLatE F N) := by
  rw [← intLatE_eq_span_intLatEBasis (F := F) N]
  infer_instance

/-- The orthonormal coordinates of `meK` of the integral basis are the vectors `intLatBasis F`. -/
theorem repr_meK_integralBasis {F : Type*} [Field F] [NumberField F]
    (i : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) :
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr
        (Work.BW.meK ((NumberField.integralBasis F) i)) = Work.BW.intLatBasis F i := by
  rw [Work.BW.intLatBasis_apply, WithLp.ext_iff]
  funext p
  rw [← OrthonormalBasis.coe_toBasis_repr_apply,
    ← NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis_map_eq F]
  simp [Work.BW.meK, Module.Basis.map]

/-- `√|x ^ n| = (√|x|) ^ n`. -/
theorem sqrt_abs_pow (x : ℝ) (n : ℕ) :
    Real.sqrt |x ^ n| = (Real.sqrt |x|) ^ n := by
  have hx : 0 ≤ |x| := abs_nonneg x
  rw [abs_pow]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n) |x|, ih, pow_succ]

/-- The orthonormal-coordinate model of the Euclidean mixed space of `F`. -/
noncomputable def coordEquiv (F : Type*) [Field F] [NumberField F] :
    EuclideanSpace ℝ (NumberField.mixedEmbedding.index F) ≃L[ℝ]
      NumberField.mixedEmbedding.euclidean.mixedSpace F :=
  ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr.symm).toContinuousLinearEquiv

/-- The Euclidean integer lattice of `F` is the image, under `toMixed.symm`, of the `ℤ`-span of
the mixed images of the integral basis. -/
theorem euclidean_integerLattice_eq_map (F : Type*) [Field F] [NumberField F] :
    NumberField.mixedEmbedding.euclidean.integerLattice F
      = Submodule.map
          (((NumberField.mixedEmbedding.euclidean.toMixed F).symm.toLinearMap).restrictScalars ℤ)
          (Submodule.span ℤ (Set.range ⇑(NumberField.mixedEmbedding.latticeBasis F))) := by
  rw [NumberField.mixedEmbedding.euclidean.integerLattice,
    ← NumberField.mixedEmbedding.span_latticeBasis]
  change Submodule.comap
      (((NumberField.mixedEmbedding.euclidean.toMixed F).toLinearMap).restrictScalars ℤ)
      (Submodule.span ℤ (Set.range ⇑(NumberField.mixedEmbedding.latticeBasis F)))
    = Submodule.map
      (((NumberField.mixedEmbedding.euclidean.toMixed F).symm.toLinearMap).restrictScalars ℤ)
      (Submodule.span ℤ (Set.range ⇑(NumberField.mixedEmbedding.latticeBasis F)))
  ext x
  rw [Submodule.mem_comap, Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨(NumberField.mixedEmbedding.euclidean.toMixed F) x, hx, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    rw [← hyx]
    simpa using hy

/-- The `ℤ`-span of the vectors `intLatBasis F` is the image of the Euclidean integer lattice of
`F` under the inverse of the orthonormal-coordinate isomorphism `coordEquiv`. -/
theorem span_intLatBasis_eq_map_coordEquiv_symm (F : Type*) [Field F] [NumberField F] :
    Submodule.map (((coordEquiv F).symm.toLinearMap).restrictScalars ℤ)
        (NumberField.mixedEmbedding.euclidean.integerLattice F)
      = Submodule.span ℤ (Set.range ⇑(Work.BW.intLatBasis F)) := by
  have hleft : Submodule.span ℤ (Set.range ⇑(Work.BW.intLatBasis F))
      = Submodule.span ℤ (Set.range (fun i : Module.Free.ChooseBasisIndex ℤ
            (NumberField.RingOfIntegers F) =>
          (coordEquiv F).symm ((NumberField.mixedEmbedding.euclidean.toMixed F).symm
            ((NumberField.mixedEmbedding.latticeBasis F) i)))) := by
    refine congrArg (Submodule.span ℤ) (congrArg Set.range (funext fun i => ?_))
    rw [← repr_meK_integralBasis (F := F) i, Work.BW.meK,
      NumberField.mixedEmbedding.latticeBasis_apply]
    rfl
  have hR : Submodule.map (((coordEquiv F).symm.toLinearMap).restrictScalars ℤ)
        (NumberField.mixedEmbedding.euclidean.integerLattice F)
      = Submodule.span ℤ (Set.range (fun i : Module.Free.ChooseBasisIndex ℤ
            (NumberField.RingOfIntegers F) =>
          (coordEquiv F).symm ((NumberField.mixedEmbedding.euclidean.toMixed F).symm
            ((NumberField.mixedEmbedding.latticeBasis F) i)))) := by
    rw [euclidean_integerLattice_eq_map F, ← Submodule.map_comp, Submodule.map_span,
      ← Set.range_comp]
    rfl
  exact hR.trans hleft.symm

/-- The `ℤ`-span of the vectors `intLatBasis F` is the pullback of the Euclidean integer lattice
of `F` along the orthonormal-coordinate isomorphism `coordEquiv`. -/
theorem comap_coordEquiv_integerLattice (F : Type*) [Field F] [NumberField F] :
    ZLattice.comap ℝ (NumberField.mixedEmbedding.euclidean.integerLattice F)
        (coordEquiv F).toLinearMap
      = Submodule.span ℤ (Set.range ⇑(Work.BW.intLatBasis F)) := by
  rw [← span_intLatBasis_eq_map_coordEquiv_symm F]
  change (NumberField.mixedEmbedding.euclidean.integerLattice F).comap
      (((coordEquiv F).toLinearMap).restrictScalars ℤ)
    = Submodule.map (((coordEquiv F).symm.toLinearMap).restrictScalars ℤ)
        (NumberField.mixedEmbedding.euclidean.integerLattice F)
  ext x
  rw [Submodule.mem_comap, Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨(coordEquiv F) x, hx, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    rw [← hyx]
    simpa using hy

/-- **The one-factor value.**  The covolume of the `ℤ`-span of `intLatBasis F` — the lattice
`𝓞 F` in the orthonormal coordinates of the mixed space — is `(1/2)^{r₂} √|disc F|`. -/
theorem sqrt_gram_det_intLatBasis {F : Type*} [Field F] [NumberField F] :
    Real.sqrt |(Matrix.gram ℝ (⇑(Work.BW.intLatBasis F))).det| =
      (1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
        Real.sqrt |((NumberField.discr F : ℤ) : ℝ)| := by
  rw [← Work.BW.covolume_sqrt_gram_det_arb (Work.BW.intLatBasis F)]
  rw [← comap_coordEquiv_integerLattice F]
  rw [ZLattice.covolume_comap
    (L := NumberField.mixedEmbedding.euclidean.integerLattice F)
    (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
    (e := coordEquiv F) (OrthonormalBasis.measurePreserving_repr_symm _)]
  exact Work.BW.covolume_integerLattice

/-- **The covolume of the integral lattice `(𝓞 F)^N` in the Euclidean coordinate model.** -/
theorem covolume_intLatE {F : Type*} [Field F] [NumberField F] (N : ℕ) :
    ZLattice.covolume (Work.BW.intLatE F N) (μ := MeasureTheory.volume) =
      ((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
        Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ N := by
  have h1 : ZLattice.covolume (Work.BW.intLatE F N) MeasureTheory.volume
      = Real.sqrt |(Matrix.gram ℝ (⇑(Work.BW.intLatEBasis F N))).det| := by
    rw [← intLatE_eq_span_intLatEBasis (F := F) N]
    exact Work.BW.covolume_sqrt_gram_det_arb (Work.BW.intLatEBasis F N)
  have h2 : Real.sqrt |(Matrix.gram ℝ (⇑(Work.BW.intLatEBasis F N))).det|
      = (Real.sqrt |(Matrix.gram ℝ (⇑(Work.BW.intLatBasis F))).det|) ^ N := by
    rw [Work.BW.sieg2_gram_det_intLatEBasis (F := F) N, sqrt_abs_pow]
  rw [h1, h2, sqrt_gram_det_intLatBasis (F := F)]

end

end Work.BW.TV

end

/- SOURCE: Submission.Work.BW.TV.kerLatE_coord_aux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Auxiliary coordinate lemmas for `Work.BW.TV.mem_kerLatE_iff`

The matrix `Work.BW.PhiE a` of `Work.BW.sieg2KernelDefs` is the matrix of the `ℝ`-linear map
`Work.BW.Phi a` written in the orthonormal basis `mixedEmbedding.euclidean.stdOrthonormalBasis F`
of the Euclidean mixed space `Work.BW.KE F`, while `Work.BW.phiMap a` of `Work.BW.kcb_defs` is the
same map written in the coordinates of the standard basis `mixedEmbedding.stdBasis F` (the basis
in which `Work.BW.coord` and `Work.BW.coordVec` are defined).

The two bases are matched by the isometry `mixedEmbedding.euclidean.toMixed F`:
`stdOrthonormalBasis_map_eq` says that `toMixed` carries the orthonormal basis onto `stdBasis`.
Consequently the `ofLp` coordinates of a point of `EuclideanSpace ℝ (index F)` are exactly the
`stdBasis`-coordinates of the corresponding `mixedSpace` element (`zz_coord_toMixed` below), and the
matrix `PhiMat a` agrees entrywise with the coordinate matrix of `mulCoord` (`zz_PhiMat_eq`).
-/

namespace Work.BW.TV

open NumberField

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The isometry `toMixed` carries the orthonormal basis of the Euclidean mixed space to the
standard basis of the mixed space. -/
theorem zz_toMixed_stdOrthonormalBasis (c : NumberField.mixedEmbedding.index F) :
    NumberField.mixedEmbedding.euclidean.toMixed F
      (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c) =
      NumberField.mixedEmbedding.stdBasis F c := by
  have h := DFunLike.congr_fun
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis_map_eq F) c
  simpa using h

/-- `toMixed` intertwines `mixLen`, i.e. `mulK`, with the multiplication by the mixed embedding. -/
theorem zz_toMixed_mulK (α : F) (z : Work.BW.KE F) :
    NumberField.mixedEmbedding.euclidean.toMixed F (Work.BW.mulK α z) =
      NumberField.mixedEmbedding F α *
        NumberField.mixedEmbedding.euclidean.toMixed F z := by
  simp [Work.BW.mulK]

/-- The `stdBasis`-coordinates of the `toMixed`-image of a point of the Euclidean mixed space are
its coordinates in the orthonormal basis, i.e. its `ofLp`-coordinates. -/
theorem zz_coord_toMixed (v : Work.BW.KE F) :
    Work.BW.coord (F := F) (NumberField.mixedEmbedding.euclidean.toMixed F v)
      = WithLp.ofLp ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr v) := by
  classical
  set b := NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F with hb
  let f : Work.BW.KE F →ₗ[ℝ] (NumberField.mixedEmbedding.index F → ℝ) :=
    { toFun := fun w => Work.BW.coord (F := F)
        (NumberField.mixedEmbedding.euclidean.toMixed F w)
      map_add' := by intro x y; simp [Work.BW.coord, map_add]
      map_smul' := by intro r x; simp [Work.BW.coord, map_smul] }
  let g : Work.BW.KE F →ₗ[ℝ] (NumberField.mixedEmbedding.index F → ℝ) :=
    { toFun := fun w => WithLp.ofLp (b.repr w)
      map_add' := by intro x y; simp
      map_smul' := by intro r x; simp }
  have hfv : f v = Work.BW.coord (F := F)
      (NumberField.mixedEmbedding.euclidean.toMixed F v) := rfl
  have hgv : g v = WithLp.ofLp (b.repr v) := rfl
  have hfg : f = g := by
    refine Module.Basis.ext b.toBasis (fun c => ?_)
    change Work.BW.coord (F := F)
        (NumberField.mixedEmbedding.euclidean.toMixed F (b.toBasis c))
      = WithLp.ofLp (b.repr (b.toBasis c))
    rw [show b.toBasis c = b c from rfl,
      show b c = NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c from by rw [hb],
      zz_toMixed_stdOrthonormalBasis c]
    rw [show Work.BW.coord (F := F) (NumberField.mixedEmbedding.stdBasis F c)
        = ⇑((NumberField.mixedEmbedding.stdBasis F).repr
            (NumberField.mixedEmbedding.stdBasis F c)) from rfl]
    rw [Module.Basis.repr_self, OrthonormalBasis.repr_self]
    ext k
    rw [Finsupp.single_apply, PiLp.single_apply]
    by_cases h : k = c
    · simp [h]
    · simp [h, Ne.symm h]
  rw [← hfv, ← hgv, hfg]

/-- The `stdBasis`-coordinates of a standard basis vector, as a function. -/
theorem zz_coord_stdBasis (c : NumberField.mixedEmbedding.index F) :
    Work.BW.coord (F := F) (NumberField.mixedEmbedding.stdBasis F c)
      = ⇑(Finsupp.single c (1:ℝ)) := by
  classical
  funext k
  rw [show Work.BW.coord (F := F) (NumberField.mixedEmbedding.stdBasis F c)
      = ⇑((NumberField.mixedEmbedding.stdBasis F).repr
          (NumberField.mixedEmbedding.stdBasis F c)) from rfl, Module.Basis.repr_self]

/-- The entries of the matrix `PhiMat a` are the entries of the coordinate matrix of `mulCoord`: the
matrix of `Phi a` in the orthonormal basis is the matrix of the multiplication-by-`mixedEmbedding`
in the standard basis. -/
theorem zz_PhiMat_eq {M N : ℕ} (a : Fin M → Fin N → F) (i : Fin M)
    (c : NumberField.mixedEmbedding.index F) (j : Fin N)
    (c' : NumberField.mixedEmbedding.index F) :
    Work.BW.PhiMat a (i, c) (j, c') =
      Work.BW.mulCoord (a i j) (⇑(Finsupp.single c' (1:ℝ))) c := by
  classical
  rw [Work.BW.PhiMat_apply_coe]
  rw [← OrthonormalBasis.repr_apply_apply
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F)
    (Work.BW.mulK (a i j)
      (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c')) c]
  rw [← zz_coord_toMixed (Work.BW.mulK (a i j)
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c'))]
  rw [zz_toMixed_mulK, zz_toMixed_stdOrthonormalBasis,
    ← Work.BW.mulCoord_apply_coord (F := F) (a i j)
      (NumberField.mixedEmbedding.stdBasis F c'), zz_coord_stdBasis]

/-- The matrix model `PhiE a`, read in the orthonormal coordinates `ofLp`, is the coordinate model
`phiMap a` of the same map: the two are matched by the identification of the orthonormal
coordinates of `EuclideanSpace ℝ (Fin N × index F)` with the `stdBasis`-coordinates of the mixed
space. -/
theorem zz_PhiE_ofLp_eq_phiMap {M N : ℕ} (a : Fin M → Fin N → F)
    (x : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) :
    (fun (i : Fin M) (c : NumberField.mixedEmbedding.index F) =>
        WithLp.ofLp (Work.BW.PhiE a x) (i, c))
      = Work.BW.phiMap a (fun (j : Fin N) (q : NumberField.mixedEmbedding.index F) =>
          WithLp.ofLp x (j, q)) := by
  classical
  have hmat : WithLp.ofLp (Work.BW.PhiE a x)
      = (Work.BW.PhiMat a).mulVec (WithLp.ofLp x) := rfl
  -- The identity of the two matrix models, as linear maps of the coefficient spaces.
  let P : (Fin N × NumberField.mixedEmbedding.index F → ℝ) →ₗ[ℝ]
      (Fin M → NumberField.mixedEmbedding.index F → ℝ) :=
    { toFun := fun y i c => (Work.BW.PhiMat a).mulVec y (i, c)
      map_add' := by intro y z; funext i c; simp [Matrix.mulVec_add]
      map_smul' := by intro r y; funext i c; simp [Matrix.mulVec_smul] }
  let Q : (Fin N × NumberField.mixedEmbedding.index F → ℝ) →ₗ[ℝ]
      (Fin M → NumberField.mixedEmbedding.index F → ℝ) :=
    { toFun := fun y i c => Work.BW.phiMap a (fun j q => y (j, q)) i c
      map_add' := by
        intro y z
        funext i c
        exact congrFun (congrFun (map_add (Work.BW.phiMap a)
          (fun j q => y (j, q)) (fun j q => z (j, q))) i) c
      map_smul' := by
        intro r y
        funext i c
        exact congrFun (congrFun (map_smul (Work.BW.phiMap a) r
          (fun j q => y (j, q))) i) c }
  have hPQ : P = Q := by
    refine Module.Basis.ext (Pi.basisFun ℝ (Fin N × NumberField.mixedEmbedding.index F))
      (fun q => ?_)
    obtain ⟨j, c'⟩ := q
    ext i c
    rw [Pi.basisFun_apply]
    change (Work.BW.PhiMat a).mulVec
        (Pi.single (j, c') (1:ℝ) : Fin N × NumberField.mixedEmbedding.index F → ℝ) (i, c)
      = Work.BW.phiMap a (fun (j' : Fin N) (q' : NumberField.mixedEmbedding.index F) =>
          (Pi.single (j, c') (1:ℝ) : Fin N × NumberField.mixedEmbedding.index F → ℝ)
            (j', q')) i c
    have hsingle : (fun (j' : Fin N) (q' : NumberField.mixedEmbedding.index F) =>
        (Pi.single (j, c') (1:ℝ) : Fin N × NumberField.mixedEmbedding.index F → ℝ) (j', q'))
        = Pi.single j (Pi.single c' (1:ℝ)) := by
      funext j' q'
      by_cases h : j' = j
      · rw [h]
        by_cases h2 : q' = c'
        · rw [h2]; simp
        · rw [Pi.single_eq_of_ne (show (j, q') ≠ (j, c') from fun hh => h2 (Prod.mk.inj hh).2)]
          rw [Pi.single_eq_same, Pi.single_eq_of_ne (show q' ≠ c' from h2)]
      · rw [Pi.single_eq_of_ne (show (j', q') ≠ (j, c') from fun hh => h (Prod.mk.inj hh).1),
          Pi.single_eq_of_ne (show j' ≠ j from h)]
        simp
    rw [hsingle, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [show Work.BW.phiMap a (Pi.single j (Pi.single c' (1:ℝ))) i c
        = Work.BW.mulCoord (a i j) (Pi.single c' (1:ℝ)) c from ?_,
      ← Finsupp.single_eq_pi_single]
    exact zz_PhiMat_eq a i c j c'
    simp only [Work.BW.phiMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne (show b ≠ j from hb)]
      simp
    · intro h; exact absurd (Finset.mem_univ j) h
  have hx2 : (fun (i : Fin M) (c : NumberField.mixedEmbedding.index F) =>
      (Work.BW.PhiMat a).mulVec (WithLp.ofLp x) (i, c))
      = Work.BW.phiMap a (fun (j : Fin N) (q : NumberField.mixedEmbedding.index F) =>
          WithLp.ofLp x (j, q)) :=
    LinearMap.congr_fun hPQ (WithLp.ofLp x)
  rw [hmat]
  exact hx2

end

end Work.BW.TV

end

/- SOURCE: Submission.Work.BW.coordVec_kerVecs_of_mem_kerLattice -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `coordVec_kerVecs_of_mem_kerLattice`

Every element of the kernel lattice `Work.BW.kerLattice a` -- the `ℤ`-span of the coordinate
vectors `coordVec x` of the integral kernel vectors `x ∈ (𝓞 F)^N` of `a` -- is itself the
coordinate vector of an integral kernel vector.

The point is that `coordVec` is additive and `ℤ`-equivariant while `kerVecs a` is closed under
addition and `ℤ`-scalar multiplication, so `coordVec '' kerVecs a` is already a `ℤ`-submodule of
the coordinate space `CoordSpace F N`.  Consequently it equals its own `ℤ`-span, i.e. it equals
the kernel lattice `kerLattice a`.
-/

namespace Work.BW

open NumberField

theorem coordVec_kerVecs_of_mem_kerLattice {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) {y : Fin N → (NumberField.mixedEmbedding.index F → ℝ)}
    (hy : y ∈ Work.BW.kerLattice (F := F) a) :
    ∃ x : Fin N → NumberField.RingOfIntegers F,
      (∀ i, ∑ j, a i j * ((x j : NumberField.RingOfIntegers F) : F) = 0) ∧
      y = Work.BW.coordVec (F := F) x := by
  -- `coordVec '' kerVecs a` is a `ℤ`-submodule of the coordinate space.
  let S : Submodule ℤ (Fin N → (NumberField.mixedEmbedding.index F → ℝ)) :=
    { carrier := coordVec (F := F) '' kerVecs (F := F) a
      zero_mem' :=
        ⟨0, by intro i; simp, coordVec_zero (F := F)⟩
      add_mem' := by
        intro u v hu hv
        obtain ⟨x, hx, rfl⟩ := hu
        obtain ⟨x', hx', rfl⟩ := hv
        exact ⟨x + x', by
          intro i
          have h : ∀ j, a i j * (((x + x') j : RingOfIntegers F) : F)
              = a i j * ((x j : RingOfIntegers F) : F)
                + a i j * ((x' j : RingOfIntegers F) : F) := by
            intro j
            simp only [Pi.add_apply]
            push_cast
            rw [mul_add]
          rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, hx i, hx' i,
            add_zero],
          coordVec_add (F := F) x x'⟩
      smul_mem' := by
        intro c u hu
        obtain ⟨x, hx, rfl⟩ := hu
        exact ⟨c • x, by
          intro i
          have h : ∀ j, a i j * (((c • x) j : RingOfIntegers F) : F)
              = (c : F) * (a i j * ((x j : RingOfIntegers F) : F)) := by
            intro j
            simp only [Pi.smul_apply]
            push_cast
            ring
          rw [Finset.sum_congr rfl (fun j _ => h j), ← Finset.mul_sum, hx i, mul_zero],
          coordVec_zsmul (F := F) c x⟩ }
  -- Being a submodule, the image equals its own `ℤ`-span, i.e. the kernel lattice.
  have hspan : Submodule.span ℤ (coordVec (F := F) '' kerVecs (F := F) a) = S := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · intro z hz
      exact Submodule.subset_span hz
  rw [kerLattice, hspan] at hy
  have hyimg : y ∈ coordVec (F := F) '' kerVecs (F := F) a := hy
  obtain ⟨x, hx, hxy⟩ := hyimg
  exact ⟨x, hx, hxy.symm⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.coordVecLin_defs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The `ℤ`-linear map `x ↦ coordVec x`, and the pullback of the kernel lattice

`Work.BW.coordVec` sends an integral vector `x ∈ (𝓞 F)^N` to its mixed coordinates in
`CoordSpace F N = ℝ^{[F:ℚ]·N}`.  This file packages it as a `ℤ`-linear map `coordVecLin`, proves
that it is injective, and identifies the pullback `(kerLattice a).comap coordVecLin` with the set
`kerVecs a` of integral kernel vectors of the matrix `a`.

The pullback `kerVecs a` is the "unmixed" model of the kernel lattice: it is a `ℤ`-submodule of
the free `ℤ`-module `(𝓞 F)^N`, and `coordVecLin` restricts to an isomorphism
`(kerLattice a).comap coordVecLin ≃ kerLattice a`.
-/

namespace Work.BW

open Module NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- `x ↦ coordVec x`, as a `ℤ`-linear map from integral vectors to the coordinate space. -/
noncomputable def coordVecLin {N : ℕ} :
    (Fin N → RingOfIntegers F) →ₗ[ℤ] CoordSpace F N where
  toFun := coordVec (F := F)
  map_add' x y := coordVec_add (F := F) x y
  map_smul' n x := coordVec_zsmul (F := F) n x

@[simp] lemma coordVecLin_apply {N : ℕ} (x : Fin N → RingOfIntegers F) :
    coordVecLin (F := F) x = coordVec (F := F) x := rfl

/-- `coordVec` is injective. -/
lemma coordVec_injective {N : ℕ} : Function.Injective (coordVec (F := F) (N := N)) := by
  intro x y h
  funext j
  apply Subtype.ext
  apply NumberField.mixedEmbedding_injective F
  apply coord_injective (F := F)
  exact congrFun h j

lemma coordVecLin_injective {N : ℕ} : Function.Injective (coordVecLin (F := F) (N := N)) :=
  coordVec_injective

lemma coordVecLin_ker {N : ℕ} : LinearMap.ker (coordVecLin (F := F) (N := N)) = ⊥ :=
  LinearMap.ker_eq_bot.mpr coordVecLin_injective

/-- The pullback of the kernel lattice along `coordVecLin` is exactly the set of integral kernel
vectors of the matrix `a`. -/
lemma mem_comap_coordVecLin_iff {M N : ℕ} (a : Fin M → Fin N → F)
    (x : Fin N → RingOfIntegers F) :
    x ∈ (kerLattice (F := F) a).comap (coordVecLin (F := F)) ↔ x ∈ kerVecs (F := F) a := by
  show coordVecLin (F := F) x ∈ kerLattice (F := F) a ↔ x ∈ kerVecs (F := F) a
  constructor
  · intro hx
    have h := (mem_kerLattice_iff (F := F) a (coordVecLin (F := F) x)).mp hx
    intro i
    have hi : (phiMap a (coordVecLin (F := F) x)) i = 0 := by rw [h.2]; rfl
    have hi2 : coord (F := F) (NumberField.mixedEmbedding F
        (∑ j, a i j * ((x j : RingOfIntegers F) : F))) = 0 := by
      rw [coordVecLin_apply, phiMap_coordVec] at hi
      exact hi
    exact coord_mixedEmbedding_eq_zero (F := F) hi2
  · intro hx
    refine (mem_kerLattice_iff (F := F) a (coordVecLin (F := F) x)).mpr ⟨?_, ?_⟩
    · show coordVec (F := F) x ∈ latL F N
      exact Submodule.subset_span (Set.mem_range_self x)
    · rw [coordVecLin_apply, phiMap_coordVec]
      funext i
      rw [hx i, map_zero]
      simp [coord]

/-- `coordVecLin` maps the pullback of the kernel lattice onto the kernel lattice. -/
theorem map_comap_coordVecLin {M N : ℕ} (a : Fin M → Fin N → F) :
    ((kerLattice (F := F) a).comap (coordVecLin (F := F))).map (coordVecLin (F := F))
      = kerLattice (F := F) a := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
  · rintro y hy
    obtain ⟨x, hx, hxy⟩ := coordVec_kerVecs_of_mem_kerLattice (F := F) a hy
    refine ⟨x, ?_, ?_⟩
    · show coordVecLin (F := F) x ∈ kerLattice (F := F) a
      rw [coordVecLin_apply, ← hxy]
      exact hy
    · rw [coordVecLin_apply, hxy]

/-- The elements `(B j : M)` of a basis `B` of a submodule `L` span `L` over `R`. -/
theorem span_range_coe_basis {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {ι : Type*} [Fintype ι] (L : Submodule R M) (B : Basis ι R L) :
    Submodule.span R (Set.range (fun j => (B j : M))) = L := by
  have h : L = Submodule.span R ((Submodule.subtype L) '' Set.range B) := by
    have h1 := Submodule.map_span (Submodule.subtype L) (Set.range B)
    rw [B.span_eq, Submodule.map_top, Submodule.range_subtype] at h1
    exact h1
  have h' : Set.range (fun j => (B j : M)) = (Submodule.subtype L) '' Set.range B :=
    Set.range_comp (Submodule.subtype L) (fun j => (B j : ↥L))
  rw [h']
  exact h.symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.TV.mem_intLatE_iff_latL -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `x ∈ intLatE F N` iff its mixed coordinates lie in `latL F N`

The lattice `Work.BW.intLatE F N` is the `ℤ`-span, inside the Euclidean coordinate space
`EuclideanSpace ℝ (Fin N × index F)`, of the vectors

`q ↦ WithLp.toLp 2 (p ↦ if p.1 = q.1 then coord (meK (integralBasis F q.2)) p.2 else 0)`

(`q : Fin N × 𝓞 F`-coordinates), while `Work.BW.latL F N` is the `ℤ`-span, inside
`CoordSpace F N = (Fin N → index F → ℝ)`, of the mixed coordinate vectors `coordVec x` of the
integral vectors `x ∈ (𝓞 F)^N`.

Both are the coordinate model of the same lattice `(𝓞 F)^N`, so `x ∈ intLatE F N` exactly when
its mixed coordinates lie in `latL F N`.

The proof passes through the `ℤ`-linear uncurrying map `ofLpMap` and shows that it carries
`intLatE F N` *onto* `latL F N` and is injective: `intLatE F N` is the `ℤ`-span of the images
`intLatEGen F N q`, whose `ofLpMap`-images are the `coordVec`-coordinates of the standard integral
basis vectors `ibVec F N q` of `(𝓞 F)^N` (which span everything), while
`latL F N = coordVecLin '' ⊤`.
-/

namespace Work.BW.TV

open NumberField

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The generator family defining `Work.BW.intLatE F N`, given a name. -/
def intLatEGen (F : Type*) [Field F] [NumberField F] (N : ℕ)
    (q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
    EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) :=
  WithLp.toLp 2 (fun p : Fin N × NumberField.mixedEmbedding.index F =>
    if p.1 = q.1 then ((NumberField.mixedEmbedding.stdBasis F).repr
      (NumberField.mixedEmbedding F (NumberField.integralBasis F q.2))) p.2
    else 0)

lemma intLatE_eq_span_intLatEGen (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Work.BW.intLatE F N = Submodule.span ℤ (Set.range (intLatEGen F N)) := rfl

/-- The standard integral basis vector of `(𝓞 F)^N`: the `i`-th element of the integral basis in
the `n`-th coordinate and `0` elsewhere. -/
def ibVec (F : Type*) [Field F] [NumberField F] (N : ℕ)
    (q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) : Fin N → 𝓞 F :=
  Pi.single q.1 (NumberField.RingOfIntegers.basis F q.2)

/-- Uncurrying the coordinates of `EuclideanSpace ℝ (Fin N × index F)`, as a `ℤ`-linear map. -/
def ofLpMap (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℤ] CoordSpace F N where
  toFun x := fun j q => WithLp.ofLp x (j, q)
  map_add' x y := by funext j q; simp
  map_smul' n x := by funext j q; simp

/-- The inverse of `ofLpMap`: assemble coordinates into a point of the Euclidean coordinate
space. -/
def toEMap (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    CoordSpace F N →ₗ[ℤ] EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) where
  toFun y := WithLp.toLp 2 (fun p => y p.1 p.2)
  map_add' y z := by rw [WithLp.ext_iff]; funext p; simp
  map_smul' n y := by rw [WithLp.ext_iff]; funext p; simp

lemma toEMap_ofLpMap (F : Type*) [Field F] [NumberField F] (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) :
    toEMap F N (ofLpMap F N x) = x := by
  rw [WithLp.ext_iff]; funext p; simp [toEMap, ofLpMap]

lemma ofLpMap_toEMap (F : Type*) [Field F] [NumberField F] (N : ℕ) (y : CoordSpace F N) :
    ofLpMap F N (toEMap F N y) = y := by
  funext j q; simp [toEMap, ofLpMap]

lemma ofLpMap_injective (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Function.Injective (ofLpMap F N) := by
  intro x y h
  have h' := congrArg (toEMap F N) h
  rwa [toEMap_ofLpMap, toEMap_ofLpMap] at h'

/-- The `ofLpMap`-image of the generator `intLatEGen F N q` is the coordinate vector of the
corresponding standard integral basis vector. -/
lemma ofLpMap_intLatEGen (F : Type*) [Field F] [NumberField F] (N : ℕ)
    (q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ofLpMap F N (intLatEGen F N q) = Work.BW.coordVec (ibVec F N q) := by
  funext j c
  simp only [ofLpMap, intLatEGen, ibVec, Work.BW.coordVec, Work.BW.coord, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.single_apply]
  by_cases h : j = q.1
  · simp [h, NumberField.integralBasis_apply]
  · simp [h]

/-- The standard integral basis vectors of `(𝓞 F)^N` span everything over `ℤ`. -/
lemma span_ibVec (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Submodule.span ℤ (Set.range (ibVec F N)) = ⊤ := by
  let B : Module.Basis (Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ
      (Fin N → 𝓞 F) := (Pi.basis (fun _ : Fin N => NumberField.RingOfIntegers.basis F)).reindex
        (Equiv.sigmaEquivProd (Fin N) (Module.Free.ChooseBasisIndex ℤ (𝓞 F)))
  have hB : ∀ q, B q = Pi.single q.1 (NumberField.RingOfIntegers.basis F q.2) := by
    intro q
    rw [show B q = (Pi.basis (fun _ : Fin N => NumberField.RingOfIntegers.basis F))
          ((Equiv.sigmaEquivProd (Fin N) (Module.Free.ChooseBasisIndex ℤ (𝓞 F))).symm q) from
        Module.Basis.reindex_apply _ _ _]
    rw [Equiv.sigmaEquivProd_symm_apply]
    exact Pi.basis_apply _ _
  have hcoe : ⇑B = ibVec F N := funext (fun q => by rw [hB q]; rfl)
  rw [← hcoe]
  exact B.span_eq

/-- The coordinate map carries all of `(𝓞 F)^N` onto `latL F N`. -/
lemma map_coordVecLin_top (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Submodule.map (Work.BW.coordVecLin (F := F) (N := N)) ⊤ = Work.BW.latL F N := by
  apply SetLike.ext'
  rw [Submodule.map_top, LinearMap.coe_range]
  exact (show (Work.BW.latL F N : Set (CoordSpace F N)) =
    Set.range (Work.BW.coordVec (F := F) (N := N)) from Work.BW.latL_eq_range).symm

/-- The uncurrying map carries `intLatE F N` onto `latL F N`. -/
lemma map_ofLpMap_intLatE (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Submodule.map (ofLpMap F N) (Work.BW.intLatE F N) = Work.BW.latL F N := by
  rw [intLatE_eq_span_intLatEGen, Submodule.map_span]
  have h1 : ⇑(ofLpMap F N) '' Set.range (intLatEGen F N)
      = Set.range (Work.BW.coordVecLin (F := F) (N := N) ∘ ibVec F N) := by
    rw [← Set.range_comp]
    apply congrArg Set.range
    funext q
    exact ofLpMap_intLatEGen F N q
  rw [h1, Set.range_comp]
  rw [← Submodule.map_span (Work.BW.coordVecLin (F := F) (N := N)) (Set.range (ibVec F N))]
  rw [span_ibVec F N]
  exact map_coordVecLin_top F N

theorem mem_intLatE_iff_latL {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) :
    x ∈ Work.BW.intLatE F N ↔
      (fun (j : Fin N) (q : NumberField.mixedEmbedding.index F) => WithLp.ofLp x (j, q))
        ∈ Work.BW.latL F N := by
  show x ∈ Work.BW.intLatE F N ↔ ofLpMap F N x ∈ Work.BW.latL F N
  rw [← map_ofLpMap_intLatE F N]
  constructor
  · exact fun hx => Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rw [← ofLpMap_injective F N hyx]
    exact hy

end

end Work.BW.TV

end

/- SOURCE: Submission.Work.BW.TV.mem_kerLatE_iff -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `Work.BW.TV.mem_kerLatE_iff`

The kernel lattice `Work.BW.kerLatE a` of `Work.BW.sieg2KernelDefs` is the intersection of the
integral lattice `Work.BW.intLatE F N` with the kernel of the matrix model `Work.BW.PhiE a` of the
rows `a`, inside the Euclidean coordinate space `EuclideanSpace ℝ (Fin N × index F)`.  The kernel
lattice `Work.BW.kerLattice a` of `Work.BW.siegel_defs` is the `ℤ`-span of the mixed coordinate
vectors of the integral kernel vectors of `a`.

The two are the same lattice under the identification of `EuclideanSpace ℝ (Fin N × index F)` with
`Work.BW.CoordSpace F N` given by `WithLp.ofLp`:

* the integral lattices agree (`Work.BW.TV.mem_intLatE_iff_latL`), and
* the two models `PhiE a` and `phiMap a` of the same `ℝ`-linear map agree
  (`Work.BW.TV.zz_PhiE_ofLp_eq_phiMap`), so that the kernels agree.

Together with `Work.BW.mem_kerLattice_iff`, this gives the claimed equivalence.
-/

namespace Work.BW.TV

theorem mem_kerLatE_iff {F : Type*} [Field F] [NumberField F] {M N : ℕ} (a : Fin M → Fin N → F)
    (x : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) :
    x ∈ Work.BW.kerLatE a ↔
      (fun (j : Fin N) (q : NumberField.mixedEmbedding.index F) => WithLp.ofLp x (j, q))
        ∈ Work.BW.kerLattice (F := F) a := by
  have hlat := mem_intLatE_iff_latL (F := F) x
  have hmap := zz_PhiE_ofLp_eq_phiMap (F := F) a x
  rw [Work.BW.kerLatE, Submodule.mem_inf]
  change x ∈ Work.BW.intLatE F N ∧ (Work.BW.PhiE a) x = 0 ↔
    (fun (j : Fin N) (q : NumberField.mixedEmbedding.index F) => WithLp.ofLp x (j, q))
      ∈ Work.BW.kerLattice (F := F) a
  rw [Work.BW.mem_kerLattice_iff]
  constructor
  · rintro ⟨hxA, hx0⟩
    refine ⟨hlat.mp hxA, ?_⟩
    have hz : (fun (i : Fin M) (c : NumberField.mixedEmbedding.index F) =>
        WithLp.ofLp (Work.BW.PhiE a x) (i, c)) = 0 := by
      ext i c
      simp [hx0]
    rw [hmap] at hz
    exact hz
  · rintro ⟨hxB, hker⟩
    refine ⟨hlat.mpr hxB, ?_⟩
    have hof : WithLp.ofLp (Work.BW.PhiE a x)
        = (0 : Fin M × NumberField.mixedEmbedding.index F → ℝ) := by
      funext p
      obtain ⟨i, c⟩ := p
      have h := congrFun (congrFun hmap i) c
      rw [h, hker]
      simp
    refine WithLp.ofLp_injective 2 ?_
    rw [hof, WithLp.ofLp_zero]

end Work.BW.TV

end

/- SOURCE: Submission.Work.BW.finrank_ker_mulVecLin_fin -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The kernel of the linear map `v ↦ A.mulVec v` associated with a matrix `A` whose rows are
linearly independent has dimension `N - M`.

This is a direct application of the rank-nullity theorem: the rows of `A = Matrix.of a` are
exactly the family `a`, so `a` being linearly independent forces the range of `A.mulVecLin`
to have dimension `M`. -/
theorem finrank_ker_mulVecLin_fin {F : Type*} [Field F] {M N : ℕ} (a : Fin M → Fin N → F)
    (hind : LinearIndependent F a) :
    Module.finrank F (LinearMap.ker ((Matrix.of a).mulVecLin)) = N - M := by
  -- The rows of `Matrix.of a` are exactly the family `a`.
  have hrow : LinearIndependent F (Matrix.of a).row := hind
  -- Hence the range of `mulVecLin` has dimension `M`.
  have hrank : Module.finrank F (LinearMap.range ((Matrix.of a).mulVecLin)) = M := by
    show (Matrix.of a).rank = M
    rw [LinearIndependent.rank_matrix hrow, Fintype.card_fin]
  -- Rank-nullity applied to `mulVecLin`.
  have hrk := LinearMap.finrank_range_add_finrank_ker (f := (Matrix.of a).mulVecLin)
  rw [hrank, Module.finrank_fintype_fun_eq_card F, Fintype.card_fin] at hrk
  omega

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_int_mul_mem_fin -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Multiplying an element of the ring of integers by an integer (via the
`ℤ`-algebra structure on `𝓞 F`) and then viewing it in `F` is the same as
multiplying the integer cast into `F` by the element. -/
lemma coe_intSMul_ringOfIntegers {F : Type*} [Field F] [NumberField F]
    (c : ℤ) (z : NumberField.RingOfIntegers F) :
    ((algebraMap ℤ (NumberField.RingOfIntegers F) c * z : NumberField.RingOfIntegers F) : F)
      = (c : F) * (z : F) := by
  change algebraMap (NumberField.RingOfIntegers F) F
      (algebraMap ℤ (NumberField.RingOfIntegers F) c * z) = _
  rw [map_mul]
  congr 1

theorem exists_int_mul_mem_fin {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (y : Fin N → F)
    (h : ∀ j, ∃ m : ℤ, m ≠ 0 ∧ ∃ z : NumberField.RingOfIntegers F,
      (z : F) = (m : F) * y j) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ z : Fin N → NumberField.RingOfIntegers F,
      ∀ j, (z j : F) = (m : F) * y j := by
  -- For every `j` pick a nonzero denominator `mm j` and a numerator `z j`.
  choose mm hm z hz using h
  -- The common denominator is the product of the individual denominators.
  refine ⟨∏ j, mm j, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun j _ => hm j)
  · refine ⟨fun j => algebraMap ℤ (NumberField.RingOfIntegers F)
        (∏ k ∈ Finset.univ.erase j, mm k) * z j, ?_⟩
    intro j
    -- `∏_{k ≠ j} mm k * mm j = ∏_k mm k`
    have hsplit : (∏ k ∈ Finset.univ.erase j, mm k) * mm j = ∏ k, mm k :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ j)
    calc (((algebraMap ℤ (NumberField.RingOfIntegers F)
            (∏ k ∈ Finset.univ.erase j, mm k) * z j : NumberField.RingOfIntegers F)) : F)
        = ((∏ k ∈ Finset.univ.erase j, mm k : ℤ) : F) * (z j : F) :=
          coe_intSMul_ringOfIntegers _ _
      _ = ((∏ k ∈ Finset.univ.erase j, mm k : ℤ) : F) * ((mm j : F) * y j) := by rw [hz j]
      _ = (((∏ k ∈ Finset.univ.erase j, mm k) * mm j : ℤ) : F) * y j := by push_cast; ring
      _ = ((∏ k, mm k : ℤ) : F) * y j := by rw [hsplit]

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_int_mul_mem_ringOfIntegers -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

/-- Every element of a number field has a nonzero integer multiple in the ring of integers.

This is the statement that `𝒪_F` is a full `ℤ`-lattice in `F`: it says that `F` is the
localization of `𝒪_F` at the nonzero integers, which Mathlib records as the instance
`IsLocalization (Algebra.algebraMapSubmonoid (𝒪 F) ℤ⁰) F`. -/
theorem exists_int_mul_mem_ringOfIntegers_single (F : Type*) [Field F] [NumberField F] (x : F) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ z : NumberField.RingOfIntegers F,
      (z : F) = (m : F) * x := by
  obtain ⟨⟨y, s⟩, hs⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (NumberField.RingOfIntegers F)
      (nonZeroDivisors ℤ)) x
  obtain ⟨m, hm, hms⟩ := (Submonoid.mem_map).mp s.2
  have hs' : x * ((s : NumberField.RingOfIntegers F) : F) = (y : F) := hs
  have hms' : (m : NumberField.RingOfIntegers F) = (s : NumberField.RingOfIntegers F) := hms
  refine ⟨m, ?_, y, ?_⟩
  · intro h0
    exact one_ne_zero (hm.1 1 (by rw [h0, zero_mul]))
  · rw [← hs', ← hms']
    rw [show ((m : NumberField.RingOfIntegers F) : F) = (m : F) from
      (IsScalarTower.algebraMap_apply ℤ (NumberField.RingOfIntegers F) F m).symm, mul_comm]

theorem exists_int_mul_mem_ringOfIntegers {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (y : Fin N → F) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ z : Fin N → NumberField.RingOfIntegers F,
      ∀ j, (z j : F) = (m : F) * y j :=
  exists_int_mul_mem_fin y fun j => exists_int_mul_mem_ringOfIntegers_single F (y j)

end Work.BW

end

/- SOURCE: Submission.Work.BW.kerLattice_zbasis_card -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The `ℤ`-rank of the kernel lattice

`Work.BW.kerLattice F a` is the `ℤ`-span of the coordinate vectors of the mixed images of the
integral kernel vectors `{x ∈ (𝓞 F)^N : ∀ i, ∑ j, a i j * x j = 0}` of an `M × N` matrix `a` with
`F`-linearly independent rows.  This file computes its `ℤ`-rank: any `ℤ`-basis of the kernel
lattice has exactly `[F : ℚ] * (N - M)` elements.

The proof does not use any lattice-covolume theory.  The `ℚ`-linear map

`Ψ : F^N → (Fin N → index F → ℝ)`,  `Ψ y j t = (stdBasis F).repr (mixedEmbedding F (y j)) t`

is injective, and its restriction to the `F`-kernel `K = ker (a ·)` of `a` (of `F`-dimension
`N - M`, hence `ℚ`-dimension `[F : ℚ] * (N - M)`) lands inside the `ℚ`-span of any family `v` with
`span ℤ (range v) = kerLattice F a`.  Indeed, for `y ∈ K` one finds `0 ≠ m ∈ ℤ` with `m • y` an
integral vector (hence a kernel vector, since `a` has coefficients in `F`), so that
`m • Ψ y = coordVec (m • y)` lies in the kernel lattice; dividing by `m` gives `Ψ y` in the
`ℚ`-span of `v`, since the latter is a `ℚ`-submodule.  Finally, the `ℚ`-span of `k` vectors has
`ℚ`-dimension at most `k`.
-/

namespace Work.BW

open NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- The coordinate functional of the mixed space `(stdBasis F).repr`, as an `ℝ`-linear map. -/
noncomputable def mixedCoordR : NumberField.mixedEmbedding.mixedSpace F →ₗ[ℝ]
    (NumberField.mixedEmbedding.index F → ℝ) :=
  ((Finsupp.linearEquivFunOnFinite ℝ ℝ (NumberField.mixedEmbedding.index F)).toLinearMap).comp
    ((NumberField.mixedEmbedding.stdBasis F).repr).toLinearMap

/-- The composite `x ↦ (stdBasis F).repr (mixedEmbedding F x)`, as a `ℚ`-linear map. -/
noncomputable def mixedCoord : F →ₗ[ℚ] (NumberField.mixedEmbedding.index F → ℝ) :=
  (mixedCoordR (F := F)).restrictScalars ℚ |>.comp
    (AddMonoidHom.toRatLinearMap (NumberField.mixedEmbedding F).toAddMonoidHom)

lemma mixedCoord_apply (x : F) :
    mixedCoord (F := F) x
      = (NumberField.mixedEmbedding.stdBasis F).repr (NumberField.mixedEmbedding F x) := rfl

lemma mixedCoord_injective : Function.Injective (mixedCoord (F := F)) := by
  intro x y h
  exact NumberField.mixedEmbedding_injective F
    (((NumberField.mixedEmbedding.stdBasis F).repr).injective
      (by simpa [mixedCoord, mixedCoordR] using h))

/-- The `ℚ`-linear map `y ↦ (coordVec)` on `N`-tuples: the mixed coordinates of `y`. -/
noncomputable def mixedCoordVec {N : ℕ} :
    (Fin N → F) →ₗ[ℚ] (Fin N → (NumberField.mixedEmbedding.index F → ℝ)) :=
  LinearMap.pi fun j => (mixedCoord (F := F)).comp (LinearMap.proj j)

lemma mixedCoordVec_apply {N : ℕ} (y : Fin N → F) (j : Fin N) :
    mixedCoordVec (F := F) y j = mixedCoord (F := F) (y j) := rfl

lemma mixedCoordVec_injective {N : ℕ} :
    Function.Injective (mixedCoordVec (F := F) (N := N)) := by
  intro x y h
  funext j
  exact mixedCoord_injective (F := F) (congrFun h j)

theorem kerLattice_zbasis_card {F : Type*} [Field F] [NumberField F] {M N : ℕ} (hMN : M < N)
    (a : Fin M → Fin N → F) (hind : LinearIndependent F a) {k : ℕ}
    (v : Fin k → (Fin N → (NumberField.mixedEmbedding.index F → ℝ)))
    (hli : LinearIndependent ℤ v)
    (hspan : Submodule.span ℤ (Set.range v) = Work.BW.kerLattice (F := F) a) :
    Module.finrank ℚ F * (N - M) ≤ k := by
  classical
  -- The `ℚ`-span `W` of `v`, and its dimension bound.
  set W : Submodule ℚ (Fin N → (NumberField.mixedEmbedding.index F → ℝ)) :=
    Submodule.span ℚ (Set.range v) with hW
  haveI hWfin : Module.Finite ℚ ↥W := by
    rw [hW]; exact Module.Finite.span_of_finite ℚ (Set.finite_range v)
  have hWk : Module.finrank ℚ ↥W ≤ k := by
    have h := finrank_range_le_card (R := ℚ) v
    simpa [Set.finrank, hW, Fintype.card_fin] using h
  -- The kernel lattice is contained in `W`.
  have hkerLe : ∀ x, x ∈ Work.BW.kerLattice (F := F) a → x ∈ W := by
    intro x hx
    rw [← hspan] at hx
    exact Submodule.span_subset_span ℤ ℚ (Set.range v) hx
  -- The `F`-kernel of the matrix, of `F`-dimension `N - M`.
  set K : Submodule F (Fin N → F) := LinearMap.ker ((Matrix.of a).mulVecLin) with hK
  have hKfin : Module.finrank F ↥K = N - M := by
    rw [hK]; exact finrank_ker_mulVecLin_fin a hind
  haveI hKfinrat : Module.Finite ℚ ↥K :=
    FiniteDimensional.finiteDimensional_submodule (K.restrictScalars ℚ)
  have hKdim : Module.finrank ℚ ↥K = Module.finrank ℚ F * (N - M) := by
    have h := Module.finrank_mul_finrank ℚ F ↥K
    rw [hKfin] at h
    exact h.symm
  -- The mixed coordinate map.
  set Ψ : (Fin N → F) →ₗ[ℚ] (Fin N → (NumberField.mixedEmbedding.index F → ℝ)) :=
    mixedCoordVec (F := F) (N := N) with hΨ
  have hmemW : ∀ y : Fin N → F, y ∈ K → Ψ y ∈ W := by
    intro y hy
    -- clear denominators: `m • y` is an integral vector
    obtain ⟨m, hm0, z, hz⟩ := exists_int_mul_mem_ringOfIntegers (F := F) y
    have hy0 : ∀ i, ∑ j, a i j * y j = 0 := by
      intro i
      have h1 : (Matrix.of a).mulVecLin y = 0 := by
        have h := hy; rw [hK, LinearMap.mem_ker] at h; exact h
      have h2 := congrFun h1 i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h2
    -- so `z` is an integral kernel vector
    have hzker : z ∈ Work.BW.kerVecs (F := F) a := by
      intro i
      have hsum : ∑ j, a i j * ((z j : NumberField.RingOfIntegers F) : F)
          = (m : F) * ∑ j, a i j * y j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by rw [hz j]; ring)
      rw [hsum, hy0 i, mul_zero]
    -- its coordinate vector lies in the kernel lattice, hence in `W`
    have hcoord : Work.BW.coordVec (F := F) z ∈ Work.BW.kerLattice (F := F) a :=
      Submodule.subset_span (Set.mem_image_of_mem (Work.BW.coordVec (F := F)) hzker)
    have hcoordW : Work.BW.coordVec (F := F) z ∈ W := hkerLe _ hcoord
    -- and it equals `m • Ψ y`
    have hzc : Work.BW.coordVec (F := F) z = (m : ℚ) • Ψ y := by
      funext j
      have hzj : ((z j : NumberField.RingOfIntegers F) : F) = (m : ℚ) • y j := by
        rw [hz j, Algebra.smul_def]
        norm_num
      show Work.BW.coord (F := F) (NumberField.mixedEmbedding F
              ((z j : NumberField.RingOfIntegers F) : F)) = ((m : ℚ) • Ψ y) j
      rw [hzj]
      show mixedCoord (F := F) ((m : ℚ) • y j) = ((m : ℚ) • Ψ y) j
      rw [map_smul, Pi.smul_apply]
      rfl
    rw [hzc] at hcoordW
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    have := W.smul_mem ((m : ℚ)⁻¹) hcoordW
    simpa [smul_smul, inv_mul_cancel₀ hmq] using this
  -- restrict `Ψ` to `K`
  set ΨK : ↥K →ₗ[ℚ] (Fin N → (NumberField.mixedEmbedding.index F → ℝ)) :=
    Ψ.comp ((Submodule.subtype K).restrictScalars ℚ) with hΨK
  have hΨKapp : ∀ x : ↥K, ΨK x = Ψ x := fun x => rfl
  have hinj : Function.Injective ΨK := by
    intro x y hxy
    have h2 : Ψ (x : Fin N → F) = Ψ (y : Fin N → F) := by
      rw [← hΨKapp x, ← hΨKapp y]; exact hxy
    exact Subtype.ext (mixedCoordVec_injective h2)
  have hrangeLe : LinearMap.range ΨK ≤ W := by
    rintro z ⟨y, hy⟩
    rw [← hy, hΨKapp y]
    exact hmemW _ y.2
  have hrn := LinearMap.finrank_range_add_finrank_ker ΨK
  have hkerbot : LinearMap.ker ΨK = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  rw [hkerbot, finrank_bot, add_zero] at hrn
  calc Module.finrank ℚ F * (N - M) = Module.finrank ℚ ↥K := hKdim.symm
    _ = Module.finrank ℚ ↥(LinearMap.range ΨK) := hrn.symm
    _ ≤ Module.finrank ℚ ↥W := Submodule.finrank_mono hrangeLe
    _ ≤ k := hWk

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_basis_comap_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The `ℤ`-rank of the pullback of the kernel lattice

Let `F` be a number field, `d = [F : ℚ]`, and let `a : Fin M → Fin N → F` be a matrix with
`F`-linearly independent rows.  The kernel lattice `kerLattice a` lives in the mixed coordinate
space `CoordSpace F N = ℝ^{d·N}`, and its pullback along the coordinate map
`coordVecLin : (Fin N → 𝓞 F) →ₗ[ℤ] CoordSpace F N` -- which is, as a set, the set
`kerVecs a` of integral kernel vectors of `a` (see `mem_comap_coordVecLin_iff`) -- is a free
`ℤ`-module whose rank is at most `d · (N - M)`.

Indeed, the spanning set `b` of the pullback gives, via the pointwise coercion to `F`, a family of
`ℚ`-linearly independent vectors of `F^N` (a `ℤ`-basis is `ℤ`-independent, and linear independence
over `ℤ` implies linear independence over `ℚ` by `LinearIndependent.iff_fractionRing`) which lies in
the `F`-kernel `ker (a ·)` of `a`, of `ℚ`-dimension `d · (N - M)` by rank-nullity
(`finrank_ker_mulVecLin_fin` and `Module.finrank_mul_finrank`).

Consequently any `ℤ`-basis of the pullback -- for instance the one produced by
`exists_zbasis_kerLattice` -- has at most `d · (N - M)` elements.
-/

namespace Work.BW

open NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- The pointwise `ℤ`-linear map `x ↦ (fun j => (x j : F))` from integral vectors to `F`-vectors. -/
noncomputable def toF {N : ℕ} : (Fin N → RingOfIntegers F) →ₗ[ℤ] (Fin N → F) where
  toFun x := fun j => (x j : F)
  map_add' x y := by funext j; simp
  map_smul' n x := by funext j; simp

omit [NumberField F] in
lemma toF_injective {N : ℕ} : Function.Injective (toF (F := F) (N := N)) := by
  intro x y h
  funext j
  exact Subtype.ext (congrFun h j)

/-- The pullback `(kerLattice a).comap coordVecLin` is a free `ℤ`-module of rank at most
`[F : ℚ] · (N - M)`: any of its `ℤ`-bases has at most `[F : ℚ] · (N - M)` elements. -/
theorem card_basis_comap_le {F : Type*} [Field F] [NumberField F] {M N k : ℕ}
    (a : Fin M → Fin N → F) (hind : LinearIndependent F a)
    (b : Module.Basis (Fin k) ℤ ↥((Work.BW.kerLattice (F := F) a).comap
      (Work.BW.coordVecLin (F := F)))) :
    k ≤ Module.finrank ℚ F * (N - M) := by
  classical
  set Lp := (kerLattice (F := F) a).comap (coordVecLin (F := F)) with hLp
  -- The family `ψ ∘ b` of `F`-vectors underlying the basis.
  let ψ : ↥Lp →ₗ[ℤ] (Fin N → F) := (toF (F := F) (N := N)).comp (Submodule.subtype Lp)
  have hψinj : Function.Injective ψ := by
    intro x y h
    exact Subtype.ext (toF_injective h)
  -- A `ℤ`-basis is `ℤ`-independent, and `ℤ`-independence over a `ℚ`-module is `ℚ`-independence.
  have hZ : LinearIndependent ℤ (ψ ∘ ⇑b) :=
    b.linearIndependent.map' ψ (LinearMap.ker_eq_bot.mpr hψinj)
  have hQ : LinearIndependent ℚ (ψ ∘ ⇑b) :=
    (LinearIndependent.iff_fractionRing (R := ℤ) (K := ℚ)).mp hZ
  -- The `F`-kernel of `a`.
  set K : Submodule F (Fin N → F) := LinearMap.ker ((Matrix.of a).mulVecLin) with hK
  -- Its elements are kernel vectors of `a`.
  have hmem : ∀ i, (ψ ∘ ⇑b) i ∈ K.restrictScalars ℚ := by
    intro i
    have hx : ((b i : ↥Lp) : Fin N → RingOfIntegers F) ∈ kerVecs (F := F) a :=
      (mem_comap_coordVecLin_iff (F := F) a _).mp (b i).2
    have hy : ∀ i', ∑ j, a i' j * ((ψ ∘ ⇑b) i) j = 0 := by
      intro i'
      simpa [ψ, toF, LinearMap.comp_apply] using hx i'
    show (Matrix.of a).mulVecLin ((ψ ∘ ⇑b) i) = 0
    funext i'
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.of_apply, Pi.zero_apply, dotProduct]
    rw [hy i']
  -- The `ℚ`-span of the family lies in the kernel, and has exactly `k` dimensions.
  have hspan_le : Submodule.span ℚ (Set.range (ψ ∘ ⇑b)) ≤ K.restrictScalars ℚ :=
    Submodule.span_le.mpr (fun x hx => by
      obtain ⟨i, rfl⟩ := hx
      exact hmem i)
  have hcard : Module.finrank ℚ ↥(Submodule.span ℚ (Set.range (ψ ∘ ⇑b))) = k := by
    rw [finrank_span_eq_card hQ, Fintype.card_fin]
  have hfinK : Module.Finite ℚ ↥(K.restrictScalars ℚ) :=
    FiniteDimensional.finiteDimensional_submodule (K.restrictScalars ℚ)
  have hmono : Module.finrank ℚ ↥(Submodule.span ℚ (Set.range (ψ ∘ ⇑b))) ≤
      Module.finrank ℚ ↥(K.restrictScalars ℚ) := Submodule.finrank_mono hspan_le
  -- Rank-nullity over `F`, then base change to `ℚ`.
  have hKdim : Module.finrank ℚ ↥(K.restrictScalars ℚ) = Module.finrank ℚ F * (N - M) := by
    have hfin : Module.finrank F ↥K = N - M := by
      rw [hK]; exact finrank_ker_mulVecLin_fin a hind
    have h := Module.finrank_mul_finrank ℚ F ↥K
    rw [hfin] at h
    exact h.symm
  exact le_trans (le_of_eq hcard.symm) (le_trans hmono (le_of_eq hKdim))

end Work.BW

end

/- SOURCE: Submission.Work.BW.TV.kerLattice_zbasis -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# A `ℤ`-basis of the kernel lattice `Work.BW.kerLattice`

`Work.BW.kerLattice F a` is the `ℤ`-span, inside the mixed coordinate space
`Fin N → (NumberField.mixedEmbedding.index F → ℝ)`, of the coordinate vectors `coordVec x` of the
integral kernel vectors `x ∈ (𝓞 F)^N` of an `M × N` matrix `a` with `F`-linearly independent rows
(`M < N`).  This file exhibits a `ℤ`-basis of it of cardinality `[F : ℚ] * (N - M)`.

The proof is the standard one for such a kernel lattice.  The pullback

`L = (kerLattice a).comap coordVecLin`

along the coordinate map `coordVecLin : (𝓞 F)^N →ₗ[ℤ] CoordSpace F N` (which is, as a set, exactly
`Work.BW.kerVecs a`, the set of integral kernel vectors of `a`) is a `ℤ`-submodule of the free
`ℤ`-module `(𝓞 F)^N`, so by `Submodule.basisOfPid` it has a `ℤ`-basis `b` indexed by `Fin k`; since
`coordVecLin` is injective and maps `L` *onto* `kerLattice a`, the family `i ↦ coordVecLin (b i)` is
`ℤ`-independent and spans `kerLattice a`.  The cardinality `k` is pinned down by two inequalities:

* `k ≤ [F:ℚ]·(N-M)` (`Work.BW.card_basis_comap_le`): the integral kernel vectors, coerced to `F`,
  are `ℚ`-independent elements of the kernel of the matrix `a`, which has `ℚ`-dimension
  `[F:ℚ]·(N-M)`;
* `[F:ℚ]·(N-M) ≤ k` (`Work.BW.kerLattice_zbasis_card`).

The basis is then reindexed along `Fin k ≃ Fin ([F:ℚ]·(N-M))`.
-/

namespace Work.BW.TV

open NumberField

/-- Transport along `coordVecLin`: any `ℤ`-basis `B` of the pullback
`(Work.BW.kerLattice a).comap Work.BW.coordVecLin` of the kernel lattice maps to a `ℤ`-independent
family spanning the kernel lattice itself.  Indeed `coordVecLin` is injective and carries the
pullback *onto* the kernel lattice (`Work.BW.coordVecLin_ker`,
`Work.BW.map_comap_coordVecLin`). -/
theorem coordVecLin_basis_comap {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) {k : ℕ}
    (B : Module.Basis (Fin k) ℤ ↥((Work.BW.kerLattice (F := F) a).comap
      (Work.BW.coordVecLin (F := F)))) :
    LinearIndependent ℤ
        (fun i => Work.BW.coordVecLin (F := F)
          (((B i : ↥((Work.BW.kerLattice (F := F) a).comap (Work.BW.coordVecLin (F := F)))) :
            Fin N → NumberField.RingOfIntegers F))) ∧
      Submodule.span ℤ
        (Set.range (fun i => Work.BW.coordVecLin (F := F)
          (((B i : ↥((Work.BW.kerLattice (F := F) a).comap (Work.BW.coordVecLin (F := F)))) :
            Fin N → NumberField.RingOfIntegers F))))
        = Work.BW.kerLattice (F := F) a := by
  classical
  let L : Submodule ℤ (Fin N → NumberField.RingOfIntegers F) :=
    (Work.BW.kerLattice (F := F) a).comap (Work.BW.coordVecLin (F := F))
  constructor
  · exact ((B.linearIndependent).map' (Submodule.subtype L) (Submodule.ker_subtype L)).map'
      (Work.BW.coordVecLin (F := F)) (Work.BW.coordVecLin_ker (F := F))
  · have hspan_coe : Submodule.span ℤ
        (Set.range (fun i : Fin k => ((B i : ↥L) : Fin N → NumberField.RingOfIntegers F)))
        = L :=
      Work.BW.span_range_coe_basis (R := ℤ) (M := Fin N → NumberField.RingOfIntegers F) L B
    have h := Submodule.map_span (Work.BW.coordVecLin (F := F))
      (Set.range (fun i : Fin k => ((B i : ↥L) : Fin N → NumberField.RingOfIntegers F)))
    rw [hspan_coe, Work.BW.map_comap_coordVecLin (F := F) a] at h
    rw [← Set.range_comp] at h
    exact h.symm

theorem kerLattice_zbasis {F : Type*} [Field F] [NumberField F] {M N : ℕ} (hMN : M < N)
    (a : Fin M → Fin N → F) (hind : LinearIndependent F a) :
    ∃ v : Fin (Module.finrank ℚ F * (N - M)) →
        (Fin N → (NumberField.mixedEmbedding.index F → ℝ)),
      LinearIndependent ℤ v ∧ Submodule.span ℤ (Set.range v) = Work.BW.kerLattice (F := F) a := by
  classical
  -- The unmixed model of the kernel lattice: the pullback of `kerLattice a` along `coordVecLin`.
  let L : Submodule ℤ (Fin N → NumberField.RingOfIntegers F) :=
    (Work.BW.kerLattice (F := F) a).comap (Work.BW.coordVecLin (F := F))
  -- A `ℤ`-basis of `L`, indexed by `Fin k`.
  obtain ⟨k, bL⟩ := Submodule.basisOfPid
    (Module.Free.chooseBasis ℤ (Fin N → NumberField.RingOfIntegers F)) L
  obtain ⟨hli, hspan⟩ := coordVecLin_basis_comap (F := F) a bL
  -- The two bounds on `k`.
  have hge : Module.finrank ℚ F * (N - M) ≤ k :=
    Work.BW.kerLattice_zbasis_card (F := F) hMN a hind
      (fun i => Work.BW.coordVecLin (F := F)
        (((bL i : ↥L) : Fin N → NumberField.RingOfIntegers F))) hli hspan
  have hle : k ≤ Module.finrank ℚ F * (N - M) := Work.BW.card_basis_comap_le (F := F) a hind bL
  have hk : k = Module.finrank ℚ F * (N - M) := le_antisymm hle hge
  -- Reindex the basis of `L` along `Fin k ≃ Fin ([F:ℚ]·(N-M))`.
  let b' : Module.Basis (Fin (Module.finrank ℚ F * (N - M))) ℤ ↥L := bL.reindex (finCongr hk)
  obtain ⟨hli', hspan'⟩ := coordVecLin_basis_comap (F := F) a b'
  exact ⟨fun i => Work.BW.coordVecLin (F := F)
    (((b' i : ↥L) : Fin N → NumberField.RingOfIntegers F)), hli', hspan'⟩

end Work.BW.TV

end

/- SOURCE: Submission.Work.BW.sieg2_det_ne_zero -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Nonvanishing of the mixed-coordinate Gram determinant

The mixed coordinate space `SiegCoord F N = ℝ^{d N}` (`d = [F : ℚ]`) carries the Euclidean
inner product obtained by reading off the coordinates of the orthonormal basis
`mixedEmbedding.stdBasis F`.  The explicit sum `siegInner` defined in `sieg2Defs` is precisely
that Euclidean dot product: the index set `mixedEmbedding.index F` splits as one coordinate per
*real* infinite place and two coordinates (real and imaginary part) per *complex* infinite place.

Consequently the "Gram matrix" `fun i j => siegInner (x i) (x j)` of a family of vectors is a
genuine Gram matrix, and it is non-singular as soon as the family is linearly independent over
`ℝ`.  We prove this through the matrix identity `G = M * Mᵀ`, where `M` is the matrix whose rows
are the vectors: if `G` were singular there would be a nonzero `c` with `G *ᵥ c = 0`, whence
`(Mᵀ *ᵥ c) ⬝ᵥ (Mᵀ *ᵥ c) = c ⬝ᵥ (G *ᵥ c) = 0`, so `Mᵀ *ᵥ c = 0`, i.e. `∑ i, c i • x i = 0`,
contradicting linear independence.
-/

open NumberField
open scoped Classical
open Matrix

namespace Work.BW

/-- In mixed coordinates, `siegInner` is the ordinary Euclidean dot product over the full index
set `Fin N × mixedEmbedding.index F` (one coordinate per real place, two per complex place). -/
theorem siegInner_eq_sum {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (x y : SiegCoord F N) :
    siegInner x y = ∑ p : Fin N × NumberField.mixedEmbedding.index F, x p.1 p.2 * y p.1 p.2 := by
  simp only [siegInner, Fintype.sum_prod_type, Fintype.sum_sum_type,
    NumberField.InfinitePlace.sum_eq_sum_add_sum]
  apply Finset.sum_congr rfl; intro j _
  congr 1
  · apply Finset.sum_congr rfl; intro a _
    rw [dif_pos a.2]
  · apply Finset.sum_congr rfl; intro c _
    rw [dif_neg (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr c.2), Fin.sum_univ_two]

/-- A Gram-type determinant built from the Euclidean dot product of a family of real vectors is
nonzero whenever the family is linearly independent. -/
theorem gram_det_ne_zero {ι : Type*} [Fintype ι] {N K : ℕ}
    (x : Fin K → (Fin N → ι → ℝ)) (hli : LinearIndependent ℝ x) :
    (Matrix.of (fun i j : Fin K => ∑ p : Fin N × ι, x i p.1 p.2 * x j p.1 p.2)).det ≠ 0 := by
  classical
  set M : Matrix (Fin K) (Fin N × ι) ℝ := fun i p => x i p.1 p.2
  have hGM : (Matrix.of (fun i j : Fin K => ∑ p : Fin N × ι, x i p.1 p.2 * x j p.1 p.2))
      = M * Mᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    exact Finset.sum_congr rfl (fun p _ => by simp [M])
  rw [hGM]
  intro hdet
  obtain ⟨c, hcne, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 : c ⬝ᵥ ((M * Mᵀ).mulVec c) = 0 := by rw [hc]; simp
  have hvec : Matrix.vecMul c M = Mᵀ.mulVec c := by
    funext p
    simp only [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have h2 : c ⬝ᵥ ((M * Mᵀ).mulVec c) = (Mᵀ.mulVec c) ⬝ᵥ (Mᵀ.mulVec c) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
  have h3 : Mᵀ.mulVec c = 0 := dotProduct_self_eq_zero.mp (h2 ▸ h1)
  have hcomp : ∀ (j : Fin N) (q : ι), (Mᵀ.mulVec c) (j, q) = ∑ i, c i * x i j q := by
    intro j q
    simp only [Matrix.mulVec, M]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hz : ∑ i, c i • x i = 0 := by
    funext j q
    have hL : (∑ i, c i • x i) j q = ∑ i, c i * x i j q := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hL, ← hcomp j q]
    simp [h3]
  exact hcne (funext (Fintype.linearIndependent_iff.mp hli c hz))

theorem sieg2_det_ne_zero {F : Type*} [Field F] [NumberField F] {N K : ℕ}
    (v : Fin K → (Fin N → NumberField.RingOfIntegers F))
    (hli : LinearIndependent ℝ (fun i => Work.BW.siegCoord (v i))) :
    Matrix.det (Matrix.of (fun i j : Fin K =>
      Work.BW.siegInner (Work.BW.siegCoord (v i)) (Work.BW.siegCoord (v j)))) ≠ 0 := by
  classical
  have heq : Matrix.of (fun i j : Fin K =>
        Work.BW.siegInner (Work.BW.siegCoord (v i)) (Work.BW.siegCoord (v j)))
      = Matrix.of (fun i j : Fin K =>
          ∑ p : Fin N × NumberField.mixedEmbedding.index F,
            Work.BW.siegCoord (v i) p.1 p.2 * Work.BW.siegCoord (v j) p.1 p.2) := by
    ext i j
    exact siegInner_eq_sum _ _
  rw [heq]
  exact gram_det_ne_zero (fun i => Work.BW.siegCoord (v i)) hli

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_kerLatE_aux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Bridges for `Work.BW.sieg2_kerLatE_family`

The main theorem `Work.BW.sieg2_kerLatE_family` extracts, from a `ℤ`-basis `b` of the kernel
lattice `kerLatK a`, a family of *integral kernel tuples* `v i : (𝓞 F)^N` whose mixed coordinates
`siegCoord (v i)` are the vectors `kerLatEval a (b i)` themselves.

This file collects the coordinate bridges: the map `siegCoordE` that assembles the mixed
coordinates of an integral tuple into the Euclidean coordinate space
`EuclideanSpace ℝ (Fin N × index F)`, its surjectivity onto the integral lattice `intLatE F N`,
and the identifications

* `psiAssemble_PhiE` : the coordinate model `PhiE a` is the conjugation of `Phi a`;
* `psiAssemble_siegCoord` : `siegCoord` are the coordinates in the orthonormal basis, so their
  expansion is `meK`;
* `Phi_meK_sum` : `Phi a` applied to a tuple of `meK`s is `meK` of the row combinations;
* `meK_eq_zero` : `meK` vanishes only at `0`;
* `inner_siegCoordE` : the Euclidean inner product of two such vectors is `siegInner` of their
  mixed coordinates.
-/

open NumberField
open scoped Classical

noncomputable section

namespace Work.BW

variable {F : Type*} [Field F] [NumberField F]

/-- The mixed coordinates of an integral tuple, assembled into the Euclidean coordinate space
`EuclideanSpace ℝ (Fin N × index F)`.  This is the map whose values are exactly the points of the
integral lattice `intLatE F N`. -/
abbrev siegCoordE {N : ℕ} (v : Fin N → NumberField.RingOfIntegers F) :
    EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) :=
  WithLp.toLp 2 (fun p : Fin N × NumberField.mixedEmbedding.index F => siegCoord v p.1 p.2)

@[simp] theorem siegCoordE_ofLp {N : ℕ} (v : Fin N → NumberField.RingOfIntegers F) :
    (siegCoordE v).ofLp = fun p : Fin N × NumberField.mixedEmbedding.index F =>
      siegCoord v p.1 p.2 := rfl

/-- `siegCoord` of a tuple of algebraic integers is `coordVec` of that tuple. -/
theorem siegCoord_eq_coordVec {N : ℕ} (v : Fin N → NumberField.RingOfIntegers F) :
    siegCoord v = coordVec (F := F) v := rfl

/-- The `ℤ`-linear uncurrying of `Work.BW.TV.ofLpMap`, applied to `siegCoord`, is `siegCoordE`. -/
@[simp] theorem TV_toEMap_siegCoord {N : ℕ} (v : Fin N → NumberField.RingOfIntegers F) :
    TV.toEMap F N (siegCoord v) = siegCoordE v := rfl

/-- **The range of `siegCoordE` is the integral lattice**: every point of `intLatE F N` is the
mixed coordinate vector of an integral tuple. -/
theorem siegCoordE_surjective_intLatE (N : ℕ) :
    ∀ y ∈ intLatE F N, ∃ v : Fin N → NumberField.RingOfIntegers F, siegCoordE v = y := by
  intro y hy
  have hy' : TV.ofLpMap F N y ∈ latL F N := (TV.mem_intLatE_iff_latL (F := F) y).mp hy
  have hy'' : TV.ofLpMap F N y ∈ Set.range (coordVec (F := F) (N := N)) := by
    rw [← latL_eq_range]
    exact hy'
  obtain ⟨v, hv⟩ := hy''
  refine ⟨v, ?_⟩
  rw [(TV_toEMap_siegCoord (F := F) (N := N) v).symm, siegCoord_eq_coordVec, hv,
    TV.toEMap_ofLpMap]

/-- The coordinate model `PhiE a` is the conjugate of the mixed-space model `Phi a` by the
assembly of coordinates in the orthonormal basis. -/
theorem psiAssemble_PhiE {M N : ℕ} (a : Fin M → Fin N → F)
    (x : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) :
    psiAssemble (F := F) M (WithLp.ofLp (PhiE a x)) =
      Phi a (psiAssemble (F := F) N (WithLp.ofLp x)) := by
  rw [PhiE_ofLp_mulVec]
  exact psiAssemble_mulVec a (WithLp.ofLp x)

/-- Expanding the mixed coordinates of an integral tuple in the orthonormal basis gives the tuple
of its `meK`-images. -/
theorem psiAssemble_siegCoord {N : ℕ} (v : Fin N → NumberField.RingOfIntegers F) :
    psiAssemble (F := F) N (fun p : Fin N × NumberField.mixedEmbedding.index F =>
        siegCoord v p.1 p.2)
      = fun j => meK (((v j : NumberField.RingOfIntegers F)) : F) := by
  funext j
  rw [psiAssemble_apply]
  have hc : ∀ c : NumberField.mixedEmbedding.index F,
      siegCoord v (j, c).1 (j, c).2
        = WithLp.ofLp ((NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr
            (meK (((v j : NumberField.RingOfIntegers F)) : F))) c := by
    intro c
    rw [show siegCoord v (j, c).1 (j, c).2 = coord (F := F)
        (NumberField.mixedEmbedding F (((v j : NumberField.RingOfIntegers F)) : F)) c from rfl]
    rw [← TV.zz_coord_toMixed (F := F) (meK (F := F)
        (((v j : NumberField.RingOfIntegers F)) : F))]
    simp [meK]
  rw [← OrthonormalBasis.sum_repr (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F)
    (meK (((v j : NumberField.RingOfIntegers F)) : F))]
  apply Finset.sum_congr rfl
  intro c _
  rw [hc c]

/-- `meK` is additive. -/
theorem sieg2_meK_sum {ι : Type*} (s : Finset ι) (f : ι → F) :
    meK (∑ i ∈ s, f i) = ∑ i ∈ s, meK (f i) := by
  simp only [meK, map_sum]

/-- Multiplication by `a : F` sends the image of `b` under `meK` to the image of `a * b`. -/
theorem sieg2_mulK_meK (a b : F) : mulK a (meK b) = meK (a * b) := by
  simp only [mulK_apply, meK]; simp

/-- The row map `Phi a` applied to a tuple of `meK`-images is `meK` of the row combinations. -/
theorem Phi_meK_sum {M N : ℕ} (a : Fin M → Fin N → F)
    (v : Fin N → NumberField.RingOfIntegers F) :
    Phi a (fun j => meK (((v j : NumberField.RingOfIntegers F)) : F)) =
      fun i => meK (∑ j, a i j * (((v j : NumberField.RingOfIntegers F)) : F)) := by
  funext i
  rw [Phi_apply]
  rw [Finset.sum_congr rfl (fun j _ => sieg2_mulK_meK (a i j) _)]
  rw [← sieg2_meK_sum Finset.univ]

/-- `meK` vanishes only at `0`. -/
theorem meK_eq_zero {x : F} : meK x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 : NumberField.mixedEmbedding F x = 0 := by
      have h3 := congrArg (NumberField.mixedEmbedding.euclidean.toMixed F) h
      simpa [meK] using h3
    exact NumberField.mixedEmbedding_injective F (by simpa using h2)
  · rintro rfl
    simp [meK]

/-- The Euclidean inner product of two mixed coordinate vectors is `siegInner`. -/
theorem inner_siegCoordE {N : ℕ} (v w : Fin N → NumberField.RingOfIntegers F) :
    inner ℝ (siegCoordE v) (siegCoordE w) = siegInner (siegCoord v) (siegCoord w) := by
  rw [siegInner_eq_sum]
  rw [show inner ℝ (siegCoordE v) (siegCoordE w)
      = ∑ p : Fin N × NumberField.mixedEmbedding.index F,
          (siegCoordE v).ofLp p * (siegCoordE w).ofLp p from by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]]

/-- Coercing a linearly independent family of a submodule into its ambient module preserves
`ℤ`-linear independence. -/
theorem linearIndependent_coe_submodule {R : Type*} [Ring R] {V : Type*} [AddCommGroup V]
    [Module R V] {L : Submodule R V} {ι : Type*} {w : ι → L} (h : LinearIndependent R w) :
    LinearIndependent R (fun i => (w i : V)) :=
  h.map' (Submodule.subtype L) (Submodule.ker_subtype L)

/-- The mixed coordinate vectors of a `ℤ`-basis of the kernel lattice are `ℤ`-linearly
independent. -/
theorem linearIndependent_kerLatEval {M N : ℕ} (a : Fin M → Fin N → F) {ι : Type*}
    (b : Module.Basis ι ℤ ↥(kerLatK (F := F) a)) :
    LinearIndependent ℤ (fun i => kerLatEval (F := F) a (b i)) := by
  have h1 : LinearIndependent ℤ (fun i =>
      (((b i : kerLatK (F := F) a)) : ↥(LinearMap.ker
        (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))))) :=
    linearIndependent_coe_submodule (R := ℤ) (L := kerLatK (F := F) a)
      (w := fun i => b i) b.linearIndependent
  have h2 := linearIndependent_coe_submodule (R := ℤ)
    (L := (LinearMap.ker (PhiE a : EuclideanSpace ℝ
      (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))).restrictScalars ℤ)
    (w := fun i => (((b i : kerLatK (F := F) a)) : ↥(LinearMap.ker
      (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))))) h1
  simpa only [kerLatEval] using h2

end Work.BW

end

end

/- SOURCE: Submission.Work.BW.exists_zbasis_kerLattice -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Module NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- The kernel lattice `kerLattice a` of an `F`-linearly independent system of `M < N` forms over a
number field `F` has a `ℤ`-basis of cardinality `[F:ℚ]·(N-M)`.

Concretely: there is a `ℤ`-linearly independent family `v` of `[F:ℚ]·(N-M)` vectors of the mixed
coordinate space `CoordSpace F N = ℝ^{[F:ℚ]·N}` whose `ℤ`-span is exactly `kerLattice a`.

Route.  Pull back along `coordVecLin : (Fin N → 𝓞 F) →ₗ[ℤ] CoordSpace F N` (the `ℤ`-linear map
`x ↦ coordVec x`, built from `Work.BW.coordVec_add` and `Work.BW.coordVec_zsmul`): the pullback
`Lp = (kerLattice a).comap coordVecLin` is, as a set, the set of integral kernel vectors
(`Work.BW.mem_kerLattice_iff`, `Work.BW.coordVec_kerVecs_of_mem_kerLattice` for the surjectivity of
`coordVecLin` onto `kerLattice a`).  `Lp` is a submodule of the free `ℤ`-module
`Fin N → 𝓞 F`, so `Submodule.basisOfPid` gives a `ℤ`-basis `b : Basis (Fin k) ℤ ↥Lp` (use
`NumberField.RingOfIntegers.basis F` and `Basis.pi`, or transfer along
`(Fin N → 𝓞 F) ≃ₗ[ℤ] (Fin N × ι → ℤ)` and use `Pi.basisFun`).  Then
`v i := coordVecLin (b i)` is `ℤ`-independent (injectivity of `coordVecLin`) and spans
`coordVecLin '' Lp = kerLattice a`.  Finally `k = [F:ℚ]·(N-M)`:
`k ≤ [F:ℚ]·(N-M)` because the elements `(b i : Fin N → 𝓞 F)` are `ℤ`-independent, hence
`ℚ`-independent, inside the `ℚ`-vector space `Fin N → F`, where they lie in the kernel `K` of the
matrix `a`, of `ℚ`-dimension `[F:ℚ]·(N-M)` (`Work.BW.finrank_ker_mulVecLin_fin` with
`Module.finrank_mul_finrank`); and `[F:ℚ]·(N-M) ≤ k` is
`Work.BW.kerLattice_zbasis_card hMN a hind hv hspan`. -/
theorem exists_zbasis_kerLattice {F : Type*} [Field F] [NumberField F] {M N : ℕ} (hMN : M < N)
    (a : Fin M → Fin N → F) (hind : LinearIndependent F a) :
    ∃ v : Fin (Module.finrank ℚ F * (N - M)) → Work.BW.CoordSpace F N,
      LinearIndependent ℤ v ∧
      Submodule.span ℤ (Set.range v) = Work.BW.kerLattice (F := F) a := by
  classical
  -- The unmixed model of the kernel lattice: the pullback of `kerLattice a` along `coordVecLin`.
  let Lp : Submodule ℤ (Fin N → RingOfIntegers F) :=
    (kerLattice (F := F) a).comap (coordVecLin (F := F))
  -- A `ℤ`-basis of that pullback, indexed by `Fin k`.
  obtain ⟨k, bLp⟩ :=
    Submodule.basisOfPid (Module.Free.chooseBasis ℤ (Fin N → RingOfIntegers F)) Lp
  -- For any basis `B` of `Lp`, the family `i ↦ coordVecLin (B i)` is `ℤ`-independent and spans
  -- the kernel lattice.
  have key : ∀ {k : ℕ} (B : Basis (Fin k) ℤ ↥Lp),
      LinearIndependent ℤ
        (fun i => coordVecLin (F := F) (((B i : ↥Lp) : Fin N → RingOfIntegers F))) ∧
      Submodule.span ℤ
        (Set.range (fun i => coordVecLin (F := F) (((B i : ↥Lp) : Fin N → RingOfIntegers F))))
        = kerLattice (F := F) a := by
    intro k B
    constructor
    · exact ((B.linearIndependent).map' (Submodule.subtype Lp) (Submodule.ker_subtype Lp)).map'
        (coordVecLin (F := F)) (coordVecLin_ker (F := F))
    · have hspan_coe : Submodule.span ℤ
          (Set.range (fun i : Fin k => ((B i : ↥Lp) : Fin N → RingOfIntegers F))) = Lp :=
        span_range_coe_basis (R := ℤ) (M := Fin N → RingOfIntegers F) Lp B
      have h := Submodule.map_span (coordVecLin (F := F))
        (Set.range (fun i : Fin k => ((B i : ↥Lp) : Fin N → RingOfIntegers F)))
      rw [hspan_coe, map_comap_coordVecLin (F := F) a] at h
      rw [← Set.range_comp] at h
      exact h.symm
  obtain ⟨hli_k, hspan_k⟩ := key bLp
  -- The two bounds on `k`.
  have hk_ge : Module.finrank ℚ F * (N - M) ≤ k :=
    kerLattice_zbasis_card hMN a hind
      (fun i => coordVecLin (F := F) (((bLp i : ↥Lp) : Fin N → RingOfIntegers F))) hli_k hspan_k
  have hk_le : k ≤ Module.finrank ℚ F * (N - M) := card_basis_comap_le a hind bLp
  have hk : k = Module.finrank ℚ F * (N - M) := le_antisymm hk_le hk_ge
  -- Reindex the basis of `Lp` by `Fin ([F:ℚ]·(N-M))`.
  let e : Fin k ≃ Fin (Module.finrank ℚ F * (N - M)) := finCongr hk
  let b' : Basis (Fin (Module.finrank ℚ F * (N - M))) ℤ ↥Lp := bLp.reindex e
  obtain ⟨hli', hspan'⟩ := key b'
  exact ⟨fun i => coordVecLin (F := F) (((b' i : ↥Lp) : Fin N → RingOfIntegers F)), hli', hspan'⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_Phi_img_discrete -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Discreteness of the image of the integral lattice under `Phi a`

For a number field `F`, an integer matrix `a : Fin M → Fin N → F`, and the integral lattice
`PLat F N = (𝓞 F)^N ⊆ (KE F)^N` (the product model of the Euclidean mixed space), the image

  `Submodule.map ((Phi a).restrictScalars ℤ) (PLat F N) ⊆ (KE F)^M`

of the integral lattice under the `ℝ`-linear row map
`Phi a y i = ∑_j meK (a i j) * y j` is a discrete `ℤ`-submodule of `(KE F)^M`.

The proof does not need any genericity assumption on `a`: writing `Δ` for the product of
common denominators of the entries of `a`, the key point is that

  `Δ • (Phi a y) = Phi (Δ • a) y ∈ PLat F M` for every `y ∈ PLat F N`,

because `Δ • a` has integral entries and multiplication by an element of `𝓞 F` preserves the
integral lattice.  Hence the scaling map `z ↦ Δ • z` is a continuous injection from the image
lattice into the discrete lattice `PLat F M = (𝓞 F)^M`, which forces the image to be discrete.
-/

set_option linter.style.haveILetI false

open NumberField
open scoped Classical

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-! ## Discreteness of `PLat F N` -/

/-- The product lattice `PLat F N = (𝓞 F)^N` is discrete: it is a finite product of the
(discrete) Euclidean integral lattices. -/
theorem sieg2PhiImg_PLat_discrete (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    DiscreteTopology ↥(PLat F N) := by
  have hS : ∀ _j : Fin N,
      DiscreteTopology ↥(NumberField.mixedEmbedding.euclidean.integerLattice F) :=
    fun _ => inferInstance
  haveI := hS
  haveI hpi : DiscreteTopology
      (∀ j : Fin N, ↥(NumberField.mixedEmbedding.euclidean.integerLattice F)) := inferInstance
  let f : ↥(PLat F N) → (∀ j : Fin N,
      ↥(NumberField.mixedEmbedding.euclidean.integerLattice F)) :=
    fun x j => ⟨(x : Fin N → KE F) j, (mem_PLat x.1).mp x.2 j⟩
  have hc : Continuous f := by
    apply continuous_pi
    intro j
    exact Continuous.subtype_mk ((continuous_apply j).comp continuous_subtype_val)
      (fun x => (mem_PLat x.1).mp x.2 j)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun hxy j)
  exact DiscreteTopology.of_continuous_injective hc hinj

/-! ## Elementary compatibilities of `meK` with `ℤ`-scalars and finite sums -/

/-- `meK` commutes with integer scaling. -/
theorem sieg2PhiImg_meK_zsmul (m : ℤ) (w : F) : meK (m • w) = m • meK w := by
  simp only [meK, map_zsmul]

/-- `meK` commutes with finite sums. -/
theorem sieg2PhiImg_meK_sum_univ {ι : Type*} [Fintype ι] (f : ι → F) :
    meK (∑ i, f i) = ∑ i, meK (f i) := by
  simp only [meK, map_sum]

/-- Multiplication by `a : F` sends the image of `b` under `meK` to the image of `a * b`. -/
theorem sieg2PhiImg_mulK_meK (a b : F) : mulK a (meK b) = meK (a * b) := by
  simp only [mulK_apply, meK]; simp

/-- `meK` of an algebraic integer lies in the Euclidean integral lattice. -/
theorem sieg2PhiImg_meK_coe_mem_integerLattice (c : 𝓞 F) :
    meK ((c : F)) ∈ NumberField.mixedEmbedding.euclidean.integerLattice F := by
  rw [NumberField.mixedEmbedding.euclidean.integerLattice, ZLattice.comap]
  simp only [Submodule.mem_comap, NumberField.mixedEmbedding.integerLattice,
    LinearMap.mem_range]
  exact ⟨c, rfl⟩

/-- The Euclidean integral lattice of `F` is exactly the image of `𝓞 F` under `meK`. -/
theorem sieg2PhiImg_mem_integerLattice_iff (x : KE F) :
    x ∈ NumberField.mixedEmbedding.euclidean.integerLattice F ↔
      ∃ c : 𝓞 F, meK (c : F) = x := by
  rw [NumberField.mixedEmbedding.euclidean.integerLattice, ZLattice.comap]
  constructor
  · intro hx
    simp only [Submodule.mem_comap, NumberField.mixedEmbedding.integerLattice,
      LinearMap.mem_range] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, ?_⟩
    rw [meK]
    rw [show NumberField.mixedEmbedding F (algebraMap (𝓞 F) F c) =
      NumberField.mixedEmbedding.euclidean.toMixed F x from hc]
    simp
  · rintro ⟨c, hc⟩
    simp only [Submodule.mem_comap, NumberField.mixedEmbedding.integerLattice,
      LinearMap.mem_range]
    refine ⟨c, ?_⟩
    rw [← hc]
    simp [meK]

/-! ## The scaling computation -/

/-- If every entry `a i j` of `a` has `m * a i j` integral, then for `y` in the integral
lattice `PLat F N` the point `m • (Phi a y)` again lies in the integral lattice `PLat F M`. -/
theorem sieg2PhiImg_smul_Phi_mem_PLat {M N : ℕ} (a : Fin M → Fin N → F) {m : ℤ}
    (hm : ∀ i j, ∃ c : 𝓞 F, (c : F) = (m : F) * a i j)
    {y : Fin N → KE F} (hy : y ∈ PLat F N) :
    m • (Phi a y) ∈ PLat F M := by
  rw [mem_PLat] at hy ⊢
  intro i
  rw [Pi.smul_apply, Phi_apply, Finset.smul_sum]
  choose c hc using fun j => hm i j
  choose β hβ using fun j => (sieg2PhiImg_mem_integerLattice_iff (y j)).mp (hy j)
  have hterm : ∀ j, m • mulK (a i j) (y j) = meK (((c j * β j : 𝓞 F)) : F) := by
    intro j
    rw [← hβ j, sieg2PhiImg_mulK_meK, ← sieg2PhiImg_meK_zsmul]
    congr 1
    calc m • (a i j * ((β j : 𝓞 F) : F))
        = (m : F) * (a i j * ((β j : 𝓞 F) : F)) := zsmul_eq_mul _ _
      _ = ((m : F) * a i j) * ((β j : 𝓞 F) : F) := by ring
      _ = (c j : F) * ((β j : 𝓞 F) : F) := by rw [hc j]
      _ = ((c j * β j : 𝓞 F) : F) := by push_cast; ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  rw [← sieg2PhiImg_meK_sum_univ (fun j => (((c j * β j : 𝓞 F)) : F))]
  have hsum : (∑ j, (((c j * β j : 𝓞 F)) : F)) = ((∑ j, c j * β j : 𝓞 F) : F) :=
    (map_sum (algebraMap (𝓞 F) F) (fun j => c j * β j) Finset.univ).symm
  rw [hsum]
  exact sieg2PhiImg_meK_coe_mem_integerLattice _

/-! ## The main result -/

theorem sieg2_Phi_img_discrete {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) :
    DiscreteTopology ↥(Submodule.map ((Phi a).restrictScalars ℤ) (PLat F N)) := by
  classical
  -- A common (nonzero) integer denominator `mm` for all entries of `a`.
  let e := finProdFinEquiv (m := M) (n := N)
  obtain ⟨mm, hmm_ne, z, hz⟩ := exists_int_mul_mem_ringOfIntegers (F := F)
    (fun p : Fin (M * N) => a (e.symm p).1 (e.symm p).2)
  have hm : ∀ i j, ∃ c : 𝓞 F, (c : F) = (mm : F) * a i j := by
    intro i j
    refine ⟨z (e (i, j)), ?_⟩
    have := hz (e (i, j))
    simpa [e, Equiv.symm_apply_apply] using this
  haveI hPLatM : DiscreteTopology ↥(PLat F M) := sieg2PhiImg_PLat_discrete F M
  set S := Submodule.map ((Phi a).restrictScalars ℤ) (PLat F N) with hS
  -- Scaling by `mm` maps the image lattice into the discrete lattice `PLat F M`.
  have hmem : ∀ x : ↥S, mm • ((x : Fin M → KE F)) ∈ PLat F M := by
    intro x
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp x.2
    rw [← hxy]
    simpa only [LinearMap.restrictScalars_apply] using sieg2PhiImg_smul_Phi_mem_PLat a hm hy
  have hfcont : Continuous
      (fun x : ↥S => (⟨mm • ((x : Fin M → KE F)), hmem x⟩ : ↥(PLat F M))) := by
    apply Continuous.subtype_mk
    have hcont : Continuous (fun x : ↥S => (mm : ℝ) • ((x : Fin M → KE F))) :=
      continuous_subtype_val.const_smul (mm : ℝ)
    simpa only [Int.cast_smul_eq_zsmul ℝ mm] using hcont
  have hfinj : Function.Injective
      (fun x : ↥S => (⟨mm • ((x : Fin M → KE F)), hmem x⟩ : ↥(PLat F M))) := by
    intro x y hxy
    apply Subtype.ext
    have h2' : (mm : ℝ) • ((x : Fin M → KE F)) = (mm : ℝ) • ((y : Fin M → KE F)) := by
      have hh := congrArg Subtype.val hxy
      simpa only [Int.cast_smul_eq_zsmul ℝ mm] using hh
    have hmR : (mm : ℝ) ≠ 0 := by exact_mod_cast hmm_ne
    have h3 : ((x : Fin M → KE F)) = ((y : Fin M → KE F)) := by
      have := congrArg (fun w : Fin M → KE F => (mm : ℝ)⁻¹ • w) h2'
      simpa [smul_smul, inv_mul_cancel₀ hmR] using this
    exact h3
  exact DiscreteTopology.of_continuous_injective hfcont hfinj

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.kcb_lattice_instances -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000

namespace Work.BW

open NumberField
open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-! ## The integral lattice `intLatE F N` -/

/-- `intLatE F N` is discrete (it is the `ℤ`-span of an `ℝ`-basis). -/
theorem kcb_intLatE_discrete (N : ℕ) : DiscreteTopology ↥(intLatE F N) :=
  Work.BW.TV.discreteTopology_intLatE (F := F) N

/-- `intLatE F N` spans the coordinate model over `ℝ`. -/
theorem kcb_intLatE_span_top (N : ℕ) :
    Submodule.span ℝ (intLatE F N : Set (kcbE F N)) = ⊤ := by
  obtain ⟨b, hb⟩ := sieg2_intLatE_basis (F := F) N
  rw [← hb]
  exact ZSpan.span_top b

/-! ## Dimensions -/

/-- `Module.finrank ℝ (kcbE F N) = N · [F : ℚ]`. -/
theorem kcbE_finrank (N : ℕ) : Module.finrank ℝ (kcbE F N) = N * Module.finrank ℚ F := by
  rw [LinearEquiv.finrank_eq (kcbEquiv F N), Module.finrank_pi_fintype]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NumberField.mixedEmbedding.euclidean.finrank]
  simp

/-- `Module.finrank ℝ (ker (PhiE a)) = (N - M) · [F : ℚ]` for `F`-linearly independent rows. -/
theorem ker_PhiE_finrank {M N : ℕ} (a : Fin M → Fin N → F) (hli : LinearIndependent F a) :
    Module.finrank ℝ ↥(LinearMap.ker (PhiE a)) = Module.finrank ℚ F * (N - M) := by
  have hsurj := sieg2_PhiE_surjective (F := F) a hli
  have h := LinearMap.finrank_range_add_finrank_ker (PhiE a)
  rw [LinearMap.range_eq_top.mpr hsurj] at h
  rw [LinearEquiv.finrank_eq (Submodule.topEquiv (R := ℝ) (M := kcbE F M)), kcbE_finrank,
    kcbE_finrank] at h
  have hd : Module.finrank ℝ ↥(LinearMap.ker (PhiE a))
      = N * Module.finrank ℚ F - M * Module.finrank ℚ F := by
    rw [← h]
    omega
  rw [hd, ← Nat.sub_mul, mul_comm]

/-! ## The kernel lattice in the mixed coordinates -/

/-- The mixed coordinates of `toEMap F N z` are `z`. -/
theorem kcb_ofLp_toEMap {N : ℕ} (z : CoordSpace F N) :
    (fun j q => (Work.BW.TV.toEMap F N z).ofLp (j, q)) = z :=
  Work.BW.TV.ofLpMap_toEMap (F := F) N z

/-- `toEMap` carries the kernel lattice onto the kernel lattice of the coordinate model. -/
theorem map_toEMap_kerLattice {M N : ℕ} (a : Fin M → Fin N → F) :
    Submodule.map (Work.BW.TV.toEMap F N) (kerLattice (F := F) a) = kerLatE a := by
  refine Submodule.ext (fun y => ?_)
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine (Work.BW.TV.mem_kerLatE_iff (F := F) a (Work.BW.TV.toEMap F N z)).mpr ?_
    rwa [kcb_ofLp_toEMap]
  · intro hy
    refine ⟨Work.BW.TV.ofLpMap F N y, ?_, Work.BW.TV.toEMap_ofLpMap F N y⟩
    exact (Work.BW.TV.mem_kerLatE_iff (F := F) a y).mp hy

/-- The kernel lattice `kerLatE a` has a `ℤ`-basis of cardinality `(N - M) · [F : ℚ]`. -/
theorem exists_zbasis_kerLatE {M N : ℕ} (hMN : M < N) (a : Fin M → Fin N → F)
    (hind : LinearIndependent F a) :
    ∃ w : Fin (Module.finrank ℚ F * (N - M)) → kcbE F N,
      LinearIndependent ℤ w ∧ Submodule.span ℤ (Set.range w) = kerLatE a := by
  obtain ⟨v, hvli, hvspan⟩ := exists_zbasis_kerLattice (F := F) hMN a hind
  have hinj : Function.Injective (Work.BW.TV.toEMap F N : CoordSpace F N → kcbE F N) := by
    intro x y h
    have h' := congrArg (Work.BW.TV.ofLpMap F N) h
    rwa [Work.BW.TV.ofLpMap_toEMap, Work.BW.TV.ofLpMap_toEMap] at h'
  refine ⟨fun i => Work.BW.TV.toEMap F N (v i), ?_, ?_⟩
  · exact hvli.map' (Work.BW.TV.toEMap F N) (LinearMap.ker_eq_bot.mpr hinj)
  · have hrange : Set.range (fun i => Work.BW.TV.toEMap F N (v i))
        = (Work.BW.TV.toEMap F N) '' Set.range v := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨v i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    rw [hrange, ← Submodule.map_span, hvspan, map_toEMap_kerLattice]

/-! ## Discreteness of the kernel lattices -/

/-- The kernel lattice `kerLatE a` is discrete (it is contained in `intLatE F N`). -/
theorem kcb_kerLatE_discrete {M N : ℕ} (a : Fin M → Fin N → F) :
    DiscreteTopology ↥(kerLatE (F := F) a) := by
  haveI := kcb_intLatE_discrete (F := F) N
  have hsub : ∀ x ∈ kerLatE (F := F) a, x ∈ intLatE F N := fun x hx =>
    (Submodule.mem_inf.mp hx).1
  let g : ↥(kerLatE (F := F) a) → kcbE F N := fun x => x.1
  have hgm : ∀ x, g x ∈ intLatE F N := fun x => hsub _ x.2
  have hgc : Continuous g := continuous_subtype_val
  refine DiscreteTopology.of_continuous_injective
    (show Continuous (fun x : ↥(kerLatE (F := F) a) =>
      (⟨g x, hgm x⟩ : ↥(intLatE F N))) from Continuous.subtype_mk hgc hgm) ?_
  intro x y h
  have h1 : (x : kcbE F N) = (y : kcbE F N) :=
    congrArg (fun z : ↥(intLatE F N) => (z : kcbE F N)) h
  exact Subtype.ext h1

/-- Membership in the kernel lattice, viewed inside the kernel of `PhiE a`. -/
theorem kcb_mem_kerLatK_iff {M N : ℕ} (a : Fin M → Fin N → F)
    (x : ↥(LinearMap.ker (PhiE a))) :
    x ∈ kerLatK (F := F) a ↔ ((x : ↥(LinearMap.ker (PhiE a))) : kcbE F N) ∈ kerLatE a := by
  rw [kerLatK, Submodule.mem_comap]
  rfl

/-- The kernel lattice, viewed inside the kernel of `PhiE a`, is discrete. -/
theorem kcb_kerLatK_discrete {M N : ℕ} (a : Fin M → Fin N → F) :
    DiscreteTopology ↥(kerLatK (F := F) a) := by
  haveI := kcb_kerLatE_discrete (F := F) a
  let g : ↥(kerLatK (F := F) a) → kcbE F N := fun x => x.1.1
  have hgm : ∀ x, g x ∈ kerLatE (F := F) a := fun x =>
    (kcb_mem_kerLatK_iff (F := F) a x.1).mp x.2
  have hgc : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  refine DiscreteTopology.of_continuous_injective
    (show Continuous (fun x : ↥(kerLatK (F := F) a) =>
      (⟨g x, hgm x⟩ : ↥(kerLatE (F := F) a))) from Continuous.subtype_mk hgc hgm) ?_
  intro x y h
  have h1 : g x = g y := congrArg (fun z : ↥(kerLatE (F := F) a) => (z : kcbE F N)) h
  have h2 : (x.1 : ↥(LinearMap.ker (PhiE a))) = y.1 := Subtype.ext h1
  exact Subtype.ext h2

/-! ## The kernel lattice spans the kernel -/

/-- A point of `kerLatE a` lies in the kernel of `PhiE a`. -/
theorem kcb_kerLatE_le_ker {M N : ℕ} (a : Fin M → Fin N → F) :
    ∀ y ∈ kerLatE (F := F) a, y ∈ LinearMap.ker (PhiE a) := fun y hy =>
  (Submodule.restrictScalars_mem ℤ (LinearMap.ker (PhiE a)) y).mp
    (Submodule.mem_inf.mp hy).2

/-- The kernel lattice `kerLatE a` spans `ker (PhiE a)` over `ℝ`. -/
theorem span_kerLatE_eq_ker {M N : ℕ} (hMN : M < N) (a : Fin M → Fin N → F)
    (hind : LinearIndependent F a) :
    Submodule.span ℝ (kerLatE a : Set (kcbE F N)) = LinearMap.ker (PhiE a) := by
  obtain ⟨w, hwli, hspanw⟩ := exists_zbasis_kerLatE (F := F) hMN a hind
  have hdisc : DiscreteTopology ↥(Submodule.span ℤ (Set.range w)) := by
    rw [hspanw]; exact kcb_kerLatE_discrete (F := F) a
  have hZ : Set.finrank ℤ (Set.range w) = Module.finrank ℚ F * (N - M) := by
    rw [show Set.finrank ℤ (Set.range w) = Module.finrank ℤ ↥(Submodule.span ℤ (Set.range w))
        from rfl, finrank_span_eq_card hwli, Fintype.card_fin]
  have hR : Set.finrank ℝ (Set.range w) = Module.finrank ℚ F * (N - M) :=
    (Real.finrank_eq_int_finrank_of_discrete (s := Set.range w) hdisc).trans hZ
  have hwmem : ∀ i, w i ∈ kerLatE (F := F) a := fun i => by
    rw [← hspanw]; exact Submodule.subset_span ⟨i, rfl⟩
  have hle : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker (PhiE a) := by
    rw [Submodule.span_le]
    rintro y ⟨i, rfl⟩
    exact kcb_kerLatE_le_ker (F := F) a _ (hwmem i)
  have heq : Submodule.span ℝ (Set.range w) = LinearMap.ker (PhiE a) := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [show Module.finrank ℝ ↥(Submodule.span ℝ (Set.range w)) = Set.finrank ℝ (Set.range w)
        from rfl, hR, ker_PhiE_finrank (F := F) a hind]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro y hy
    exact kcb_kerLatE_le_ker (F := F) a y hy
  · rw [← heq]
    exact Submodule.span_mono (by rintro y ⟨i, rfl⟩; exact hwmem i)

/-- The kernel lattice, viewed inside the kernel of `PhiE a`, spans it over `ℝ`. -/
theorem kcb_span_kerLatK_top {M N : ℕ} (hMN : M < N) (a : Fin M → Fin N → F)
    (hind : LinearIndependent F a) :
    Submodule.span ℝ (kerLatK (F := F) a :
      Set ↥(LinearMap.ker (PhiE a))) = ⊤ := by
  have himg : (Submodule.subtype (LinearMap.ker (PhiE a))) ''
      (kerLatK (F := F) a : Set ↥(LinearMap.ker (PhiE a))) =
      (kerLatE a : Set (kcbE F N)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (kcb_mem_kerLatK_iff (F := F) a x).mp hx
    · intro hy
      refine ⟨⟨y, kcb_kerLatE_le_ker (F := F) a y hy⟩, ?_, rfl⟩
      exact (kcb_mem_kerLatK_iff (F := F) a
        ⟨y, kcb_kerLatE_le_ker (F := F) a y hy⟩).mpr hy
  have h := span_kerLatE_eq_ker (F := F) hMN a hind
  rw [← himg, ← Submodule.map_span] at h
  have h' : Submodule.map (Submodule.subtype (LinearMap.ker (PhiE a)))
      (Submodule.span ℝ (kerLatK (F := F) a : Set ↥(LinearMap.ker (PhiE a)))) =
      Submodule.map (Submodule.subtype (LinearMap.ker (PhiE a))) ⊤ := by
    rw [h, Submodule.map_subtype_top]
  exact Submodule.map_injective_of_injective
    (f := Submodule.subtype (LinearMap.ker (PhiE a))) (fun x y hxy => Subtype.ext hxy) h'

/-! ## The image lattice `imgLatE a` -/

/-- The coordinate equivalence `kcbEquiv F M` carries `imgLatE a` onto the image of the product
integral lattice `PLat F N` under the mixed model `Phi a`. -/
theorem kcb_imgLat_map_eq {M N : ℕ} (a : Fin M → Fin N → F) :
    Submodule.map ((kcbEquiv F M).toLinearMap.restrictScalars ℤ) (imgLatE (F := F) a) =
      Submodule.map ((Phi a).restrictScalars ℤ) (PLat F N) := by
  refine Submodule.ext (fun y => ?_)
  rw [Submodule.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [imgLatE] at hx
    obtain ⟨x', hx', hxy'⟩ := Submodule.mem_map.mp hx
    have hxy'' : (PhiE (F := F) a) x' = x := hxy'
    refine ⟨(kcbEquiv F N) x', ?_, ?_⟩
    · have hmem : (kcbEquiv F N) x' ∈ ⇑(kcbEquiv F N) '' (intLatE F N : Set (kcbE F N)) :=
        ⟨x', hx', rfl⟩
      rw [sic_kcbEquiv_intLatE] at hmem
      exact hmem
    · have h1 : (Phi a) ((kcbEquiv F N) x') = (kcbEquiv F M) x := by
        rw [← sic_kcbEquiv_PhiE (F := F) a x', hxy'']
      change (Phi a) ((kcbEquiv F N) x') = (kcbEquiv F M) x
      exact h1
  · rintro ⟨z, hz, rfl⟩
    have hz' : z ∈ ⇑(kcbEquiv F N) '' (intLatE F N : Set (kcbE F N)) := by
      rw [sic_kcbEquiv_intLatE]; exact hz
    obtain ⟨x', hx', rfl⟩ := hz'
    refine ⟨(PhiE a) x', ?_, ?_⟩
    · rw [imgLatE]; exact Submodule.mem_map.mpr ⟨x', hx', rfl⟩
    · change (kcbEquiv F M) ((PhiE a) x') = (Phi a) ((kcbEquiv F N) x')
      exact sic_kcbEquiv_PhiE (F := F) a x'

/-- The image lattice `imgLatE a` is discrete. -/
theorem kcb_imgLatE_discrete {M N : ℕ} (a : Fin M → Fin N → F) :
    DiscreteTopology ↥(imgLatE (F := F) a) := by
  set fM := (kcbEquiv F M).toLinearMap.restrictScalars ℤ with hfMdef
  haveI : DiscreteTopology ↥(Submodule.map fM (imgLatE (F := F) a)) := by
    rw [kcb_imgLat_map_eq (F := F) a]; exact sieg2_Phi_img_discrete (F := F) a
  have hcomap : ZLattice.comap ℝ (Submodule.map fM (imgLatE (F := F) a))
      (kcbEquiv F M).toLinearMap = imgLatE (F := F) a := by
    refine Submodule.ext (fun y => ?_)
    change y ∈ (Submodule.map fM (imgLatE (F := F) a)).comap
      ((kcbEquiv F M).toLinearMap.restrictScalars ℤ) ↔ y ∈ imgLatE (F := F) a
    rw [Submodule.mem_comap]
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
      rw [hfMdef, LinearMap.restrictScalars_apply] at hxy
      exact (kcbEquiv F M).injective hxy ▸ hx
    · intro hy
      exact Submodule.mem_map.mpr ⟨y, hy, rfl⟩
  have hd := ZLattice.comap_discreteTopology ℝ (Submodule.map fM (imgLatE (F := F) a))
    (e := (kcbEquiv F M).toLinearMap)
    (kcbEquiv F M).toLinearMap.continuous_of_finiteDimensional
    (fun x y h => (kcbEquiv F M).injective h)
  rwa [hcomap] at hd

/-- The image lattice `imgLatE a` spans the coordinate model `kcbE F M` over `ℝ`. -/
theorem kcb_span_imgLatE_top {M N : ℕ} (a : Fin M → Fin N → F)
    (hli : LinearIndependent F a) :
    Submodule.span ℝ (imgLatE (F := F) a : Set (kcbE F M)) = ⊤ := by
  have hsurj := sieg2_PhiE_surjective (F := F) a hli
  have himg : (imgLatE (F := F) a : Set (kcbE F M)) =
      (PhiE a) '' (intLatE F N : Set (kcbE F N)) := by
    rw [imgLatE, Submodule.map_coe]
    rfl
  rw [himg, ← Submodule.map_span, kcb_intLatE_span_top (F := F) N, Submodule.map_top,
    LinearMap.range_eq_top.mpr hsurj]

/-! ## The statement -/

theorem kcb_lattice_instances {F : Type*} [Field F] [NumberField F] {M N : ℕ} (hMN : M < N)
    (a : Fin M → Fin N → F) (hli : LinearIndependent F a) :
    DiscreteTopology ↥(Work.BW.intLatE F N) ∧
    Submodule.span ℝ (Work.BW.intLatE F N :
      Set (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F))) = ⊤ ∧
    DiscreteTopology ↥(Work.BW.kerLatK (F := F) a) ∧
    Submodule.span ℝ (Work.BW.kerLatK (F := F) a :
      Set ↥(LinearMap.ker (Work.BW.PhiE (F := F) a))) = ⊤ ∧
    DiscreteTopology ↥(Work.BW.imgLatE (F := F) a) ∧
    Submodule.span ℝ (Work.BW.imgLatE (F := F) a :
      Set (EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))) = ⊤ := by
  exact ⟨kcb_intLatE_discrete (F := F) N, kcb_intLatE_span_top (F := F) N,
    kcb_kerLatK_discrete (F := F) a, kcb_span_kerLatK_top (F := F) hMN a hli,
    kcb_imgLatE_discrete (F := F) a, kcb_span_imgLatE_top (F := F) a hli⟩

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_kernel_isometry -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The kernel of `PhiE a` is isometric to `ℝ^{d·(N-M)}`

For a number field `F` of degree `d = [F : ℚ]`, `M < N`, and `F`-linearly independent rows
`a : Fin M → Fin N → F`, the `ℝ`-linear map

`PhiE a : ℝ^{d·N} → ℝ^{d·M}`

(multiplication by the `M × N` matrix of mixed images of the `a i j`, expressed in the
orthonormal coordinates of the mixed space) is surjective, so its kernel is a real inner product
space of dimension `d·N − d·M = d·(N − M)`.  Every finite-dimensional real inner product space of
dimension `k` is isometric to `EuclideanSpace ℝ (Fin k)`, hence the kernel of `PhiE a` is
isometric to `EuclideanSpace ℝ (Fin (d·(N − M)))`.

The file is self-contained: it only needs the vocabulary of `sieg2KernelDefs` (`KE`, `meK`,
`mulK`, `Phi`, `PhiMat`, `PhiE`), and it re-derives the few auxiliary facts it needs (the
coordinate equivalence `psiAssemble` between `(KE F)^N` and the orthonormal coordinates
`ℝ^{N × index F}`, and the algebra of `mulK`), so that it does not depend on a module that other
members of the team are still editing.

The proof has the following shape.
* `siegKernel_card_index` : `|index F| = [F : ℚ]`.
* `siegKernel_Phi_surjective` : `Phi a` is surjective when the rows are `F`-independent.  Row rank
  `M` over `F` gives a right inverse `b` of the matrix (`siegKernel_exists_rightInverse`), and the
  same formula, read in the mixed space, is a right inverse of `Phi a`.
* `siegKernel_psiAssemble_mulVec` : the matrix model `PhiMat a` and the mixed-space model `Phi a`
  agree under the coordinate equivalence, because `PhiMat a` *is* the matrix of `Phi a` in the
  orthonormal basis.
* `siegKernel_PhiE_surjective` : surjectivity of `PhiE a`, transferred from `Phi a`.
* `siegKernel_finrank_ker` : rank–nullity, using `finrank ℝ (ℝ^{d·N}) = d·N`; and
  `siegKernel_kernel_isometry` : the standard orthonormal-basis isometry onto
  `EuclideanSpace ℝ (Fin k)`.
-/

set_option linter.unusedVariables false

open NumberField
open scoped Classical

namespace Work.BW

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-! ## The coordinate equivalence `(KE F)^N ≅ ℝ^{N × index F}` -/

/-- Assemble coordinates `(j, c) ↦ ℝ` into a tuple of `N` vectors of the Euclidean mixed space,
expanding in the orthonormal basis `mixedEmbedding.euclidean.stdOrthonormalBasis F`. -/
def siegKernel_psiAssemble (N : ℕ) :
    (Fin N × NumberField.mixedEmbedding.index F → ℝ) →ₗ[ℝ] (Fin N → KE F) where
  toFun x := fun j =>
    ∑ c, x (j, c) • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

/-- The coordinates of a tuple of mixed-space vectors in the orthonormal basis. -/
def siegKernel_psiAssembleInv (N : ℕ) :
    (Fin N → KE F) →ₗ[ℝ] (Fin N × NumberField.mixedEmbedding.index F → ℝ) where
  toFun y := fun p =>
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr (y p.1) p.2
  map_add' y z := by
    ext p
    simp only [Pi.add_apply, map_add, WithLp.ofLp_add]
  map_smul' r y := by
    ext p
    simp only [Pi.smul_apply, map_smul, WithLp.ofLp_smul, RingHom.id_apply]

@[simp]
theorem siegKernel_psiAssemble_apply (N : ℕ)
    (x : Fin N × NumberField.mixedEmbedding.index F → ℝ) (j : Fin N) :
    siegKernel_psiAssemble (F := F) N x j =
      ∑ c, x (j, c) • NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c := rfl

@[simp]
theorem siegKernel_psiAssembleInv_apply (N : ℕ) (y : Fin N → KE F)
    (p : Fin N × NumberField.mixedEmbedding.index F) :
    siegKernel_psiAssembleInv (F := F) N y p =
      (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).repr (y p.1) p.2 := rfl

theorem siegKernel_psiAssembleInv_psiAssemble (N : ℕ)
    (x : Fin N × NumberField.mixedEmbedding.index F → ℝ) :
    siegKernel_psiAssembleInv (F := F) N (siegKernel_psiAssemble (F := F) N x) = x := by
  ext p
  simp only [siegKernel_psiAssemble_apply, siegKernel_psiAssembleInv_apply, map_sum, map_smul,
    WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_smul, OrthonormalBasis.repr_self,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem siegKernel_psiAssemble_psiAssembleInv (N : ℕ) (y : Fin N → KE F) :
    siegKernel_psiAssemble (F := F) N (siegKernel_psiAssembleInv (F := F) N y) = y := by
  ext j
  simp only [siegKernel_psiAssemble_apply, siegKernel_psiAssembleInv_apply]
  exact OrthonormalBasis.sum_repr
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F) (y j)

theorem siegKernel_psiAssemble_injective (N : ℕ) :
    Function.Injective (siegKernel_psiAssemble (F := F) N) := by
  intro x y h
  have h' := congrArg (siegKernel_psiAssembleInv (F := F) N) h
  rwa [siegKernel_psiAssembleInv_psiAssemble, siegKernel_psiAssembleInv_psiAssemble] at h'

theorem siegKernel_psiAssemble_single (N : ℕ)
    (q : Fin N × NumberField.mixedEmbedding.index F) :
    siegKernel_psiAssemble (F := F) N (Pi.single q 1) =
      Pi.single q.1 (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F q.2) := by
  ext j
  rw [siegKernel_psiAssemble_apply]
  by_cases h : j = q.1
  · subst h
    rw [Finset.sum_eq_single q.2]
    · simp
    · intro c _ hc
      rw [Pi.single_eq_of_ne (show (q.1, c) ≠ (q.1, q.2) from fun hh => hc (Prod.mk.inj hh).2)]
      simp
    · intro hh; exact absurd (Finset.mem_univ q.2) hh
  · rw [Pi.single_eq_of_ne h]
    exact Finset.sum_eq_zero (fun c _ => by
      rw [Pi.single_eq_of_ne (show (j, c) ≠ q from fun hh => h (Prod.mk.inj hh).1)]
      simp)

/-! ## The algebra of `mulK` -/

theorem siegKernel_mulK_add (x y : F) : mulK (x + y) = mulK x + mulK y := by
  ext z
  simp only [LinearMap.add_apply, mulK_apply, map_add, add_mul]

theorem siegKernel_mulK_mul (x y : F) : mulK (x * y) = (mulK x).comp (mulK y) := by
  ext z
  simp [mulK]

theorem siegKernel_mulK_zero : mulK (0 : F) = 0 := by
  ext z
  simp [mulK]

theorem siegKernel_mulK_sum {ι : Type*} (s : Finset ι) (f : ι → F) (y : KE F) :
    mulK (∑ i ∈ s, f i) y = ∑ i ∈ s, mulK (f i) y := by
  classical
  induction s using Finset.induction with
  | empty => simp [siegKernel_mulK_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, siegKernel_mulK_add, LinearMap.add_apply, ih]

/-! ## The matrix of `Phi a` in the orthonormal basis -/

theorem siegKernel_Phi_single {M N : ℕ} (a : Fin M → Fin N → F) (j : Fin N) (v : KE F)
    (i : Fin M) :
    Phi a (Pi.single j v) i = mulK (a i j) v := by
  rw [Phi_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem siegKernel_PhiMat_apply_coe {M N : ℕ} (a : Fin M → Fin N → F) (i : Fin M)
    (c : NumberField.mixedEmbedding.index F) (j : Fin N)
    (c' : NumberField.mixedEmbedding.index F) :
    PhiMat a (i, c) (j, c') =
      inner ℝ (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c)
        (mulK (a i j) (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c')) := by
  simp only [PhiMat, Phi_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ j) h

/-! ## The matrix model agrees with the mixed-space model -/

theorem siegKernel_psiAssemble_mulVec_lin {M N : ℕ} (a : Fin M → Fin N → F) :
    (siegKernel_psiAssemble (F := F) M).comp (Matrix.mulVecLin (PhiMat a)) =
      (Phi (F := F) a).comp (siegKernel_psiAssemble (F := F) N) := by
  refine Module.Basis.ext (Pi.basisFun ℝ (Fin N × NumberField.mixedEmbedding.index F)) fun q => ?_
  obtain ⟨j, c'⟩ := q
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Pi.basisFun_apply,
    Matrix.mulVec_single_one, siegKernel_psiAssemble_single]
  ext i
  rw [siegKernel_Phi_single, siegKernel_psiAssemble_apply]
  simp only [Matrix.col_apply, siegKernel_PhiMat_apply_coe]
  exact OrthonormalBasis.sum_repr'
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F)
    (mulK (a i j) (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F c'))

theorem siegKernel_psiAssemble_mulVec {M N : ℕ} (a : Fin M → Fin N → F)
    (x : Fin N × NumberField.mixedEmbedding.index F → ℝ) :
    siegKernel_psiAssemble (F := F) M ((PhiMat a).mulVec x)
      = Phi (F := F) a (siegKernel_psiAssemble (F := F) N x) := by
  have h := LinearMap.congr_fun (siegKernel_psiAssemble_mulVec_lin (F := F) a) x
  simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply] using h

/-! ## Surjectivity of `Phi a` -/

/-- If the rows of `a` are `F`-linearly independent then there are coefficients `b` with
`∑ j, a i j * b j i' = δ_{i i'}`. -/
theorem siegKernel_exists_rightInverse {M N : ℕ} (a : Fin M → Fin N → F)
    (hli : LinearIndependent F a) :
    ∃ b : Fin N → Fin M → F, ∀ i i', ∑ j, a i j * b j i' = if i = i' then 1 else 0 := by
  classical
  have hrow : LinearIndependent F (Matrix.of a).row := hli
  have hrank : (Matrix.of a).rank = M := by
    rw [LinearIndependent.rank_matrix hrow, Fintype.card_fin]
  have hfin : Module.finrank F (LinearMap.range (Matrix.of a).mulVecLin) = M := by
    rw [← Matrix.rank, hrank]
  have htop : LinearMap.range (Matrix.of a).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hfin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.of a).mulVecLin htop
  have hS' : ∀ v, (Matrix.of a).mulVecLin (S v) = v := fun v => by
    have h := LinearMap.congr_fun hS v
    simpa using h
  refine ⟨fun j i' => S (Pi.single i' (1 : F)) j, fun i i' => ?_⟩
  have h := congrFun (hS' (Pi.single i' (1 : F))) i
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct] at h
  simpa [Matrix.row, Pi.single_apply] using h

/-- If the rows of `a` are `F`-linearly independent then `Phi a` is surjective. -/
theorem siegKernel_Phi_surjective {M N : ℕ} (a : Fin M → Fin N → F)
    (hli : LinearIndependent F a) :
    Function.Surjective (Phi (F := F) a) := by
  classical
  obtain ⟨b, hb⟩ := siegKernel_exists_rightInverse (F := F) a hli
  let Φinv : (Fin M → KE F) →ₗ[ℝ] (Fin N → KE F) :=
    { toFun := fun v j => ∑ i', mulK (b j i') (v i')
      map_add' := by
        intro v w
        ext j
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        ext j
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  refine fun v => ⟨Φinv v, ?_⟩
  ext i
  rw [Phi_apply]
  show (∑ j, mulK (a i j) (Φinv v j)) = v i
  have hΦ : ∀ j, Φinv v j = ∑ i', mulK (b j i') (v i') := fun j => rfl
  calc ∑ j, mulK (a i j) (Φinv v j)
      = ∑ j, ∑ i', mulK (a i j) (mulK (b j i') (v i')) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hΦ j, map_sum]
    _ = ∑ j, ∑ i', mulK (a i j * b j i') (v i') := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => ?_
        rw [siegKernel_mulK_mul]
        rfl
    _ = ∑ i', ∑ j, mulK (a i j * b j i') (v i') := Finset.sum_comm
    _ = ∑ i', mulK (∑ j, a i j * b j i') (v i') := by
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [siegKernel_mulK_sum]
    _ = ∑ i', mulK (if i = i' then 1 else 0) (v i') :=
        Finset.sum_congr rfl fun i' _ => by rw [hb i i']
    _ = mulK (1 : F) (v i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          have hij : ¬ (i = j) := fun h => hj h.symm
          simp [hij, siegKernel_mulK_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
    _ = v i := by rw [mulK_one]; rfl

/-! ## Dimension of the coordinate spaces -/

theorem siegKernel_card_index (F : Type*) [Field F] [NumberField F] :
    Fintype.card (NumberField.mixedEmbedding.index F) = Module.finrank ℚ F := by
  have h1 := Module.finrank_eq_card_basis
    (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis F).toBasis
  exact h1.symm.trans (NumberField.mixedEmbedding.euclidean.finrank F)

theorem siegKernel_finrank_eucl (F : Type*) [Field F] [NumberField F] (N : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F))
      = Module.finrank ℚ F * N := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, siegKernel_card_index]
  ring

/-! ## Surjectivity of `PhiE a`, the dimension of its kernel, and the isometry -/

theorem siegKernel_PhiE_surjective {M N : ℕ} (a : Fin M → Fin N → F)
    (hli : LinearIndependent F a) : Function.Surjective (PhiE a) := by
  intro x
  obtain ⟨y, hy⟩ :=
    siegKernel_Phi_surjective (F := F) a hli (siegKernel_psiAssemble (F := F) M x.ofLp)
  refine ⟨WithLp.toLp 2 (siegKernel_psiAssembleInv (F := F) N y), ?_⟩
  have h1 : (PhiE a (WithLp.toLp 2 (siegKernel_psiAssembleInv (F := F) N y))).ofLp
      = (PhiMat a).mulVec (siegKernel_psiAssembleInv (F := F) N y) := by
    rw [PhiE, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  have h2 : siegKernel_psiAssemble (F := F) M
        ((PhiMat a).mulVec (siegKernel_psiAssembleInv (F := F) N y))
      = siegKernel_psiAssemble (F := F) M x.ofLp := by
    rw [siegKernel_psiAssemble_mulVec, siegKernel_psiAssemble_psiAssembleInv]
    exact hy
  have h3 : (PhiMat a).mulVec (siegKernel_psiAssembleInv (F := F) N y) = x.ofLp :=
    siegKernel_psiAssemble_injective (F := F) M h2
  exact (WithLp.equiv 2 (Fin M × NumberField.mixedEmbedding.index F → ℝ)).injective
    (h1.trans h3)

theorem siegKernel_finrank_ker {M N : ℕ} (a : Fin M → Fin N → F)
    (hsurj : Function.Surjective (PhiE a)) :
    Module.finrank ℝ ↥(LinearMap.ker (PhiE a :
      EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)))
      = Module.finrank ℚ F * (N - M) := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))
  rw [LinearMap.range_eq_top.mpr hsurj] at h
  rw [finrank_top, siegKernel_finrank_eucl F N, siegKernel_finrank_eucl F M] at h
  have hexp : Module.finrank ℚ F * (N - M)
      = Module.finrank ℚ F * N - Module.finrank ℚ F * M := Nat.mul_sub_left_distrib _ _ _
  rw [hexp]
  omega

theorem siegKernel_kernel_isometry {M N : ℕ} (a : Fin M → Fin N → F)
    (hsurj : Function.Surjective (PhiE a)) :
    Nonempty (EuclideanSpace ℝ (Fin (Module.finrank ℚ F * (N - M))) ≃ᵢ
      ↥(LinearMap.ker (PhiE a :
        EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)))) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) :=
    LinearMap.ker (PhiE a)
  have hdim : Module.finrank ℝ K = Module.finrank ℚ F * (N - M) :=
    siegKernel_finrank_ker (F := F) a hsurj
  exact ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim).symm).trans
    (stdOrthonormalBasis ℝ K).repr.symm |>.toIsometryEquiv⟩

end

end Work.BW

namespace Work.BW

theorem sieg2_kernel_isometry {F : Type*} [Field F] [NumberField F] {M N : ℕ} (hMN : M < N)
    (a : Fin M → Fin N → F) (hli : LinearIndependent F a) :
    Nonempty (EuclideanSpace ℝ (Fin (Module.finrank ℚ F * (N - M))) ≃ᵢ
      ↥(LinearMap.ker (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)))) :=
  siegKernel_kernel_isometry (F := F) a (siegKernel_PhiE_surjective (F := F) a hli)

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_kerLatE_family -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The integral kernel family of a `ℤ`-basis of the kernel lattice

`Work.BW.sieg2_kerLatE_family` turns a `ℤ`-basis `b` of the kernel lattice
`kerLatK a = (𝓞 F)^N ∩ ker (PhiE a)` into a family `v` of *integral kernel tuples*
`v i : (𝓞 F)^N` (rows killed by `a`) whose mixed coordinates `siegCoord (v i)` are literally the
vectors `kerLatEval a (b i)`:

* the existence of `v` is the surjectivity of the mixed-coordinate map
  `siegCoordE : (Fin N → 𝓞 F) → EuclideanSpace ℝ (Fin N × index F)` onto the integral lattice
  `intLatE F N` (`siegCoordE_surjective_intLatE`), applied to `kerLatEval a (b i) ∈ intLatE F N`;
* the kernel condition is transported from `PhiE a (kerLatEval a (b i)) = 0` through the
  coordinate bridges `psiAssemble_PhiE`, `psiAssemble_siegCoord` and `Phi_meK_sum`;
* `ℤ`-independence is transported from the basis `b` along the `ℤ`-linear map `TV.toEMap`
  (`linearIndependent_kerLatEval` and `LinearIndependent.of_comp`);
* the Gram determinant is unchanged because the mixed coordinate vectors are equal to the
  `kerLatEval a (b i)` themselves and `inner ℝ` agrees with `siegInner` on them
  (`inner_siegCoordE`).

All the bridges are proved in `Submission.Work.BW.sieg2_kerLatE_aux`.
-/

namespace Work.BW

theorem sieg2_kerLatE_family {F : Type*} [Field F] [NumberField F] {M N : ℕ} (hMN : M < N)
    (a : Fin M → Fin N → F) (hli : LinearIndependent F a)
    (b : Module.Basis (Fin (Module.finrank ℚ F * (N - M))) ℤ ↥(kerLatK (F := F) a)) :
    ∃ v : Fin (Module.finrank ℚ F * (N - M)) → (Fin N → NumberField.RingOfIntegers F),
      (∀ i n, ∑ m, a n m * (((v i m : NumberField.RingOfIntegers F)) : F) = 0) ∧
      LinearIndependent ℤ (fun i => Work.BW.siegCoord (v i)) ∧
      Work.BW.siegGramDet v =
        Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin (Module.finrank ℚ F * (N - M)) =>
          inner ℝ (kerLatEval (F := F) a (b i)) (kerLatEval (F := F) a (b j))))) := by
  classical
  -- Every `b i` lies in the kernel lattice, hence its ambient vector lies in `intLatE F N` and is
  -- killed by `PhiE a`.
  have hmem : ∀ i, kerLatEval (F := F) a (b i) ∈ intLatE F N := by
    intro i
    have h1 : kerLatEval (F := F) a (b i) ∈ kerLatE (F := F) a := by
      simpa [kerLatEval] using (Submodule.mem_comap).mp (b i).2
    have h2 : kerLatEval (F := F) a (b i) ∈
        intLatE F N ⊓ ((PhiE a).ker).restrictScalars ℤ := h1
    exact h2.1
  have hker : ∀ i, PhiE a (kerLatEval (F := F) a (b i)) = 0 := by
    intro i
    have h1 : kerLatEval (F := F) a (b i) ∈ kerLatE (F := F) a := by
      simpa [kerLatEval] using (Submodule.mem_comap).mp (b i).2
    have h2 : kerLatEval (F := F) a (b i) ∈
        intLatE F N ⊓ ((PhiE a).ker).restrictScalars ℤ := h1
    exact LinearMap.mem_ker.mp h2.2
  -- Extract the integral tuples representing the basis vectors.
  choose v hv using fun i =>
    siegCoordE_surjective_intLatE (F := F) N (kerLatEval (F := F) a (b i)) (hmem i)
  refine ⟨v, ?_, ?_, ?_⟩
  · -- The rows of `a` kill each `v i`.
    intro i n
    have h1 : PhiE a (siegCoordE (v i)) = 0 := by rw [hv i]; exact hker i
    have h2 : Phi a (fun j => meK (((v i j : NumberField.RingOfIntegers F)) : F)) = 0 := by
      have h3 := psiAssemble_PhiE (F := F) a (siegCoordE (v i))
      rw [h1, psiAssemble_siegCoord] at h3
      simpa using h3.symm
    have h4 := congrFun h2 n
    rw [Phi_meK_sum a (v i)] at h4
    exact meK_eq_zero.mp h4
  · -- `ℤ`-independence is transported from the basis `b`.
    refine LinearIndependent.of_comp (TV.toEMap F N) ?_
    have hcomp : (TV.toEMap F N) ∘ (fun i => siegCoord (v i)) =
        fun i => kerLatEval (F := F) a (b i) := by
      funext i
      rw [Function.comp_apply, TV_toEMap_siegCoord, hv i]
    rw [hcomp]
    exact linearIndependent_kerLatEval (F := F) a b
  · -- The Gram determinant is the Gram determinant of the `kerLatEval a (b i)`.
    simp only [siegGramDet]
    congr 1
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    rw [← hv i, ← hv j]
    exact (inner_siegCoordE (v i) (v j)).symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The arithmetic rearrangement behind the sharp Siegel step

Pure bookkeeping identity: the factor `(N : ℝ) ^ (M * [F : ℚ] / 2)` on the left is the
product over `i : Fin M` of the constant `(N : ℝ) ^ ([F : ℚ] / 2)`, and the two products
over `i` distribute against it.  The only mathematical input is the real power law
`x ^ (y * n) = (x ^ y) ^ n` for `0 ≤ x` (`Real.rpow_mul_natCast`), applied to `x = N ≥ 0`.
-/

namespace Work.BW

theorem sieg2_arith {F : Type*} [Field F] [NumberField F] {M N : ℕ}
    (a : Fin M → Fin N → F) :
    (N : ℝ) ^ ((M : ℝ) * (Module.finrank ℚ F : ℝ) / 2) *
        (∏ i : Fin M, ∏ w : NumberField.InfinitePlace F, (⨆ j : Fin N, w (a i j)) ^ w.mult) *
        (∏ i : Fin M, ∏ᶠ v : NumberField.FinitePlace F, (⨆ j : Fin N, v (a i j)))
      = (∏ i : Fin M, (N : ℝ) ^ ((Module.finrank ℚ F : ℝ) / 2) *
            ∏ w : NumberField.InfinitePlace F, (⨆ j : Fin N, w (a i j)) ^ w.mult) *
          (∏ i : Fin M, ∏ᶠ w : NumberField.FinitePlace F, (⨆ j : Fin N, w (a i j))) := by
  -- `N ^ (M * r / 2) = (N ^ (r / 2)) ^ M` for the nonnegative base `N`
  have hrpow : (N : ℝ) ^ ((M : ℝ) * (Module.finrank ℚ F : ℝ) / 2)
      = ((N : ℝ) ^ ((Module.finrank ℚ F : ℝ) / 2)) ^ M := by
    rw [show (M : ℝ) * (Module.finrank ℚ F : ℝ) / 2
        = ((Module.finrank ℚ F : ℝ) / 2) * (M : ℝ) by ring]
    exact Real.rpow_mul_natCast (Nat.cast_nonneg N) _ _
  rw [hrpow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_covolume_map_isometry_eq_sqrt_gram_det -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Covolume of a `ℤ`-lattice as `√(det Gram)`, against the Lebesgue measure of an abstract
Euclidean space

Let `E` be a finite-dimensional real inner product space, `Λ ⊆ E` a full `ℤ`-lattice and
`b : Basis ι ℤ Λ` a `ℤ`-basis of `Λ`.  Given an isometry `e : EuclideanSpace ℝ (Fin k) ≃ᵢ E`
from the Euclidean coordinate model, the push-forward `Measure.map e volume` is the Lebesgue
measure of `E` (an isometry preserves Haar measure), and the covolume of `Λ` for that measure is
the square root of the Gram determinant of the vectors `b i ∈ E`.

The proof is a three-line assembly of results already in the tree:

* `Work.BW.covolume_isometry_map_volume`: an isometry pushes `volume` forward to `volume`;
* `Module.Basis.ofZLatticeBasis_span`: a `ℤ`-basis of `Λ` is in particular a real basis of `E`
  whose `ℤ`-span is `Λ`, so the lattice of the statement is the `ℤ`-span of a real basis;
* `Work.BW.covolume_sqrt_gram_det_arb`: the covolume of the `ℤ`-span of a real basis is
  `√|det Gram|`, and the Gram matrix of a family of vectors is positive semidefinite, so the
  determinant is nonnegative and the absolute value can be dropped.
-/

namespace Work.BW

theorem sieg2_covolume_map_isometry_eq_sqrt_gram_det {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (e : EuclideanSpace ℝ (Fin k) ≃ᵢ E)
    (Λ : Submodule ℤ E) [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ ↥Λ) :
    ZLattice.covolume Λ (MeasureTheory.Measure.map e MeasureTheory.volume) =
      Real.sqrt (Matrix.det (Matrix.of (fun i j : ι => inner ℝ ((b i : E)) (b j : E)))) := by
  classical
  -- an isometry pushes the Lebesgue measure forward to the Lebesgue measure
  rw [covolume_isometry_map_volume e]
  -- the `ℤ`-basis `b` of `Λ` is also a real basis of `E` whose `ℤ`-span is `Λ`
  have hspan : Submodule.span ℤ (Set.range ⇑(b.ofZLatticeBasis ℝ Λ)) = Λ :=
    b.ofZLatticeBasis_span ℝ Λ
  conv_lhs => rw [← hspan]
  -- covolume of the `ℤ`-span of a real basis is the square root of the Gram determinant
  rw [covolume_sqrt_gram_det_arb (b.ofZLatticeBasis ℝ Λ)]
  -- identify the Gram matrix of that real basis with the Gram matrix of the `ℤ`-basis
  have hgram : (Matrix.gram ℝ ⇑(b.ofZLatticeBasis ℝ Λ))
      = Matrix.of (fun i j : ι => inner ℝ ((b i : E)) (b j : E)) := by
    ext i j
    simp [Matrix.gram_apply]
  -- a Gram matrix is positive semidefinite, so its determinant is nonnegative
  have hD : 0 ≤ (Matrix.det (Matrix.of (fun i j : ι => inner ℝ ((b i : E)) (b j : E)))) :=
    Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ (fun i : ι => ((b i : ↥Λ) : E)))
  rw [hgram, abs_of_nonneg hD]

end Work.BW

end
