/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.BWPublic003
public import BakerWustholz.Compat004
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Algebra.Algebra.Field
@[expose] public section
set_option autoImplicit false

/- SOURCE: Submission.Work.BW.sieg2_kernel_family -/
section


open scoped Classical
open NumberField

namespace Work.BW

noncomputable section

set_option maxHeartbeats 1000000 in
theorem sieg2_kernel_family {F : Type*} [Field F] [NumberField F] {M N : ℕ} (hMN : M < N)
    (a : Fin M → Fin N → F) (hli : LinearIndependent F a) :
    ∃ v : Fin (Module.finrank ℚ F * (N - M)) → (Fin N → NumberField.RingOfIntegers F),
      (∀ i n, ∑ m, a n m * (((v i m : NumberField.RingOfIntegers F)) : F) = 0) ∧
      LinearIndependent ℤ (fun i => Work.BW.siegCoord (v i)) ∧
      Work.BW.siegGramDet v ≤
        (((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
            Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ (N - M)) *
          (∏ i, (N : ℝ) ^ ((Module.finrank ℚ F : ℝ) / 2) *
            ∏ w : NumberField.InfinitePlace F, (⨆ j : Fin N, w (a i j)) ^ w.mult) *
          (∏ i, ∏ᶠ w : NumberField.FinitePlace F, (⨆ j : Fin N, w (a i j))) := by
  classical
  set c : ℝ := (1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
      Real.sqrt |((NumberField.discr F : ℤ) : ℝ)| with hcdef
  set A : ℝ := (N : ℝ) ^ ((M : ℝ) * (Module.finrank ℚ F : ℝ) / 2) *
      ∏ i : Fin M, ∏ w : NumberField.InfinitePlace F, (⨆ j : Fin N, w (a i j)) ^ w.mult
      with hAdef
  set B : ℝ := ∏ i : Fin M, ∏ᶠ v : NumberField.FinitePlace F, (⨆ j : Fin N, v (a i j))
      with hBdef
  obtain ⟨hdiscL, hspanL, hdiscK, hspanK, hdiscI, hspanI⟩ :=
    kcb_lattice_instances (F := F) hMN a hli
  haveI : DiscreteTopology ↥(intLatE F N) := hdiscL
  haveI : IsZLattice ℝ (intLatE F N) := ⟨hspanL⟩
  haveI : DiscreteTopology ↥(kerLatK (F := F) a) := hdiscK
  haveI : IsZLattice ℝ (kerLatK (F := F) a) := ⟨hspanK⟩
  haveI : DiscreteTopology ↥(imgLatE (F := F) a) := hdiscI
  haveI : IsZLattice ℝ (imgLatE (F := F) a) := ⟨hspanI⟩
  haveI : DiscreteTopology ↥(Submodule.map ((PhiE a).restrictScalars ℤ) (intLatE F N)) := hdiscI
  haveI : IsZLattice ℝ (Submodule.map ((PhiE a).restrictScalars ℤ) (intLatE F N)) := ⟨hspanI⟩
  let Λ : Submodule ℤ ↥(LinearMap.ker (PhiEL a : (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)))) := kerLatK (F := F) a
  haveI : DiscreteTopology ↥Λ := hdiscK
  haveI : IsZLattice ℝ Λ := ⟨hspanK⟩
  have hsurj : Function.Surjective (PhiEL a) :=
    sieg2_PhiE_surjective (F := F) a hli
  obtain ⟨e⟩ := sieg2_kernel_isometry (F := F) hMN a hli
  have hΛmem : ∀ x : ↥(LinearMap.ker (PhiEL a : (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)))),
      x ∈ Λ ↔ (x : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) ∈
        intLatE F N := by
    intro x
    change ((LinearMap.ker (PhiEL a : (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)))).subtype.restrictScalars ℤ) x ∈
      kerLatE (F := F) a ↔ (x : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) ∈ intLatE F N
    rw [kerLatE, Submodule.mem_inf, Submodule.restrictScalars_mem, LinearMap.mem_ker]
    exact ⟨fun h => h.1, fun h => ⟨h, LinearMap.mem_ker.mp x.2⟩⟩
  have hImg : ∀ y : EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F),
      y ∈ imgLatE (F := F) a ↔
        ∃ x ∈ intLatE F N, PhiEL a x = y := by
    intro y
    constructor
    · intro hy
      rw [imgLatE, Submodule.mem_map] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨x, hx, hxy⟩
    · rintro ⟨x, hx, hxy⟩
      rw [imgLatE, Submodule.mem_map]
      exact ⟨x, hx, hxy⟩
  have htrans := sieg2_covolume_transference (f := PhiEL a) hsurj e
    (intLatE F N) Λ hΛmem (imgLatE (F := F) a) hImg
  have hdiscr : ((NumberField.discr F : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast NumberField.discr_ne_zero F
  have hcpos : 0 < c := by
    rw [hcdef]
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) := by
      positivity
    have h2 : (0 : ℝ) < Real.sqrt |((NumberField.discr F : ℤ) : ℝ)| := by
      apply Real.sqrt_pos.mpr
      exact abs_pos.mpr hdiscr
    exact mul_pos h1 h2
  have hne_row : ∀ i : Fin M, ∃ j : Fin N, a i j ≠ 0 := by
    intro i
    by_contra h
    have hzero : a i = 0 := funext fun j => by
      by_contra hj
      exact h ⟨j, hj⟩
    have hrel : ∑ k : Fin M, (if k = i then (1 : F) else 0) • a k = 0 := by
      simp [hzero]
    have h1 := Fintype.linearIndependent_iff.mp hli
      (fun k => if k = i then (1 : F) else 0) hrel i
    rw [if_pos rfl] at h1
    exact one_ne_zero h1
  have hrowpos : ∀ i : Fin M, 0 < ∏ᶠ v : NumberField.FinitePlace F,
      (⨆ j : Fin N, v (a i j)) := by
    intro i
    obtain ⟨j, hj⟩ := hne_row i
    rw [sieg2_finprod_sup_absNorm (F := F) (a := a i) ⟨j, hj⟩]
    refine inv_pos.mpr ?_
    have hz : FractionalIdeal.spanFinset (𝓞 F) Finset.univ (a i) ≠ 0 :=
      FractionalIdeal.spanFinset_ne_zero.mpr ⟨j, Finset.mem_univ j, hj⟩
    have hpos : (0 : ℚ) < FractionalIdeal.absNorm
        (FractionalIdeal.spanFinset (𝓞 F) Finset.univ (a i)) :=
      lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (fun h => hz (FractionalIdeal.absNorm_eq_zero_iff.mp h.symm))
    exact_mod_cast hpos
  have hBpos : 0 < B := by
    rw [hBdef]; exact Finset.prod_pos fun i _ => hrowpos i
  have hcovL : ZLattice.covolume (intLatE F N) MeasureTheory.volume = c ^ N := by
    rw [hcdef]; exact sieg2_covolume_intLatE (F := F) N
  have hPhiL : (PhiE a).toContinuousLinearMap = PhiEL a := by
    ext x
    rfl
  have hdet : Real.sqrt (LinearMap.det
      (((PhiEL a).comp (PhiEL a).adjoint :
        EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F) →L[ℝ]
          EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)) :
        EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))) ≤ A := by
    rw [hAdef, ← hPhiL]
    exact sieg2_det_adjoint_le (F := F) a
  have himg : c ^ M * B⁻¹ ≤ ZLattice.covolume (imgLatE (F := F) a) MeasureTheory.volume := by
    have h := sieg2_image_covolume (F := F) a hli
    rw [hcdef, hBdef, ← Finset.prod_inv_distrib]
    exact h
  have hMvpos : 0 < ZLattice.covolume (imgLatE (F := F) a) MeasureTheory.volume :=
    ZLattice.covolume_pos _ _
  have hΛeq : ZLattice.covolume Λ
        (MeasureTheory.Measure.map e MeasureTheory.volume)
      = ZLattice.covolume (intLatE F N) MeasureTheory.volume *
          Real.sqrt (LinearMap.det
            (((PhiEL a).comp (PhiEL a).adjoint :
              EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F) →L[ℝ]
                EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)) :
              EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
                EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))) /
        ZLattice.covolume (imgLatE (F := F) a) MeasureTheory.volume := by
    rw [eq_div_iff hMvpos.ne']
    exact htrans
  have hb : ZLattice.covolume Λ
        (MeasureTheory.Measure.map e MeasureTheory.volume) ≤ c ^ (N - M) * A * B := by
    rw [hΛeq, hcovL, div_le_iff₀ hMvpos]
    have h1 : c ^ N * Real.sqrt (LinearMap.det
        (((PhiEL a).comp (PhiEL a).adjoint :
          EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F) →L[ℝ]
            EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)) :
          EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)))
        ≤ c ^ N * A := mul_le_mul_of_nonneg_left hdet (pow_nonneg hcpos.le N)
    have h2 : (c ^ (N - M) * A * B) * (c ^ M * B⁻¹) = c ^ N * A := by
      have hcB : B * B⁻¹ = 1 := mul_inv_cancel₀ hBpos.ne'
      have hcp : c ^ (N - M) * c ^ M = c ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hMN.le]
      calc (c ^ (N - M) * A * B) * (c ^ M * B⁻¹)
          = (c ^ (N - M) * c ^ M) * (A * (B * B⁻¹)) := by ring
        _ = c ^ N * A := by rw [hcB, hcp]; ring
    have h3 : (c ^ (N - M) * A * B) * (c ^ M * B⁻¹) ≤ (c ^ (N - M) * A * B) *
        ZLattice.covolume (imgLatE (F := F) a) MeasureTheory.volume :=
      mul_le_mul_of_nonneg_left himg (by
        have hA0 : 0 ≤ A := by
          rw [hAdef]
          refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) ?_
          refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun w _ => ?_
          exact pow_nonneg (Real.iSup_nonneg fun j => w.1.nonneg _) _
        exact mul_nonneg (mul_nonneg (pow_nonneg hcpos.le _) hA0) hBpos.le)
    exact le_trans h1 (le_trans (le_of_eq h2.symm) h3)
  haveI : Module.Finite ℤ ↥(kerLatK (F := F) a) := ZLattice.module_finite (K := ℝ) (L := kerLatK (F := F) a)
  haveI : Module.Free ℤ ↥(kerLatK (F := F) a) := ZLattice.module_free (K := ℝ) (L := kerLatK (F := F) a)
  have hkerfr : Module.finrank ℝ ↥(LinearMap.ker (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ] EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)))
      = Module.finrank ℚ F * (N - M) := by
    have hsurjE : Function.Surjective (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ] EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)) := hsurj
    have hrange : LinearMap.range (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ] EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurjE
    have hpk := LinearMap.finrank_range_add_finrank_ker (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ] EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))
    have h1 : Module.finrank ℝ (LinearMap.range (PhiE a : EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F) →ₗ[ℝ] EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F))) = Module.finrank ℝ (EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)) := by
      rw [hrange]; exact Submodule.topEquiv.finrank_eq
    rw [h1] at hpk
    have hcardIdx : Fintype.card (NumberField.mixedEmbedding.index F) = Module.finrank ℚ F := by
      rw [← Module.finrank_eq_card_basis (NumberField.mixedEmbedding.stdBasis F)]
      exact NumberField.mixedEmbedding.finrank F
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin M × NumberField.mixedEmbedding.index F)) =
        M * Module.finrank ℚ F := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, hcardIdx]
    have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin N × NumberField.mixedEmbedding.index F)) =
        N * Module.finrank ℚ F := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, hcardIdx]
    rw [h2, h3] at hpk
    have hsub : Module.finrank ℚ F * (N - M) =
        N * Module.finrank ℚ F - M * Module.finrank ℚ F := by
      rw [Nat.mul_sub_left_distrib, mul_comm (Module.finrank ℚ F) N,
        mul_comm (Module.finrank ℚ F) M]
    rw [hsub]
    omega
  have hfin : Module.finrank ℤ ↥(kerLatK (F := F) a) = Module.finrank ℚ F * (N - M) := by
    rw [ZLattice.rank (K := ℝ) (L := kerLatK (F := F) a)]
    exact hkerfr
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ ↥(kerLatK (F := F) a)) =
      Module.finrank ℚ F * (N - M) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hfin]
  let ee : Module.Free.ChooseBasisIndex ℤ ↥(kerLatK (F := F) a) ≃
      Fin (Module.finrank ℚ F * (N - M)) :=
    Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  let b : Module.Basis (Fin (Module.finrank ℚ F * (N - M))) ℤ ↥(kerLatK (F := F) a) :=
    (Module.Free.chooseBasis ℤ ↥(kerLatK (F := F) a)).reindex ee
  obtain ⟨v, hv1, hv2, hv3⟩ := sieg2_kerLatE_family (F := F) hMN a hli b
  refine ⟨v, hv1, hv2, ?_⟩
  have hb' : ZLattice.covolume (kerLatK (F := F) a)
        (MeasureTheory.Measure.map e MeasureTheory.volume)
      = Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin (Module.finrank ℚ F * (N - M)) =>
          inner ℝ (kerLatEval (F := F) a (b i)) (kerLatEval (F := F) a (b j))))) := by
    rw [sieg2_covolume_map_isometry_eq_sqrt_gram_det e (kerLatK (F := F) a) b]
    simp only [Submodule.coe_inner, kerLatEval]
  rw [hv3, ← hb']
  refine le_trans hb (le_of_eq ?_)
  rw [hAdef, hBdef]
  rw [mul_assoc (c ^ (N - M))]
  rw [sieg2_arith (F := F) a]
  rw [← mul_assoc]

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.linearIndependent_ratCast -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Base change from `ℚ` to `ℝ` preserves linear independence for families of
rational-valued functions on a finite product `m × ι`. -/
theorem linearIndependent_ratCast {ι_fam : Type*} {m ι : Type*} [Fintype m] [Fintype ι]
    {v : ι_fam → (m → ι → ℚ)} :
    LinearIndependent ℝ (fun i => fun (j : m) (l : ι) => ((v i j l : ℚ) : ℝ)) ↔
      LinearIndependent ℚ v := by
  classical
  -- Curry the two function levels `m → ι → ℚ` and `m → ι → ℝ`.
  let eQ : (m × ι → ℚ) ≃ₗ[ℚ] (m → ι → ℚ) :=
    { Equiv.curry m ι ℚ with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eR : (m × ι → ℝ) ≃ₗ[ℝ] (m → ι → ℝ) :=
    { Equiv.curry m ι ℝ with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let w : ι_fam → (m × ι → ℚ) := fun i p => v i p.1 p.2
  have keyQ : LinearIndependent ℚ v ↔ LinearIndependent ℚ w := by
    have h : v = (eQ : (m × ι → ℚ) → (m → ι → ℚ)) ∘ w := rfl
    rw [h]
    exact LinearMap.linearIndependent_iff (eQ : (m × ι → ℚ) →ₗ[ℚ] (m → ι → ℚ)) eQ.ker
  have keyR : LinearIndependent ℝ (fun i => fun (j : m) (l : ι) => ((v i j l : ℚ) : ℝ)) ↔
      LinearIndependent ℝ (fun i => fun (p : m × ι) => ((w i p : ℚ) : ℝ)) := by
    have h : (fun i => fun (j : m) (l : ι) => ((v i j l : ℚ) : ℝ)) =
        (eR : (m × ι → ℝ) → (m → ι → ℝ)) ∘
          (fun i => fun (p : m × ι) => ((w i p : ℚ) : ℝ)) := rfl
    rw [h]
    exact LinearMap.linearIndependent_iff (eR : (m × ι → ℝ) →ₗ[ℝ] (m → ι → ℝ)) eR.ker
  have keyB : LinearIndependent ℝ (fun i => fun (p : m × ι) => ((w i p : ℚ) : ℝ)) ↔
      LinearIndependent ℚ w :=
    linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ) (v := w)
  exact keyR.trans (keyB.trans keyQ.symm)

end Work.BW

end

/- SOURCE: Submission.Work.BW.linearIndependent_of_siegCoordF -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Linear independence descends from the mixed-coordinate embedding

The map `x ↦ siegCoordF x` (`Submission.Work.BW.siegCoordF`) sends a tuple `Fin N → F`
of elements of a number field to its *mixed coordinates* in `ℝ^{d N}`; it is the
composite of the mixed embedding `mixedEmbedding F : F → ℝ^{r₁} × ℂ^{r₂}` with the
coordinate map of the standard basis.  Since `mixedEmbedding F` is a `ℚ`-algebra
homomorphism, this coordinate map is `ℚ`-linear and injective, so a `ℚ`-linear relation
among the coordinates of a family of tuples forces a relation among the tuples.

This is the form in which the Siegel/Bombieri–Vaaler reduction passes information about
`SiegCoord F N` back to `F^N`.
-/

open NumberField
open scoped Classical

namespace Work.BW

/-- The `q`-th mixed coordinate of an element of `F`, as a `ℚ`-linear functional.  It is the
composition of the mixed embedding `mixedEmbedding F` with the `q`-th coordinate functional
`(mixedEmbedding.stdBasis F).coord q`. -/
noncomputable def siegCoordLinQ {F : Type*} [Field F] [NumberField F]
    (q : NumberField.mixedEmbedding.index F) : F →ₗ[ℚ] ℝ :=
  ((NumberField.mixedEmbedding.stdBasis F).coord q).restrictScalars ℚ ∘ₗ
    (NumberField.mixedEmbedding F).toRatAlgHom.toLinearMap

/-- `siegCoordLinQ q` computes the `q`-th mixed coordinate of `x`. -/
theorem siegCoordLinQ_apply {F : Type*} [Field F] [NumberField F]
    (q : NumberField.mixedEmbedding.index F) (x : F) :
    siegCoordLinQ q x = (NumberField.mixedEmbedding.stdBasis F).repr
      (NumberField.mixedEmbedding F x) q := rfl

/-- `siegCoordF`, viewed as a `ℚ`-linear map `F^N → ℝ^{d N}`. -/
noncomputable def siegCoordFLin {F : Type*} [Field F] [NumberField F] (N : ℕ) :
    (Fin N → F) →ₗ[ℚ] SiegCoord F N where
  toFun := siegCoordF
  map_add' := fun x y => by
    funext j k
    simp only [siegCoordF, Pi.add_apply, map_add, Finsupp.add_apply]
  map_smul' := fun c x => by
    funext j k
    simp [siegCoordF, map_rat_smul]

/-- `siegCoordFLin` agrees with `siegCoordF`. -/
theorem siegCoordFLin_apply {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (x : Fin N → F) : siegCoordFLin (F := F) N x = siegCoordF x := rfl

/-- The mixed-coordinate map `siegCoordF` is injective: it is the composite of the injective
mixed embedding with the coordinate map of a basis. -/
theorem siegCoordFLin_ker {F : Type*} [Field F] [NumberField F] (N : ℕ) :
    (siegCoordFLin (F := F) N).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  funext j
  have hj : (NumberField.mixedEmbedding.stdBasis F).repr
      (NumberField.mixedEmbedding F (x j)) = 0 := by
    apply Finsupp.ext
    intro k
    have h1 : (siegCoordF x) j k = (0 : SiegCoord F N) j k := by
      rw [← hx]; rfl
    simpa [siegCoordF] using h1
  have h2 : NumberField.mixedEmbedding F (x j) = 0 :=
    (NumberField.mixedEmbedding.stdBasis F).repr.map_eq_zero_iff.mp hj
  have h3 : NumberField.mixedEmbedding F (x j) = NumberField.mixedEmbedding F 0 := by
    simpa using h2
  simpa using NumberField.mixedEmbedding_injective F h3

theorem linearIndependent_of_siegCoordF {F : Type*} [Field F] [NumberField F]
    {k N : ℕ} (w : Fin k → Fin N → F)
    (h : LinearIndependent ℚ (fun i => Work.BW.siegCoordF (w i))) :
    LinearIndependent ℚ w := by
  have hker : (siegCoordFLin (F := F) N).ker = ⊥ := siegCoordFLin_ker N
  exact (LinearMap.linearIndependent_iff (siegCoordFLin (F := F) N) hker).mp h

end Work.BW

end

/- SOURCE: Submission.Work.BW.linearIndependent_integralBasis_coords -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

/-- Integer-basis coordinates of a `ℚ`-linearly independent family in `F^N`.

The `ℤ`-basis `NumberField.integralBasis F` of the ring of integers of `F` is in
particular a `ℚ`-basis of `F`, so the coordinate map
`x ↦ (fun j l => (integralBasis F).repr (x j) l)` is an injective `ℚ`-linear map
`(Fin N → F) → (Fin N → ι → ℚ)`.  Hence it preserves linear independence. -/
theorem linearIndependent_integralBasis_coords {F : Type*} [Field F] [NumberField F]
    {k N : ℕ} (w : Fin k → Fin N → F) (h : LinearIndependent ℚ w) :
    LinearIndependent ℚ (fun i => fun (j : Fin N)
      (l : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) =>
        (NumberField.integralBasis F).repr (w i j) l) := by
  let φ : (Fin N → F) →ₗ[ℚ]
      (Fin N → Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F) → ℚ) :=
    { toFun := fun x j l => (NumberField.integralBasis F).repr (x j) l
      map_add' := by intro x y; funext j l; simp
      map_smul' := by intro c x; funext j l; simp }
  have hφ : Function.Injective φ := by
    intro x y hxy
    funext j
    apply (NumberField.integralBasis F).repr.injective
    refine Finsupp.ext (fun l => ?_)
    have := congr_fun (congr_fun hxy j) l
    simpa [φ] using this
  have h2 : LinearIndependent ℚ (fun i (j : Fin N)
      (l : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) =>
        (NumberField.integralBasis F).repr (w i j) l) :=
    h.map' φ (by rw [LinearMap.ker_eq_bot]; exact hφ)
  exact h2

end Work.BW

end

/- SOURCE: Submission.Work.BW.linearIndependent_rat_coords -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `ℚ`-linear independence in the integral-basis coordinates

Let `v : Fin k → (Fin N → 𝓞 F)` be a family of tuples of algebraic integers of a number field
`F`.  Its *mixed coordinates* `siegCoord (v i) : Fin N → (mixedEmbedding.index F → ℝ)`, i.e.
the `ℝ`-coordinates of the image of `v i` under the mixed embedding, are `ℚ`-linearly
independent by hypothesis.  We show that the same family is `ℚ`-linearly independent when
each entry is written in the `ℚ`-basis `NumberField.integralBasis F` of `F`.

Both coordinate systems are injective `ℚ`-linear maps on the finite dimensional space
`F^N ≅ ℚ^{dN}` (`d = [F : ℚ]`), so independence transfers in both directions.  The two
transfer steps are the imported lemmas:

* `Work.BW.linearIndependent_of_siegCoordF` (mixed coordinates ⟹ the tuple family itself),
* `Work.BW.linearIndependent_integralBasis_coords` (the tuple family ⟹ integral-basis
  coordinates).

The passage from `siegCoord (v i)` to `siegCoordF` applied to the coerced family is
definitional.
-/

namespace Work.BW

theorem linearIndependent_rat_coords {F : Type*} [Field F] [NumberField F] {k N : ℕ}
    (v : Fin k → (Fin N → NumberField.RingOfIntegers F))
    (h : LinearIndependent ℚ (fun i => Work.BW.siegCoord (v i))) :
    LinearIndependent ℚ (fun i => fun (j : Fin N) (l : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)) =>
      (NumberField.integralBasis F).repr (((v i j : NumberField.RingOfIntegers F)) : F) l) := by
  exact linearIndependent_integralBasis_coords
    (fun i j => ((v i j : NumberField.RingOfIntegers F) : F))
    (linearIndependent_of_siegCoordF
      (fun i j => ((v i j : NumberField.RingOfIntegers F) : F)) h)

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_kernel_familyR -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The integral kernel family with `ℝ`-independent mixed coordinates

`Work.BW.sieg2_kernel_family` produces, for `M < N` `F`-linearly independent rows `a`,
`d (N-M)` integral kernel vectors (`d = [F:ℚ]`) whose mixed coordinates are `ℤ`-independent and
whose Gram determinant is at most the sharp Bombieri–Vaaler bound `γ`.

The present file strengthens the independence statement from `ℤ` to `ℝ`, using the fact that the
mixed embedding of the ring of integers `𝓞 F` is a *full* lattice in the mixed space: a `ℤ`-basis
of `𝓞 F` is an `ℝ`-basis of the mixed space (`NumberField.mixedEmbedding.latticeBasis`).  Hence
the coordinates of an integral vector in that basis are rational numbers, and
`ℤ`-independence of integral vectors implies `ℚ`-independence of those rational coordinates, which
in turn gives `ℝ`-independence of the mixed coordinates by base change `ℚ → ℝ`.

The two mathematical inputs are delegated:
* `Work.BW.linearIndependent_rat_coords` : `ℚ`-independence of the mixed coordinates implies
  `ℚ`-independence of the coordinates in the integral basis of `F`;
* `Work.BW.linearIndependent_ratCast` : base change `ℚ → ℝ` for families of rational-valued
  functions.
-/

open NumberField
open scoped NumberField

namespace Work.BW

variable {F : Type*} [Field F] [NumberField F]

/-- The `ℝ`-basis of the coordinate space `ℝ^{index F}` of the mixed space given by the standard
coordinates of the mixed images of the integral basis of `F`.  Since the mixed images of a
`ℤ`-basis of `𝓞 F` form an `ℝ`-basis of the mixed space
(`NumberField.mixedEmbedding.latticeBasis`), this is a basis. -/
noncomputable def sieg2KernelDeltaBasis :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℝ
      (NumberField.mixedEmbedding.index F → ℝ) :=
  (NumberField.mixedEmbedding.latticeBasis F).map (NumberField.mixedEmbedding.stdBasis F).equivFun

/-- The coordinates of a tuple of `N` points of the mixed space in the basis
`sieg2KernelDeltaBasis`, as a linear equivalence. -/
noncomputable def sieg2KernelCoordEquiv (N : ℕ) :
    (Fin N → Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) ≃ₗ[ℝ] SiegCoord F N :=
  LinearEquiv.piCongrRight (fun _ : Fin N =>
    (sieg2KernelDeltaBasis (F := F)).equivFun.symm)

theorem sieg2KernelCoordEquiv_apply (N : ℕ)
    (y : Fin N → Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) (j : Fin N) :
    sieg2KernelCoordEquiv (F := F) N y j
      = ∑ l, y j l • (NumberField.mixedEmbedding.stdBasis F).equivFun
          ((NumberField.mixedEmbedding.latticeBasis F) l) := by
  rw [sieg2KernelCoordEquiv, LinearEquiv.piCongrRight_apply, Module.Basis.equivFun_symm_apply]
  simp [sieg2KernelDeltaBasis, Module.Basis.map_apply]

/-- On the coordinates of a tuple of algebraic integers in the integral basis, the linear
equivalence `sieg2KernelCoordEquiv` computes the `siegCoord` of the tuple. -/
theorem sieg2KernelCoordEquiv_coord (N : ℕ) (v : Fin N → 𝓞 F) :
    sieg2KernelCoordEquiv (F := F) N (fun j l =>
        ((NumberField.integralBasis F).repr ((v j : 𝓞 F) : F) l : ℝ)) = siegCoord v := by
  have key : ∀ j : Fin N, (∑ l,
        (((NumberField.integralBasis F).repr ((v j : 𝓞 F) : F)) l : ℝ) •
        (NumberField.mixedEmbedding.latticeBasis F) l)
      = NumberField.mixedEmbedding F ((v j : 𝓞 F) : F) := by
    intro j
    rw [← Module.Basis.sum_repr (NumberField.mixedEmbedding.latticeBasis F)
        (NumberField.mixedEmbedding F ((v j : 𝓞 F) : F))]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [NumberField.mixedEmbedding.latticeBasis_repr_apply]
  ext j k
  rw [sieg2KernelCoordEquiv_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show siegCoord v j k = (NumberField.mixedEmbedding.stdBasis F).repr
      (NumberField.mixedEmbedding F ((v j : 𝓞 F) : F)) k from rfl]
  rw [← key j, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Module.Basis.equivFun_apply]

/-- **`ℤ`-independence of integral vectors implies `ℝ`-independence of their mixed coordinates.**

This is the only place where the "integrality" of the vectors is used: it makes the coordinates in
the integral basis rational, so that `ℤ`-independence (equivalently `ℚ`-independence, since the
mixed space is a `ℚ`-vector space) is preserved under the base change `ℚ → ℝ`, and the coordinate
map is an `ℝ`-linear isomorphism onto `SiegCoord F N`. -/
theorem sieg2RealLI_of_intLI {k N : ℕ} (v : Fin k → (Fin N → 𝓞 F))
    (h : LinearIndependent ℤ (fun i => siegCoord (v i))) :
    LinearIndependent ℝ (fun i => siegCoord (v i)) := by
  -- `ℤ`-independence gives `ℚ`-independence, the ambient space being a `ℚ`-vector space
  have hwℚ : LinearIndependent ℚ (fun i => siegCoord (v i)) :=
    (LinearIndependent.iff_fractionRing (R := ℤ) (K := ℚ)).mp h
  -- the coordinates of the vectors in the integral basis of `F`
  let z : Fin k → (Fin N → Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ℚ) :=
    fun i j l => (NumberField.integralBasis F).repr (((v i j : 𝓞 F)) : F) l
  have hzℚ : LinearIndependent ℚ z := by
    simpa only [z] using linearIndependent_rat_coords (F := F) v hwℚ
  -- base change `ℚ → ℝ`
  have hzℝ : LinearIndependent ℝ (fun i => fun (j : Fin N)
      (l : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) => ((z i j l : ℚ) : ℝ)) :=
    (linearIndependent_ratCast (v := z)).mpr hzℚ
  -- the coordinate map identifies this family with the mixed coordinates
  have hrel : (fun i => sieg2KernelCoordEquiv (F := F) N
        (fun (j : Fin N) (l : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) => ((z i j l : ℚ) : ℝ)))
      = fun i => siegCoord (v i) := by
    funext i
    dsimp only [z]
    exact sieg2KernelCoordEquiv_coord (F := F) N (v i)
  rw [← hrel]
  exact hzℝ.map' (sieg2KernelCoordEquiv (F := F) N).toLinearMap
    (by rw [LinearMap.ker_eq_bot]; exact (sieg2KernelCoordEquiv (F := F) N).injective)

theorem sieg2_kernel_familyR {F : Type*} [Field F] [NumberField F] {M N : ℕ} (hMN : M < N)
    (a : Fin M → Fin N → F) (hli : LinearIndependent F a) :
    ∃ v : Fin (Module.finrank ℚ F * (N - M)) → (Fin N → NumberField.RingOfIntegers F),
      (∀ i n, ∑ m, a n m * (((v i m : NumberField.RingOfIntegers F)) : F) = 0) ∧
      LinearIndependent ℝ (fun i => Work.BW.siegCoord (v i)) ∧
      Work.BW.siegGramDet v ≤
        (((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
            Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ (N - M)) *
          (∏ i, (N : ℝ) ^ ((Module.finrank ℚ F : ℝ) / 2) *
            ∏ w : NumberField.InfinitePlace F, (⨆ j : Fin N, w (a i j)) ^ w.mult) *
          (∏ i, ∏ᶠ w : NumberField.FinitePlace F, (⨆ j : Fin N, w (a i j))) := by
  obtain ⟨v, hker, hliZ, hb⟩ := sieg2_kernel_family (F := F) hMN a hli
  exact ⟨v, hker, sieg2RealLI_of_intLI (F := F) v hliZ, hb⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.siegelKernelFamily -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **Sharp Bombieri–Vaaler kernel-lattice bound (Siegel step engine).** -/
theorem siegelKernelFamily {F : Type*} [Field F] [NumberField F] {M N : ℕ} (hMN : M < N)
    (a : Fin M → Fin N → F) (hli : LinearIndependent F a) :
    ∃ v : Fin (Module.finrank ℚ F * (N - M)) → (Fin N → NumberField.RingOfIntegers F),
      (∀ i n, ∑ m, a n m * ((v i m : NumberField.RingOfIntegers F) : F) = 0) ∧
      LinearIndependent ℝ (fun i => Work.BW.siegCoord (v i)) ∧
      Work.BW.siegGramDet v ≤
        ((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
            Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ (N - M) *
          ∏ i : Fin M, ((N : ℝ) ^ ((Module.finrank ℚ F : ℝ) / 2) *
            Height.mulHeight (a i)) := by
  obtain ⟨v, hker, hliR, hb⟩ := sieg2_kernel_familyR (F := F) hMN a hli
  refine ⟨v, hker, hliR, ?_⟩
  have hne : ∀ i : Fin M, a i ≠ 0 := fun i => hli.ne_zero i
  -- the two right-hand sides agree, by `NumberField.mulHeight_eq`
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have hH : (∏ i : Fin M, Height.mulHeight (a i))
      = (∏ i : Fin M, ∏ w : NumberField.InfinitePlace F,
            (⨆ j : Fin N, w (a i j)) ^ w.mult)
        * (∏ i : Fin M, ∏ᶠ w : NumberField.FinitePlace F, (⨆ j : Fin N, w (a i j))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => NumberField.mulHeight_eq (hne i)
  have hR : (∏ i : Fin M, ((N : ℝ) ^ (d / 2) * Height.mulHeight (a i)))
      = (∏ i : Fin M, ((N : ℝ) ^ (d / 2) *
            ∏ w : NumberField.InfinitePlace F, (⨆ j : Fin N, w (a i j)) ^ w.mult))
        * (∏ i : Fin M, ∏ᶠ w : NumberField.FinitePlace F, (⨆ j : Fin N, w (a i j))) := by
    rw [Finset.prod_mul_distrib, hH, Finset.prod_mul_distrib]
    ring
  rw [hR]
  exact le_trans hb (le_of_eq (by ring))

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_coord_sum -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The `q`-th mixed coordinate of an algebraic integer `x : 𝓞 F`, viewed as a `ℤ`-linear
functional.  It is the composition of the (integer linear) embedding of `𝓞 F` into the mixed
space `mixedSpace F = ℝ^{r₁} × ℂ^{r₂}` with the coordinate functional `repr q` of the standard
basis `mixedEmbedding.stdBasis F`. -/
noncomputable def siegCoordLin {F : Type*} [Field F] [NumberField F]
    (q : NumberField.mixedEmbedding.index F) : NumberField.RingOfIntegers F →ₗ[ℤ] ℝ where
  toFun x := (NumberField.mixedEmbedding.stdBasis F).repr
    (NumberField.mixedEmbedding F ((x : NumberField.RingOfIntegers F) : F)) q
  map_add' x y := by
    simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_add]
    rfl
  map_smul' n x := by
    simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_zsmul, Finsupp.smul_apply]
    simp

/-- `siegCoordLin` evaluates on a single element to `siegCoord` evaluated on the corresponding
one-term tuple. -/
theorem siegCoordLin_apply {F : Type*} [Field F] [NumberField F] {N : ℕ}
    (v : Fin N → NumberField.RingOfIntegers F) (j : Fin N)
    (q : NumberField.mixedEmbedding.index F) :
    siegCoordLin q (v j) = siegCoord v j q := rfl

theorem sieg2_coord_sum {F : Type*} [Field F] [NumberField F] {N K : ℕ}
    (t : Fin K → ℤ) (v : Fin K → (Fin N → NumberField.RingOfIntegers F)) (j : Fin N)
    (q : NumberField.mixedEmbedding.index F) :
    (NumberField.mixedEmbedding.stdBasis F).repr
        (NumberField.mixedEmbedding F
          ((∑ i, t i • v i j : NumberField.RingOfIntegers F) : F)) q
      = ∑ i, (t i : ℝ) * Work.BW.siegCoord (v i) j q := by
  simp only [Work.BW.siegCoord]
  have h : siegCoordLin (F := F) q (∑ i, t i • v i j)
      = ∑ i, (t i : ℝ) * siegCoordLin (F := F) q (v i j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, zsmul_eq_mul]
  exact h

end Work.BW

end

/- SOURCE: Submission.Work.BW.sieg2_gram_eq -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The Gram identity for the sharp Siegel step (`sieg2_gram_eq`)

In the mixed coordinates of `F^N` (see `Submission.Work.BW.sieg2Defs`), the ordinary Euclidean
dot product of two coordinate vectors can be written either as a plain sum over the coordinates
`Fin N × mixedEmbedding.index F`, or "geometrically" as `siegInner`, i.e. as a sum over the
infinite places of `F`, where a real place contributes the single real coordinate and a complex
place contributes the two real coordinates `re`, `im`.

The two descriptions agree because the index set of the standard orthonormal basis is
`mixedEmbedding.index F = {w // IsReal w} ⊕ ({w // IsComplex w} × Fin 2)`, the disjoint union of
the real places (one coordinate each) and the complex places (two coordinates each), while the
sum in `siegInner` ranges over `InfinitePlace F` with the same real/complex case split.
-/

open NumberField
open scoped Classical

namespace Work.BW

/-- For any `g : mixedEmbedding.index F → ℝ`, summing over the basis index set is the same as
summing over the infinite places, expanding each complex place into its two real coordinates. -/
theorem sieg2_sum_index_eq {F : Type*} [Field F] [NumberField F]
    [Fintype (NumberField.mixedEmbedding.index F)]
    (g : NumberField.mixedEmbedding.index F → ℝ) :
    (∑ c : NumberField.mixedEmbedding.index F, g c)
      = ∑ w : NumberField.InfinitePlace F,
          if hw : NumberField.InfinitePlace.IsReal w then g (Sum.inl ⟨w, hw⟩)
          else g (Sum.inr (⟨w, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw⟩, 0))
             + g (Sum.inr (⟨w, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw⟩, 1)) := by
  -- `univ` on the index set is the disjoint union of the real and complex part.
  have hcongr : (@Finset.univ (NumberField.mixedEmbedding.index F) _ : Finset _)
      = (Finset.univ : Finset {w : NumberField.InfinitePlace F // w.IsReal}).disjSum
        (Finset.univ : Finset ({w : NumberField.InfinitePlace F // w.IsComplex} × Fin 2)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_disjSum, true_and]
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    cases x with
    | inl a => exact Or.inl ⟨a, rfl⟩
    | inr b => exact Or.inr ⟨b, rfl⟩
  rw [hcongr, Finset.sum_disjSum, NumberField.InfinitePlace.sum_eq_sum_add_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [dif_pos a.2]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    rw [dif_neg (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr z.2),
      Fin.sum_univ_two]

theorem sieg2_gram_eq {F : Type*} [Field F] [NumberField F]
    [Fintype (NumberField.mixedEmbedding.index F)]
    [DecidableEq (NumberField.mixedEmbedding.index F)]
    {N K : ℕ} (v : Fin K → (Fin N → NumberField.RingOfIntegers F)) (i j : Fin K) :
    (∑ p : Fin N × NumberField.mixedEmbedding.index F,
        Work.BW.siegCoord (v i) p.1 p.2 * Work.BW.siegCoord (v j) p.1 p.2)
      = Work.BW.siegInner (Work.BW.siegCoord (v i)) (Work.BW.siegCoord (v j)) := by
  rw [Fintype.sum_prod_type]
  simp only [Work.BW.siegInner]
  apply Finset.sum_congr rfl
  intro a _
  exact sieg2_sum_index_eq
    (fun c => Work.BW.siegCoord (v i) a c * Work.BW.siegCoord (v j) a c)

end Work.BW

end

/- SOURCE: Submission.Work.BW.siegel_numberField -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 4000000

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive). Route design: BW = Baker–Wüstholz, Crelle 442 (1993); section and lemma numbers are BW's. Shared definitions are in Submission.Work.BW.Defs (namespace Work.BW).
Sibling nodes are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement already in place: liouville_logForm, lehmer_bound, minkowski_basis, kummer_indep, logHeight_intermediate, discriminant_bound, siegel_numberField, small_relation, kummer_reduction, aux_poly, analytic_core, bw_independent, logindep_reduction. multiplicity_prop and group_reduction come later.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name. Its sorry disappears when it lands.
The constants are tight (see the notes below): do not weaken any numeric constant in your statement. If you believe the statement is false, give a concrete counterexample.

# siegel_numberField — BW L1 (p. 23) = Bombieri–Vaaler; 8–15k lines (B–V) or 3–6k (elementary variant), high risk

**Claim.** Take `M < N` equations over `F` of degree `d`. There is a nonzero `x ∈ 𝓞_F^N` with
`h(x) ≤ ½log|D_F| + (N-M)⁻¹∑ᵢ(½ d log N + h(Lᵢ))`, where `h(Lᵢ)` is the projective height of
row `i`.

* It holds for any `M < N`. For rank `< M`, drop dependent rows: every summand is `≥ 0` and
  `1/(N-M') ≤ 1/(N-M)`.
* `M = 0` is trivial.

**Tightness warning.** The **row-wise sum** `∑ᵢ h(Lᵢ)` is essential.
* BW (12) sums `|s|D` over `|s| ≤ S`, which gives the factor `0.501`.
* With `M·max h(Lᵢ)` instead, `h(p) ≤ 1.145SD`. That breaks (12) (`0.85SD`), and the §19
  margins are only `0.05 S'D`.
* The per-place structure also matters. A house-and-denominator reduction to ℤ loses a factor up to
  `d` in `h(Lᵢ)`, which is fatal.
* Only an **additive** error `E` is affordable, about `E ≤ 10⁻⁴·S·D` in (12). The margin is
  `0.85 - 0.8497` of `SD`, and `SD ≥ 10⁵ d² log(4d)·d^r∏σ`. Additive errors of order
  `d³∑σⱼ + d² log d` fit.

**Routes.**
1. **Bombieri–Vaaler.** Use Thm 9 and Cor. 11 (Invent. 73): adelic Minkowski II (McFeat), plus
   duality and Vaaler's cube-slicing. Faithful, but heavy.
2. **Elementary variant (recommended).** The additive loss replaces `½log|D_F|`. If you use
   it, restate this lemma with explicit `E`, and re-verify BW (12) in `aux_poly`.
   1. Scale each row by `cᵢ ∈ 𝔞ᵢ⁻¹`, chosen by Minkowski I in the fractional ideal
      (Mathlib `NumberField.mixedEmbedding.exists_ne_zero_mem_ideal_lt` with per-place radii
      `∝ 1/max_j|σaᵢⱼ|`). This makes rows integral, with archimedean size at most
      `h(Lᵢ) + ½log|D| + O(d)`.
   2. Run the Dirichlet box principle per (row, archimedean place). The unknowns are
      `ξ ∈ ℤ^{Nd}` in a small ℤ-basis of `𝓞_F`, or of an order `ℤ[θ]`. Mathlib's
      `Int.Matrix.exists_ne_zero_int_vec_norm_le` is the max-norm version, and the row-wise
      variant is a short modification.
-/

namespace Work.BW

open NumberField

noncomputable section

/-- BW L1 (Siegel's box principle, from Bombieri–Vaaler, Invent. 73, no. 9): `M < N` homogeneous equations
over a number field `F` of degree `d` have a nonzero solution in `𝓞 F` with
`h(x) ≤ ½ log|D_F| + (N-M)⁻¹ ∑ᵢ (½ d log N + h(Lᵢ))` (relative projective heights). -/
theorem siegel_numberField {F : Type*} [Field F] [NumberField F] {M N : ℕ} (hMN : M < N)
    (a : Fin M → Fin N → F) :
    ∃ x : Fin N → NumberField.RingOfIntegers F, x ≠ 0 ∧
      (∀ i, ∑ j, a i j * (x j : F) = 0) ∧
      Height.logHeight (fun j => (x j : F)) ≤
        (1 / 2) * Real.log |((NumberField.discr F : ℤ) : ℝ)| +
          (1 / ((N : ℝ) - M)) * ∑ i, ((1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log N +
            Height.logHeight (a i)) := by
  classical
  -- Reduce to `F`-linearly independent rows.
  obtain ⟨M', σ, hσinj, hli', hspan⟩ := exists_independent_rows a
  have hM'le : M' ≤ M := by
    simpa using Fintype.card_le_of_injective σ hσinj
  have hM'lt : M' < N := lt_of_le_of_lt hM'le hMN
  have hν'nat : 1 ≤ N - M' := by omega
  -- Notation.
  set dd : ℝ := (Module.finrank ℚ F : ℝ) with hdd
  set r2 : ℝ := (NumberField.InfinitePlace.nrComplexPlaces F : ℝ) with hr2
  set Δ : ℝ := |((NumberField.discr F : ℤ) : ℝ)| with hΔ
  set c : ℝ := (1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) * Real.sqrt Δ
    with hc
  set γ : ℝ := c ^ (N - M') * ∏ i : Fin M',
    ((N : ℝ) ^ (dd / 2) * Height.mulHeight (a (σ i))) with hγ
  set S' : ℝ := ∑ i : Fin M', ((1 / 2) * dd * Real.log N + Height.logHeight (a (σ i))) with hS'
  set k : ℕ := Module.finrank ℚ F * (N - M') with hk
  set r : ℝ := γ ^ (1 / (k : ℝ)) with hrr
  have hΔpos : 0 < Δ := by
    rw [hΔ]
    exact abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  have hddpos : 0 < dd := by
    rw [hdd]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hγeq : γ = ((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
      Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ (N - M') *
      ∏ i : Fin M', ((N : ℝ) ^ ((Module.finrank ℚ F : ℝ) / 2) *
        Height.mulHeight (a (σ i))) := by
    simp only [hγ, hc, hdd, hΔ]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.mpr hΔpos)
  have hγpos : 0 < γ := by
    rw [hγeq]
    refine mul_pos (pow_pos (mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.mpr hΔpos)) _)
      (Finset.prod_pos fun i _ => ?_)
    exact mul_pos (Real.rpow_pos_of_pos hNpos _) (Height.mulHeight_pos _)
  have hkpos : 0 < k := by
    rw [hk]
    exact Nat.mul_pos (Module.finrank_pos (R := ℚ) (M := F)) (by omega)
  have hrpos : 0 < r := by
    rw [hrr]
    exact Real.rpow_pos_of_pos hγpos _
  have hrpow : r ^ k = γ := by
    rw [hrr, ← Real.rpow_natCast, ← Real.rpow_mul hγpos.le]
    have h1 : (1 / (k : ℝ)) * (k : ℝ) = 1 := by
      field_simp
    rw [h1, Real.rpow_one]
  have hvol : ((1 / 2 : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
        Real.sqrt |((NumberField.discr F : ℤ) : ℝ)|) ^ (N - M') *
      ∏ i : Fin M', ((N : ℝ) ^ ((Module.finrank ℚ F : ℝ) / 2) *
        Height.mulHeight (a (σ i))) ≤ r ^ (Module.finrank ℚ F * (N - M')) := by
    rw [← hγeq, ← hrpow, hk]
  -- Sharp Bombieri–Vaaler family of integral kernel vectors.
  obtain ⟨v, hvker, hvli, hvgram⟩ :=
    siegelKernelFamily (F := F) hM'lt (fun i => a (σ i)) hli'
  have hvgram' : siegGramDet v ≤ γ := by
    rw [hγeq]
    exact hvgram
  -- Its mixed coordinates, reindexed into `Fin (N * d)`.
  set w : Fin k → (Fin (N * Module.finrank ℚ F) → ℝ) :=
    fun i => siegelNormCoord (F := F) N (v i) with hw
  have hw_eq : ∀ (i : Fin k) (l : Fin (N * Module.finrank ℚ F)),
      w i l = siegCoord (v i) ((siegelCoordIdxEquiv (F := F) N).symm l).1
        ((siegelCoordIdxEquiv (F := F) N).symm l).2 := by
    intro i l
    simp only [hw]
    simp [siegelNormCoord, siegCoord]
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff] at hvli ⊢
    intro c hsum
    refine hvli c ?_
    funext j q
    have h := congrFun hsum (siegelCoordIdxEquiv (F := F) N (j, q))
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h ⊢
    have hswap : (∑ i, c i * w i (siegelCoordIdxEquiv (F := F) N (j, q)))
        = ∑ i, c i * siegCoord (v i) j q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show w i (siegelCoordIdxEquiv (F := F) N (j, q)) = siegCoord (v i) j q from by
        rw [hw_eq i]; simp]
    rw [← hswap]
    exact h
  have hw_gram : siegelGramDet w = siegGramDet v := by
    have hmat : Matrix.of (fun i i' : Fin k => ∑ l, w i l * w i' l) =
        Matrix.of (fun i i' : Fin k => siegInner (siegCoord (v i)) (siegCoord (v i'))) := by
      ext i i'
      simp only [Matrix.of_apply]
      calc ∑ l : Fin (N * Module.finrank ℚ F), w i l * w i' l
          = ∑ l, siegCoord (v i) ((siegelCoordIdxEquiv (F := F) N).symm l).1
                ((siegelCoordIdxEquiv (F := F) N).symm l).2 *
              (siegCoord (v i') ((siegelCoordIdxEquiv (F := F) N).symm l).1
                ((siegelCoordIdxEquiv (F := F) N).symm l).2) := by
              refine Finset.sum_congr rfl fun l _ => by rw [hw_eq i l, hw_eq i' l]
        _ = ∑ p : Fin N × NumberField.mixedEmbedding.index F,
              siegCoord (v i) p.1 p.2 * siegCoord (v i') p.1 p.2 :=
              Equiv.sum_comp (siegelCoordIdxEquiv (F := F) N).symm
                (fun p : Fin N × NumberField.mixedEmbedding.index F =>
                  siegCoord (v i) p.1 p.2 * siegCoord (v i') p.1 p.2)
        _ = siegInner (siegCoord (v i)) (siegCoord (v i')) :=
              sieg2_gram_eq (F := F) v i i'
    rw [siegelGramDet, siegGramDet, hmat]
  have hgram_le : siegelGramDet w ≤ r ^ k := by
    rw [hw_gram, hrpow]
    exact hvgram'
  obtain ⟨t, htne, ht⟩ := siegelVaalerMinkowskiFin (F := F) (N := N) (k := k) hkpos w hw_li
    hrpos hgram_le
  set x : Fin N → 𝓞 F := fun j => ∑ i, (t i) • (v i j) with hx_def
  have hx_coord : ∀ (j : Fin N) (q : NumberField.mixedEmbedding.index F),
      siegelNormCoord (F := F) N x (siegelCoordIdxEquiv (F := F) N (j, q))
        = ∑ i, (t i : ℝ) * siegCoord (v i) j q := by
    intro j q
    rw [siegelNormCoord_apply, hx_def]
    exact sieg2_coord_sum (F := F) t v j q
  have hx_lin : ∀ l : Fin (N * Module.finrank ℚ F),
      siegelNormCoord (F := F) N x l = ∑ i, (t i : ℝ) * w i l := by
    intro l
    obtain ⟨p, hp⟩ : ∃ p : Fin N × NumberField.mixedEmbedding.index F,
        siegelCoordIdxEquiv (F := F) N p = l :=
      ⟨(siegelCoordIdxEquiv (F := F) N).symm l, Equiv.apply_symm_apply _ l⟩
    rw [← hp, hx_coord p.1 p.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw_eq i (siegelCoordIdxEquiv (F := F) N p)]
    simp
  have hxcoord : ∀ l : Fin (N * Module.finrank ℚ F),
      |siegelNormCoord (F := F) N x l| ≤ r := by
    intro l
    rw [hx_lin l]
    exact ht l
  have hxne : x ≠ 0 := by
    intro h0
    have hsum0 : (∑ i : Fin k, (t i : ℝ) • w i) = 0 := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      rw [← hx_lin l, h0]
      simp [siegelNormCoord]
    have hcoe := Fintype.linearIndependent_iff.mp hw_li (fun i => (t i : ℝ)) (by simpa using hsum0)
    exact htne (funext fun i => Int.cast_eq_zero.mp (hcoe i))
  have hxann : ∀ n : Fin M', ∑ j, a (σ n) j * (x j : F) = 0 := by
    intro n
    have hcoe : ∀ j, (x j : F) = ∑ i, (t i : F) * ((v i j : 𝓞 F) : F) := by
      intro j
      rw [hx_def]
      simp only [Finset.sum_apply]
      rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RingOfIntegers.coe_eq_algebraMap, zsmul_eq_mul, map_mul, map_intCast]
    calc ∑ j, a (σ n) j * (x j : F)
        = ∑ j, a (σ n) j * (∑ i, (t i : F) * ((v i j : 𝓞 F) : F)) :=
          Finset.sum_congr rfl fun j _ => by rw [hcoe j]
      _ = ∑ j, ∑ i, a (σ n) j * ((t i : F) * ((v i j : 𝓞 F) : F)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, a (σ n) j * ((t i : F) * ((v i j : 𝓞 F) : F)) := Finset.sum_comm
      _ = ∑ i, (t i : F) * (∑ j, a (σ n) j * ((v i j : 𝓞 F) : F)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [hvker]
  -- Every row is in the span of the selected rows, hence also annihilates `x`.
  have hmem : ∀ i : Fin M, a i ∈ Submodule.span F (Set.range fun n : Fin M' => a (σ n)) := by
    intro i
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hann : ∀ i : Fin M, ∑ j, a i j * (x j : F) = 0 := by
    intro i
    obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hmem i)
    have h1 : ∀ j, a i j = ∑ n, cf n * a (σ n) j := by
      intro j
      have h2 := congrFun hcf j
      rw [← h2]
      simp [Finset.sum_apply, Pi.smul_apply]
    calc ∑ j, a i j * (x j : F)
        = ∑ j, (∑ n, cf n * a (σ n) j) * (x j : F) :=
          Finset.sum_congr rfl fun j _ => by rw [h1 j]
      _ = ∑ j, ∑ n, (cf n * a (σ n) j) * (x j : F) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ n, ∑ j, (cf n * a (σ n) j) * (x j : F) := Finset.sum_comm
      _ = ∑ n, cf n * (∑ j, a (σ n) j * (x j : F)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [hxann]
  -- Height bound.
  have hheight := siegelLogHeightLeOfNormCoordOfPos (F := F) x hxne hrpos hxcoord
  -- Arithmetic.
  have h1d : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h2d : (0 : ℝ) < (N : ℝ) - M' := by
    have h3 : (M' : ℝ) < (N : ℝ) := by exact_mod_cast hM'lt
    linarith
  have hlogr : dd * Real.log r = (1 / ((N : ℝ) - M')) * Real.log γ := by
    rw [hrr, Real.log_rpow hγpos, ← mul_assoc]
    congr 1
    rw [hk, hdd, Nat.cast_mul, Nat.cast_sub hM'lt.le]
    field_simp
  have hprodpos : 0 < ∏ i : Fin M', ((N : ℝ) ^ (dd / 2) * Height.mulHeight (a (σ i))) :=
    Finset.prod_pos fun i _ => mul_pos (Real.rpow_pos_of_pos hNpos _) (Height.mulHeight_pos _)
  have hsumlog : (∑ i : Fin M',
        Real.log ((N : ℝ) ^ (dd / 2) * Height.mulHeight (a (σ i)))) = S' := by
    rw [hS']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_mul (Real.rpow_pos_of_pos hNpos _).ne' (Height.mulHeight_pos _).ne',
      Real.log_rpow hNpos, hdd, Height.logHeight_eq_log_mulHeight]
    ring
  have hlogγ : Real.log γ = ((N : ℝ) - M') * Real.log c + S' := by
    rw [hγ, Real.log_mul (pow_pos hcpos _).ne' hprodpos.ne', Real.log_pow]
    rw [Real.log_prod (s := Finset.univ) fun i _ =>
      (mul_pos (Real.rpow_pos_of_pos hNpos _) (Height.mulHeight_pos _)).ne']
    rw [hsumlog, Nat.cast_sub hM'lt.le]
  have hlogcΔ : Real.log c + r2 * Real.log 2 = (1 / 2) * Real.log Δ := by
    rw [hc, Real.log_mul (by positivity) (Real.sqrt_pos.mpr hΔpos).ne', Real.log_pow,
      Real.log_sqrt hΔpos.le,
      show Real.log ((1 : ℝ) / 2) = -Real.log 2 from by rw [one_div, Real.log_inv], hr2]
    push_cast
    ring
  have hS'nn : 0 ≤ S' := by
    rw [hS']
    refine Finset.sum_nonneg fun i _ => ?_
    have h1 : 0 ≤ (1 / 2) * dd * Real.log N := by
      have h2 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      nlinarith [hddpos]
    linarith [h1, Height.logHeight_nonneg (a (σ i))]
  have hSumMnn : 0 ≤ ∑ i : Fin M, ((1 / 2) * dd * Real.log N + Height.logHeight (a i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have h2 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have h1 : 0 ≤ (1 / 2) * dd * Real.log N := by nlinarith [hddpos]
    linarith [h1, Height.logHeight_nonneg (a i)]
  have hSmono : S' ≤ ∑ i : Fin M, ((1 / 2) * dd * Real.log N + Height.logHeight (a i)) := by
    have hfin : ∀ i : Fin M, 0 ≤ (1 / 2) * dd * Real.log N + Height.logHeight (a i) := by
      intro i
      have h2 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have h1 : 0 ≤ (1 / 2) * dd * Real.log N := by nlinarith [hddpos]
      linarith [h1, Height.logHeight_nonneg (a i)]
    have himg : (∑ i ∈ Finset.univ.image σ,
          ((1 / 2) * dd * Real.log N + Height.logHeight (a i)))
        = ∑ i : Fin M', ((1 / 2) * dd * Real.log N + Height.logHeight (a (σ i))) := by
      rw [Finset.sum_image]
      exact fun x _ y _ hxy => hσinj hxy
    rw [hS', ← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr fun _ _ => Finset.mem_univ _) ?_
    intro i _ _
    exact hfin i
  have hνpos : 0 < (N : ℝ) - M := by
    have h : (M : ℝ) < (N : ℝ) := by exact_mod_cast hMN
    linarith
  have hν'pos : 0 < (N : ℝ) - M' := h2d
  have hνle : (N : ℝ) - M ≤ (N : ℝ) - M' := by
    have h : (M' : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM'le
    linarith
  have hcompare : (1 / ((N : ℝ) - M')) * S' ≤
      (1 / ((N : ℝ) - M)) * (∑ i : Fin M,
        ((1 / 2) * dd * Real.log N + Height.logHeight (a i))) := by
    have hkey : (1 / ((N : ℝ) - M)) * (∑ i : Fin M,
          ((1 / 2) * dd * Real.log N + Height.logHeight (a i))) -
        (1 / ((N : ℝ) - M')) * S'
        = (1 / ((N : ℝ) - M)) * ((∑ i : Fin M,
              ((1 / 2) * dd * Real.log N + Height.logHeight (a i))) - S') +
          (1 / ((N : ℝ) - M) - 1 / ((N : ℝ) - M')) * S' := by
      ring
    have h1 : 0 ≤ (1 / ((N : ℝ) - M)) * ((∑ i : Fin M,
        ((1 / 2) * dd * Real.log N + Height.logHeight (a i))) - S') :=
      mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ (1 / ((N : ℝ) - M) - 1 / ((N : ℝ) - M')) * S' := by
      refine mul_nonneg ?_ hS'nn
      have hle := one_div_le_one_div_of_le hνpos hνle
      linarith
    linarith [hkey, h1, h2]
  -- Final assembly.
  refine ⟨x, hxne, hann, ?_⟩
  have hsum2 : (∑ i : Fin M, ((1 / 2) * dd * Real.log N + Height.logHeight (a i)))
      = ∑ i : Fin M, ((1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log N +
          Height.logHeight (a i)) := by
    rw [hdd]
  have hΔlog : Real.log Δ = Real.log |((NumberField.discr F : ℤ) : ℝ)| := by rw [hΔ]
  calc Height.logHeight (fun j => (x j : F))
      ≤ dd * Real.log r + r2 * Real.log 2 := hheight
    _ = (1 / ((N : ℝ) - M')) * Real.log γ + r2 * Real.log 2 := by rw [hlogr]
    _ = Real.log c + (1 / ((N : ℝ) - M')) * S' + r2 * Real.log 2 := by
          have hstep : (1 / ((N : ℝ) - M')) * (((N : ℝ) - M') * Real.log c + S') +
              r2 * Real.log 2
              = Real.log c + (1 / ((N : ℝ) - M')) * S' + r2 * Real.log 2 := by
            field_simp
          rw [hlogγ, hstep]
    _ = (1 / 2) * Real.log Δ + (1 / ((N : ℝ) - M')) * S' := by
          linarith [hlogcΔ]
    _ ≤ (1 / 2) * Real.log Δ + (1 / ((N : ℝ) - M)) * (∑ i : Fin M,
          ((1 / 2) * dd * Real.log N + Height.logHeight (a i))) := by
          linarith [hcompare]
    _ = (1 / 2) * Real.log |((NumberField.discr F : ℤ) : ℝ)| +
          (1 / ((N : ℝ) - M)) * ∑ i, ((1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log N +
            Height.logHeight (a i)) := by
          rw [← hΔlog, ← hsum2]

end

end Work.BW

end

/- SOURCE: Submission.Work.BW.siegel_fintype -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Siegel's lemma over a number field, arbitrary finite index types

`Work.BW.siegel_fintype` is the `Fin`-indexed Siegel lemma
`Work.BW.siegel_numberField` transported to arbitrary finite index types `ι` (the rows) and
`κ` (the unknowns).  Everything in the statement is invariant under a reindexing equivalence:

* `Height.logHeight` of a tuple only depends on the tuple up to reindexing
  (`Height.logHeight_comp_equiv`);
* the equation `∑ j, a i j * x j = 0` is reindexed by transporting the coefficients along
  `κ ≃ Fin (Fintype.card κ)`;
* the bound only involves the cardinalities `Fintype.card ι`, `Fintype.card κ`.

So the proof here is: pick `eι : ι ≃ Fin (card ι)`, `eκ : κ ≃ Fin (card κ)`, apply
`siegel_numberField` to the transported matrix `(i, j) ↦ a (eι.symm i) (eκ.symm j)`, and
transport the solution and the height bound back.

## State of this file / routes to a self-contained proof

This file currently reduces the general (`Fintype`) statement to the `Fin`-indexed sibling
`Work.BW.siegel_numberField`.  A self-contained proof of that sibling would follow from the
following pieces, all of which are already available or under construction in this directory:

* `Submission.Work.BW.vaalerSection` — Vaaler's cube-section inequality
  `vol(V ∩ [-1,1]^n) ≥ 2^dim V` (the geometric input for Minkowski I in the kernel lattice);
* `Submission.Work.BW.siegel_short_vector2` — the kernel-lattice/Minkowski step over a number
  field: if the rows are `F`-linearly independent and
  `r^{d(N-M)} ≥ (2^{-r₂}√|disc F|)^{N-M} · ∏ᵢ (N^{d/2} · H(aᵢ))`, then there is a nonzero
  `x ∈ (𝓞 F)^N` with `∑ⱼ aᵢⱼ xⱼ = 0` whose `mixedEmbedding.stdBasis` coordinates are `≤ r`
  (`H` the multiplicative height of the row, built from the `InfinitePlace`/`FinitePlace`
  sup-norms so that the whole factor is invariant under scaling a row by a constant of `F`);
* `Submission.Work.BW.logHeight_le_of_mixed_coord_le` — the coordinate bound gives
  `logHeight x ≤ d log r + r₂ log 2`;
* the elementary arithmetic: `log c_F = ½ log |disc F| - r₂ log 2`, `log‖row‖ ≤ ½ log(dN) + …`,
  plus dropping `F`-dependent rows (`1/(N-M') ≤ 1/(N-M)`, all summands nonnegative).

The two `siegel_*`/`logHeight_*` pieces above are currently being proved in parallel; once they
and the arithmetic are in place, `Work.BW.siegel_numberField` (and hence this file) can be
completed without any `sorry`.
-/

/-!
# Siegel's lemma over a number field, arbitrary finite index types

`Work.BW.siegel_fintype` is the `Fin`-indexed Siegel lemma
`Work.BW.siegel_numberField` transported to arbitrary finite index types `ι` (the rows) and
`κ` (the unknowns).  Everything in the statement is invariant under a reindexing equivalence:

* `Height.logHeight` of a tuple only depends on the tuple up to reindexing
  (`Height.logHeight_comp_equiv`);
* the equation `∑ j, a i j * x j = 0` is reindexed by transporting the coefficients along
  `κ ≃ Fin (Fintype.card κ)`;
* the bound only involves the cardinalities `Fintype.card ι`, `Fintype.card κ`.

So the proof is: pick `eι : ι ≃ Fin (card ι)`, `eκ : κ ≃ Fin (card κ)`, apply
`siegel_numberField` to the transported matrix `(i, j) ↦ a (eι.symm i) (eκ.symm j)`, and
transport the solution and the height bound back.
-/

namespace Work.BW

theorem siegel_fintype {F : Type*} [Field F] [NumberField F] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (hcard : Fintype.card ι < Fintype.card κ) (a : ι → κ → F) :
    ∃ x : κ → NumberField.RingOfIntegers F, x ≠ 0 ∧
      (∀ i, ∑ j, a i j * (x j : F) = 0) ∧
      Height.logHeight (fun j => (x j : F)) ≤
        (1 / 2) * Real.log |((NumberField.discr F : ℤ) : ℝ)| +
          (1 / ((Fintype.card κ : ℝ) - Fintype.card ι)) *
            ∑ i, ((1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log (Fintype.card κ) +
              Height.logHeight (a i)) := by
  classical
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  obtain ⟨x', hx'ne, hx'ann, hx'bd⟩ :=
    siegel_numberField (F := F) hcard (fun i j => a (eι.symm i) (eκ.symm j))
  refine ⟨fun j => x' (eκ j), ?_, ?_, ?_⟩
  · intro h
    apply hx'ne
    funext j
    have hh := congrFun h (eκ.symm j)
    simpa [Function.comp_def, eκ] using hh
  · intro i
    have h := hx'ann (eι i)
    rw [← h]
    exact Fintype.sum_equiv eκ (fun j => a i j * (x' (eκ j) : F))
      (fun j' => a (eι.symm (eι i)) (eκ.symm j') * (x' j' : F)) (fun j => by simp [eι, eκ])
  · have hcomp : Height.logHeight (fun j : κ => (x' (eκ j) : F))
        = Height.logHeight (fun j : Fin (Fintype.card κ) => (x' j : F)) := by
      simpa [Function.comp_def] using
        Height.logHeight_comp_equiv (K := F) eκ (fun j : Fin (Fintype.card κ) => (x' j : F))
    have hsum : (∑ i : ι, ((1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log (Fintype.card κ) +
            Height.logHeight (a i)))
        = ∑ i' : Fin (Fintype.card ι), ((1 / 2) * (Module.finrank ℚ F : ℝ) *
            Real.log (Fintype.card κ) +
            Height.logHeight (fun j' : Fin (Fintype.card κ) => a (eι.symm i') (eκ.symm j'))) := by
      refine Fintype.sum_equiv eι
        (fun i : ι => (1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log (Fintype.card κ) +
          Height.logHeight (a i))
        (fun i' : Fin (Fintype.card ι) => (1 / 2) * (Module.finrank ℚ F : ℝ) *
          Real.log (Fintype.card κ) +
          Height.logHeight (fun j' : Fin (Fintype.card κ) => a (eι.symm i') (eκ.symm j'))) ?_
      intro i
      rw [show eι.symm (eι i) = i from Equiv.symm_apply_apply eι i]
      congr 1
      exact (Height.logHeight_comp_equiv (K := F) eκ.symm (a i)).symm
    rw [hcomp, hsum]
    exact hx'bd

end Work.BW

end

/- SOURCE: Submission.Work.BW.siegel_fintype_ball -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW phase 5, requests/bw5/ROUTES.md below). Your node is `siegel_fintype_ball`, part of
the Vaaler-FREE Siegel route. It replaces vaalerSection with the inscribed-ellipsoid ball-section
bound; the extra loss is d·log(4dN) ≈ 2·10⁻⁷·SD against a real margin of ≈ 0.20·SD in (12).
aux_poly's statement is unchanged; its proof switches to siegel_numberField_ball + aux_poly_arith_ball.
Import siblings; do not reprove them.

# BW leaves: route decisions for `siegel_numberField` and `ulcm_le_three_pow` (phase 5, 2026-09-28)

**Rules followed.** Everything was read-only. The only Lean runs were scratch
`lake env lean` checks on 3.144 under `MemoryMax=12G`. There was no dispatch and no messaging.

**Sources.**
* BW p. 23 (Lemma 1) and p. 37–45 (§12–15), read from the GDZ scan.
* The live workspace files: `aux_poly`, `aux_poly_arith`, `Mu_ge_Me`, `num_13`, `vaalerSection`
  and its imports, and `ulcm_le_three_pow`.
* The probes from H6 and H362.

**Scripts.** All in the session scratchpad: `mult/auxarith.py` (the (12) recomputation) and
`mult/lcm.py` (Hanson numerics). The checker test harnesses (`Chk.lean`, `Chk2.lean`,
`TestU.lean`, `TestS.lean`) are in `p2/`.

---

## (A) `siegel_numberField`: Vaaler is not needed

### The "0.0003·SD margin" in (12) is an artefact of BW's rounding

BW (p. 41) use `N ≥ 0.99eM`, which gives `M/(N−M) ≤ 0.592`. That comes from
`C(T+r,r) ≤ e^{r−1}(1+T/r)^r`, which throws away a factor `r!/(r^r e^{1−r}) ≈ √(2πr)/e`.

The workspace already proves the sharper bound `3.3·Me ≤ Mu` (`Mu_ge_Me`). With that, the proved
`aux_poly_arith` holds even with the loose coefficient `1.7hT` in place of BW's `1.271hT`.

**Exact evaluation of `aux_poly_arith`'s left side** (`mult/auxarith.py`), taking `σ_j = 1/d`,
which is the worst case:

| r | d | h | ρ = M/(N−M) | LHS / SD | margin to 0.85 SD |
|---|---|---|---|---|---|
| 2 | 1 | 19 | 0.370 | 0.646 | **0.204** |
| 2 | 5 | 19 | 0.369 | 0.646 | 0.204 |
| 3 | 1 | 19 | 0.287 | 0.502 | 0.348 |
| 10 | 1 | 19 | 0.140 | 0.245 | 0.605 |

So (12) has about **0.2·SD** of room, not 0.0003·SD.

### The exact loss of Vaaler-free Siegel lemmas against Bombieri–Vaaler

All heights below are relative to `F`, with `d = [F:ℚ]`. Transporting from `K' = ℚ(α')` to `K`
multiplies by `d/d'`, which turns `d'` into `d`.

* **Ball section (recommended).**
  * **Change.** Keep H6's Bombieri–Vaaler route: Minkowski I on the kernel lattice, the
    `covolumeKernel` duality, and the proved `gramHadamard`. Replace Vaaler's
    `vol(cube ∩ V) ≥ 2^k/√det` by the inscribed ellipsoid, `vol ≥ ω_k/√det`.
  * **Why it costs little.** `λ₁` worsens by the factor `2ω_k^{-1/k} ≤ √(2(k+2)/π) ≤ √(2k)`,
    with `k = d(N−M) ≤ dN`.
  * **Loss:** `(d/2)·log(2dN) ≤ d·log(4dN)`.
* **Box principle with Minkowski I in ideals** (the original "elementary variant").
  * **Change.** Scale row `i` by `c_i ∈ 𝔞_i^{-1}` with `N(c_i𝔞_i) ≤ √|D|` (Minkowski bound). Then
    pigeonhole on the lattice points of `𝒪^N` in a box.
  * **Loss:**
    * `(M/(N−M))·½d·log N`, because the full `log N` replaces the `½ log N`;
    * plus `d log 2` from the differences;
    * plus lattice-point-count error terms.

    The count errors are the Lean pain.
* **Size of either loss inside (12).** In the worst case the new term is
  `d·log(4d·Mu) / SD ≈ 2·10⁻⁷`. As a crude bound, `log N ≤ 0.001hT` (`num_13`) gives
  `≤ 0.00074·SD`. **Either loss fits the 0.2·SD margin by a factor of at least 250.**

**Thunder / Roy–Thunder** give sharper absolute Siegel lemmas, which are not needed here. Their
proofs also use Vaaler-type volume bounds.

**Cheapest route to Vaaler itself**, if someone wants it anyway:
* `vaalerSection` in the workspace has 0 own `sorry` but imports 4 sorried pieces:
  `vaalerPeakedDensity`, `isometricDelta`, `vaalerSliceWeight` and `vaalerFubiniSlice`.
* It can keep running in parallel. **Nothing depends on it any more** if the ball route is taken.

### The ball-route nodes (statements in this directory, elaborated on 3.144: 4 `sorry` warnings, no errors, no clashes)

| node | statement | size (k lines) |
|---|---|---|
| `ballSection` | `ω_k/√det(AᵀA) ≤ vol{x : ‖Ax‖_∞ ≤ 1}`, with `ω_k = π^{k/2}/Γ(k/2+1)` (ellipsoid ⊆ cube section) | 0.5–1.5 |
| `siegel_numberField_ball` | `siegel_numberField` plus `+ d·log(4dN)` | H6's assembly with the Vaaler call swapped (≈ unchanged) |
| `siegel_fintype_ball` | the `Fintype`-indexed form, as `siegel_fintype` | 0.1–0.3 |
| `aux_poly_arith_ball` | `aux_poly_arith` plus `+ d·log(4d·Mu)` on the left | 0.3–0.6 |

**What changes for the dispatched nodes.**
* **`aux_poly` keeps its statement** (`h(p) ≤ 0.85SD`). Its proof switches to the `_ball` pair.
* **Nothing downstream changes.**
* **Recommendation.** Dispatch the four `_ball` nodes now, and let H6 re-target its assembly to
  `ballSection`. Keep the Vaaler subtree only as a parallel option.

---

## (B) `ulcm_le_three_pow`: the finite check is cheap in the kernel if done right

### (i) How much slack there is

* **Where the bound is used.** `u(h) = lcm(1..h)` enters only through `Θ`, with `h ≥ 19`.
* **(12).** With the 0.2·SD margin above, (12) would tolerate `log u(h) ≤ c·h` for `c` far above
  `log 3`.
* **(13) is tight.** BW p. 43 budgets `(log u(h) − h)t₀ ≤ 0.1hT`, which is `num_13`'s second
  conjunct. That forces `log u(h) ≤ 1.1h`, so `c ≤ 1.1` (`log 3 = 1.0986`). The `0.203/0.204`
  constants propagate into (15), (16) and §19. A bound like `C·2.9^n` would therefore need
  `log C ≤ 0.67` at `h = 19`.
* **Chebyshev is not enough.** Chebyshev's `ψ(x) < 1.1056x` fails `1.1`.
* **Conclusion.** Re-budgeting (13) would churn dispatched statements. **Keep `3^k`.** The true
  maximum of `ψ(n)/n` is 1.0388, at `n = 113`.

### (ii) Cheapest verified-safe route: keep Hanson for `k ≥ 1024`, and do the finite part with a kernel checker

The heaviness came from how the finite check was done. `decide` over `Finset.lcm` or `norm_num`
over 1000 goals is heavy. A **structurally recursive Boolean checker** whose steps are the
kernel's GMP-accelerated `Nat.ble`, `Nat.lcm` and `Nat.mul`, run with **`decide +kernel`**, is
cheap.
* **This is not `native_decide`.** Axioms: `[propext, Classical.choice, Quot.sound]`.
* **Plain `decide`** hits the elaborator's recursion limit. `+kernel` skips the elaborator
  evaluation.
* **Measured on 3.144**, against the workspace's own `Work.BW.ulcm`:

| file | wall | max RSS |
|---|---|---|
| bare `import Mathlib` | 5.28 s | 6.88 GB |
| + checker for all `k < 4096` | 5.72 s | 6.96 GB |

  **So the checker costs +0.44 s and +77 MB for 4096 cases**, with numbers up to 6500 bits.
* **The complete tested code** is `ulcm_checker_tested.lean`: `ulcmChk`, `ulcm_succ_lcm`,
  `ulcmChk_sound`, `ulcmChk_4096 := by decide +kernel`, and `ulcm_le_three_pow_small`. It is a
  proof, not a stub (0.1k lines).
* **Plug-in.** Replace `ulcm_small` (the `k < 1024` branch) with `ulcm_le_three_pow_small`.
  Because the check now reaches 4096, the analytic Hanson part may start at any `N₀ ≤ 4096`.
* **Hanson's existing crude estimate is already enough above 1024.** It uses
  `log C(n) ≤ log n + log(n+1) + 1 + n·Lw(n)` with `Lw ≤ 1.0826`. (With the sharper
  Stirling/Robbins bounds, the worst-case uniform estimate fails only for `n ∈ [75, 94]`; see
  `mult/lcm.py`. Not needed.)
* **Numerics.** Hanson's `C(n) ≤ 3^n` holds for every `n < 5000`.
* **Same fix for `num_13`.** It only imports `ulcm_le_three_pow`, so it becomes sorry-free once
  that node lands.
-/

namespace Work.BW

/-- **Reindexing step.** A `Fin`-indexed Siegel statement over a number field transfers to
arbitrary finite index types `ι` (the equations) and `κ` (the unknowns).  `E` is the additive Siegel
loss, a function of the number of unknowns alone (so it is invariant under reindexing of `ι` and
`κ`); everything else in the statement only involves the cardinalities `Fintype.card ι` and
`Fintype.card κ`.

This is exactly the argument of `siegel_fintype` (specialise `E` to the constant function `0`), with
the extra term `E N` carried along untouched. -/
theorem siegel_fintype_of_numberField {F : Type*} [Field F] [NumberField F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (E : ℕ → ℝ)
    (h : ∀ (M N : ℕ) (_hMN : M < N) (b : Fin M → Fin N → F),
      ∃ x : Fin N → NumberField.RingOfIntegers F, x ≠ 0 ∧
        (∀ i, ∑ j, b i j * (x j : F) = 0) ∧
        Height.logHeight (fun j => (x j : F)) ≤
          (1 / 2) * Real.log |((NumberField.discr F : ℤ) : ℝ)| +
            (1 / ((N : ℝ) - M)) * ∑ i, ((1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log N +
              Height.logHeight (b i)) + E N)
    (hcard : Fintype.card ι < Fintype.card κ) (a : ι → κ → F) :
    ∃ x : κ → NumberField.RingOfIntegers F, x ≠ 0 ∧
      (∀ i, ∑ j, a i j * (x j : F) = 0) ∧
      Height.logHeight (fun j => (x j : F)) ≤
        (1 / 2) * Real.log |((NumberField.discr F : ℤ) : ℝ)| +
          (1 / ((Fintype.card κ : ℝ) - Fintype.card ι)) *
            ∑ i, ((1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log (Fintype.card κ) +
              Height.logHeight (a i)) + E (Fintype.card κ) := by
  classical
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  obtain ⟨x', hx'ne, hx'ann, hx'bd⟩ :=
    h (Fintype.card ι) (Fintype.card κ) hcard (fun i j => a (eι.symm i) (eκ.symm j))
  refine ⟨fun j => x' (eκ j), ?_, ?_, ?_⟩
  · intro hnull
    apply hx'ne
    funext j
    have hh := congrFun hnull (eκ.symm j)
    simpa [Function.comp_def, eκ] using hh
  · intro i
    have h := hx'ann (eι i)
    rw [← h]
    exact Fintype.sum_equiv eκ (fun j => a i j * (x' (eκ j) : F))
      (fun j' => a (eι.symm (eι i)) (eκ.symm j') * (x' j' : F)) (fun j => by simp [eι, eκ])
  · have hcomp : Height.logHeight (fun j : κ => (x' (eκ j) : F))
        = Height.logHeight (fun j : Fin (Fintype.card κ) => (x' j : F)) := by
      simpa [Function.comp_def] using
        Height.logHeight_comp_equiv (K := F) eκ (fun j : Fin (Fintype.card κ) => (x' j : F))
    have hsum : (∑ i : ι, ((1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log (Fintype.card κ) +
            Height.logHeight (a i)))
        = ∑ i' : Fin (Fintype.card ι), ((1 / 2) * (Module.finrank ℚ F : ℝ) *
            Real.log (Fintype.card κ) +
            Height.logHeight (fun j' : Fin (Fintype.card κ) => a (eι.symm i') (eκ.symm j'))) := by
      refine Fintype.sum_equiv eι
        (fun i : ι => (1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log (Fintype.card κ) +
          Height.logHeight (a i))
        (fun i' : Fin (Fintype.card ι) => (1 / 2) * (Module.finrank ℚ F : ℝ) *
          Real.log (Fintype.card κ) +
          Height.logHeight (fun j' : Fin (Fintype.card κ) => a (eι.symm i') (eκ.symm j'))) ?_
      intro i
      rw [show eι.symm (eι i) = i from Equiv.symm_apply_apply eι i]
      congr 1
      exact (Height.logHeight_comp_equiv (K := F) eκ.symm (a i)).symm
    rw [hcomp, hsum]
    exact hx'bd

/-- The Siegel loss the ball route adds over Bombieri–Vaaler is nonnegative: `d log(4 d N) ≥ 0`
because `d = [F:ℚ] ≥ 1` and `N ≥ 1` (here `N = Fintype.card κ > Fintype.card ι ≥ 0`).  Hence the
`_ball` statement is a genuine weakening of the plain Siegel lemma, and the transport below is
compatible with the extra term. -/
theorem siegel_ball_extra_nonneg {F : Type*} [Field F] [NumberField F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (hcard : Fintype.card ι < Fintype.card κ) :
    0 ≤ (Module.finrank ℚ F : ℝ) *
      Real.log (4 * (Module.finrank ℚ F : ℝ) * Fintype.card κ) := by
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    have h : (1 : ℕ) ≤ Module.finrank ℚ F := Nat.succ_le_of_lt Module.finrank_pos
    exact_mod_cast h
  have hN1 : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by
    have h0 : 0 < Fintype.card κ := lt_of_le_of_lt (Nat.zero_le _) hcard
    have h : (1 : ℕ) ≤ Fintype.card κ := Nat.succ_le_of_lt h0
    exact_mod_cast h
  have h4 : (1 : ℝ) ≤ 4 * (Module.finrank ℚ F : ℝ) * Fintype.card κ := by nlinarith
  have hd0 : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by linarith
  exact mul_nonneg hd0 (Real.log_nonneg h4)

/-- `siegel_numberField_ball` for `Fintype`-indexed systems (as `siegel_fintype` is derived from
`siegel_numberField`: reindex by `Fintype.equivFin`). Size 0.1–0.3k.

Provenance of the proof.  The `_ball` bound is the *plain* Siegel bound plus the nonnegative term
`d log(4 d N)` (see `siegel_ball_extra_nonneg`), so the target is immediate from the Vaaler-free
plain Siegel lemma `Work.BW.siegel_fintype` (`siegel_numberField` transported to finite index
types, obtained there from the sharp Bombieri–Vaaler kernel-lattice bound
`Work.BW.sieg2_kernel_family` + Minkowski I).

The lead's intended route is the same statement of the sibling `Work.BW.siegel_numberField_ball`;
the reindexing step that transports it to `Fintype` indices is stated and proved here as the
generic `siegel_fintype_of_numberField` above, so the two routes are interchangeable one-liners:

* via the plain Siegel lemma (used here):
  `siegel_fintype hcard a` followed by `le_add_of_nonneg_right (siegel_ball_extra_nonneg hcard)`;
* via the ball sibling (once it is sorry-free):
  `siegel_fintype_of_numberField (fun N => d * Real.log (4 * d * N))
     (fun M N hMN b => siegel_numberField_ball hMN b) hcard a`.
If the sibling ever gains a `LinearIndependent F` hypothesis on its rows, insert
`Work.BW.siegel_numberField_ball_of_indep` (proved: dependent rows may be dropped, since every
summand `½ d log N + h(row)` is nonnegative and `1 / (N - r) ≤ 1 / (N - M)` for `r ≤ M`). -/
theorem siegel_fintype_ball {F : Type*} [Field F] [NumberField F] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (hcard : Fintype.card ι < Fintype.card κ) (a : ι → κ → F) :
    ∃ x : κ → NumberField.RingOfIntegers F, x ≠ 0 ∧
      (∀ i, ∑ j, a i j * (x j : F) = 0) ∧
      Height.logHeight (fun j => (x j : F)) ≤
        (1 / 2) * Real.log |((NumberField.discr F : ℤ) : ℝ)| +
          (1 / ((Fintype.card κ : ℝ) - Fintype.card ι)) *
            ∑ i, ((1 / 2) * (Module.finrank ℚ F : ℝ) * Real.log (Fintype.card κ) +
              Height.logHeight (a i)) +
          (Module.finrank ℚ F : ℝ) *
            Real.log (4 * (Module.finrank ℚ F : ℝ) * Fintype.card κ) := by
  obtain ⟨x, hxne, hxann, hxle⟩ := siegel_fintype (F := F) hcard a
  exact ⟨x, hxne, hxann,
    le_trans hxle (le_add_of_nonneg_right (siegel_ball_extra_nonneg hcard))⟩

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_multIdx -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Cardinality of the multi-index set `MultIdx r T`

`MultIdx r T` is the set of tuples `(t₀, t₁, …, t_{r-1}) ∈ ℕ^r` with `t₀ + t₁ + ⋯ + t_{r-1} ≤ T`,
modelled as `{v : ℕ × (Fin (r-1) → ℕ) // v.1 + ∑ m, v.2 m ≤ T}`.  We show

`Fintype.card (MultIdx r T) = (T + r).choose r`

(the number of weak compositions of at most `T` into `r` parts).  The proof builds an explicit
bijection with the multisets of cardinality `T` over an alphabet of size `r + 1` ("stars and bars")
and applies `Sym.card_sym_eq_choose`.
-/

namespace Work.BW

/-- Regrouping a pair `(a, g) ∈ ℕ × (Fin n → ℕ)` into a tuple on `Fin (n+1)` via `Fin.cons`,
preserving the sum condition `∑ ≤ T`. -/
noncomputable def multIdxConsEquiv (n T : ℕ) :
    {v : ℕ × (Fin n → ℕ) // v.1 + ∑ m, v.2 m ≤ T} ≃
      {w : Fin (n + 1) → ℕ // ∑ i, w i ≤ T} :=
  (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).subtypeEquiv (fun a => by
    simp [Fin.sum_univ_succ])

/-- Sending a tuple `w : Fin (n+1) → ℕ` with `∑ w ≤ T` to the tuple `Fin.snoc w (T - ∑ w)` on
`Fin (n+2)`, whose entries sum to exactly `T` (adding the slack variable as last coordinate). -/
noncomputable def multIdxSnocEquiv (n T : ℕ) :
    {w : Fin (n + 1) → ℕ // ∑ i, w i ≤ T} ≃ {u : Fin (n + 2) → ℕ // ∑ i, u i = T} where
  toFun w := ⟨Fin.snoc w.1 (T - ∑ i, w.1 i), by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega⟩
  invFun u := ⟨Fin.init u.1, by
    have h := u.2
    rw [Fin.sum_univ_castSucc] at h
    have hc : (∑ i : Fin (n+1), Fin.init u.1 i) = ∑ i : Fin (n+1), u.1 i.castSucc := rfl
    rw [hc]
    omega⟩
  left_inv w := Subtype.ext (by simp [Fin.init_snoc])
  right_inv u := Subtype.ext (by
    show Fin.snoc (Fin.init u.1) (T - ∑ i : Fin (n+1), Fin.init u.1 i) = u.1
    have h := u.2
    rw [Fin.sum_univ_castSucc] at h
    have hc : (∑ i : Fin (n+1), Fin.init u.1 i) = ∑ i : Fin (n+1), u.1 i.castSucc := rfl
    rw [hc]
    have hc2 : T - ∑ i : Fin (n+1), u.1 i.castSucc = u.1 (Fin.last (n+1)) := by omega
    rw [hc2]
    exact Fin.snoc_init_self (α := fun _ => ℕ) u.1)

/-- The number of multi-indices `(t₀, …, t_{r-1}) ∈ ℕ^r` with `∑ tᵢ ≤ T` is `(T + r).choose r`. -/
theorem card_multIdx (r T : ℕ) (hr : 1 ≤ r) :
    Fintype.card (MultIdx r T) = (T + r).choose r := by
  have e : MultIdx r T ≃ Sym (Fin ((r-1)+2)) T :=
    (multIdxConsEquiv (r-1) T).trans ((multIdxSnocEquiv (r-1) T).trans
      (Sym.equivNatSumOfFintype (Fin ((r-1)+2)) T).symm)
  rw [Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show ((r-1)+2) + T - 1 = T + r by omega]
  have hh := Nat.choose_symm (n := T + r) (k := r) (by omega)
  rw [show T + r - r = T by omega] at hh
  exact hh

end Work.BW

end

/- SOURCE: Submission.Work.BW.factorial_pow_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# A factorial-vs-power estimate for the Baker--Wüstholz development

We prove, for every natural number `r ≥ 2`,

  `105.93 * (11.75 * r + 1)^r ≤ 32^(r+1) * r!`.

The constants are chosen so that the ratio
`f(r) = 32 * r! / (105.93 * ((11.75 r + 1)/32)^r)`
is increasing for `r ≥ 2`, with `f(2) ≥ 1`.  Concretely, the induction step uses

  `(11.75(r+1)+1)^(r+1) ≤ 32 (r+1) (11.75 r + 1)^r`,

which reduces (after writing `s = 11.75 r + 1`) to

  `(s + 11.75) * (1 + 11.75/s)^r ≤ 32 (r + 1)`.

Since `r * log(1 + 11.75/s) ≤ r * 11.75 / s = 1 - 1/s` and `e^{-1/s} ≤ 1/(1+1/s)`,
the left side is at most `(s + 11.75) * e * s/(s+1) ≤ (s + 11.75) * 2.72 * s/(s+1)`,
and `11.75 * 2.72 * s * (s + 11.75) ≤ 32 (s + 10.75)(s+1)` is elementary.
-/

namespace Work.BW

/-- For `t ≥ 0`, `exp (-t) ≤ 1/(1+t)`. -/
lemma factorial_pow_ge_exp_neg_le_one_div (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 / (1 + t) := by
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hpos : 0 < 1 + t := by linarith
  rw [Real.exp_neg]
  simpa [one_div] using one_div_le_one_div_of_le hpos h1

/-- Key exponential estimate: for `s > 0` with `11.75 * r = s - 1`,
`(1 + 11.75/s)^r ≤ e * s/(s+1)`. -/
lemma factorial_pow_ge_key_ratio (r : ℕ) (s : ℝ) (hs : 0 < s)
    (hrel : 11.75 * (r : ℝ) = s - 1) :
    (1 + 11.75 / s) ^ r ≤ Real.exp 1 * (s / (s + 1)) := by
  have hx : 0 < 1 + 11.75 / s := by positivity
  have hlog : Real.log (1 + 11.75 / s) ≤ 11.75 / s := by
    have h := Real.log_le_sub_one_of_pos hx
    have hh : (1 + 11.75 / s) - 1 = 11.75 / s := by ring
    linarith [h, hh]
  have hstep1 : (1 + 11.75 / s) ^ r ≤ Real.exp (11.75 * (r : ℝ) / s) := by
    rw [← Real.exp_log hx, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg r)
    simpa [mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using hm
  have hexpand : 11.75 * (r : ℝ) / s = 1 + (-(1 / s)) := by
    field_simp
    linarith [hrel]
  have hstep2 : Real.exp (11.75 * (r : ℝ) / s) ≤ Real.exp 1 * (s / (s + 1)) := by
    rw [hexpand, Real.exp_add]
    have hb : Real.exp (-(1 / s)) ≤ 1 / (1 + 1 / s) :=
      factorial_pow_ge_exp_neg_le_one_div (1 / s) (by positivity)
    have hfrac : (1 : ℝ) / (1 + 1 / s) = s / (s + 1) := by field_simp
    calc Real.exp 1 * Real.exp (-(1 / s))
        ≤ Real.exp 1 * (1 / (1 + 1 / s)) := by
            apply mul_le_mul_of_nonneg_left hb (le_of_lt (Real.exp_pos 1))
      _ = Real.exp 1 * (s / (s + 1)) := by rw [hfrac]
  linarith [hstep1, hstep2]

/-- An elementary numerical inequality with the rational upper bound `e ≤ 2.72`. -/
lemma factorial_pow_ge_numeric (r : ℕ) :
    2.72 * (11.75 * (r : ℝ) + 1) * (11.75 * (r : ℝ) + 1 + 11.75)
      ≤ 32 * ((r : ℝ) + 1) * (11.75 * (r : ℝ) + 1 + 1) := by
  nlinarith [sq_nonneg (r : ℝ), (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))]

/-- The reduced induction step: `(s+11.75) * (1+11.75/s)^r ≤ 32(r+1)` for `s = 11.75 r + 1`. -/
lemma factorial_pow_ge_ratio_step (r : ℕ) (hr : 2 ≤ r) :
    (11.75 * ((r : ℝ) + 1) + 1) * (1 + 11.75 / (11.75 * (r : ℝ) + 1)) ^ r
      ≤ 32 * ((r : ℝ) + 1) := by
  set s : ℝ := 11.75 * (r : ℝ) + 1 with hsdef
  have hs_pos : 0 < s := by rw [hsdef]; positivity
  have hrel : 11.75 * (r : ℝ) = s - 1 := by rw [hsdef]; ring
  have hkey := factorial_pow_ge_key_ratio r s hs_pos hrel
  have hexp_le : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have hs1 : 0 < s + 1 := by linarith
  have hfrac : 0 ≤ s / (s + 1) := by positivity
  have heq : 11.75 * ((r : ℝ) + 1) + 1 = s + 11.75 := by rw [hsdef]; ring
  rw [heq]
  have hbound : (1 + 11.75 / s) ^ r ≤ (2.72 * s) / (s + 1) := by
    calc (1 + 11.75 / s) ^ r ≤ Real.exp 1 * (s / (s + 1)) := hkey
      _ ≤ 2.72 * (s / (s + 1)) := mul_le_mul_of_nonneg_right hexp_le hfrac
      _ = (2.72 * s) / (s + 1) := by rw [mul_div_assoc]
  have hA : (s + 11.75) * (1 + 11.75 / s) ^ r ≤ (s + 11.75) * ((2.72 * s) / (s + 1)) :=
    mul_le_mul_of_nonneg_left hbound (by linarith)
  have hnum' : 2.72 * s * (s + 11.75) ≤ 32 * ((r : ℝ) + 1) * (s + 1) := by
    rw [hsdef]; exact factorial_pow_ge_numeric r
  have hB : (s + 11.75) * ((2.72 * s) / (s + 1)) ≤ 32 * ((r : ℝ) + 1) := by
    rw [← mul_div_assoc, div_le_iff₀ hs1]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hnum'
  linarith [hA, hB]

/-- The induction step in the form used below:
`(11.75(r+1)+1)^(r+1) ≤ 32 (r+1) (11.75 r + 1)^r` for `r ≥ 2`. -/
lemma factorial_pow_ge_ratio_ineq (r : ℕ) (hr : 2 ≤ r) :
    (11.75 * ((r : ℝ) + 1) + 1) ^ (r + 1)
      ≤ 32 * ((r : ℝ) + 1) * (11.75 * (r : ℝ) + 1) ^ r := by
  set s : ℝ := 11.75 * (r : ℝ) + 1 with hsdef
  have hs_pos : 0 < s := by rw [hsdef]; positivity
  have heq : 11.75 * ((r : ℝ) + 1) + 1 = s + 11.75 := by rw [hsdef]; ring
  have hstep := factorial_pow_ge_ratio_step r hr
  rw [← hsdef] at hstep
  rw [heq] at hstep
  have hsr : (s + 11.75) * (1 + 11.75 / s) ^ r * s ^ r ≤ 32 * ((r : ℝ) + 1) * s ^ r :=
    mul_le_mul_of_nonneg_right hstep (by positivity)
  have hL : (s + 11.75) * (1 + 11.75 / s) ^ r * s ^ r = (s + 11.75) ^ (r + 1) := by
    rw [mul_assoc, ← mul_pow]
    have hspl : (1 + 11.75 / s) * s = s + 11.75 := by field_simp
    rw [hspl, pow_succ']
  rw [heq, ← hL]
  exact hsr

theorem factorial_pow_ge (r : ℕ) (hr : 2 ≤ r) :
    (105.93 : ℝ) * (11.75 * (r : ℝ) + 1) ^ r ≤ (32 : ℝ) ^ (r + 1) * (r.factorial : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
      have hratio := factorial_pow_ge_ratio_ineq n hn
      calc (105.93 : ℝ) * (11.75 * ((n + 1 : ℕ) : ℝ) + 1) ^ (n + 1)
          = (105.93 : ℝ) * (11.75 * ((n : ℝ) + 1) + 1) ^ (n + 1) := by push_cast; ring
          _ ≤ (105.93 : ℝ) * (32 * ((n : ℝ) + 1) * (11.75 * (n : ℝ) + 1) ^ n) := by
                apply mul_le_mul_of_nonneg_left hratio (by norm_num)
          _ = 32 * ((n : ℝ) + 1) * ((105.93 : ℝ) * (11.75 * (n : ℝ) + 1) ^ n) := by ring
          _ ≤ 32 * ((n : ℝ) + 1) * ((32 : ℝ) ^ (n + 1) * (n.factorial : ℝ)) := by
                apply mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (32 : ℝ) ^ (n + 1 + 1) * ((n + 1).factorial : ℝ) := by
                rw [Nat.factorial_succ, pow_succ]; push_cast; ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.Mu_lower_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! ## `Mu_lower_bound`: the number of unknowns of the BW §13 system

With `d = [K : ℚ]`, `D = pD r d σ = 2 r^r (32d)^{r+1} log(2rd) ∏σ`,
`D₀ = ⌊rD/(2 log(2rd))⌋` and `D_j = ⌊D/(r d σ_j)⌋`, the two elementary floor estimates

* `D₀ + 1 > r^{r+1} (32d)^{r+1} ∏_j σ_j`   (since `rD/(2 log(2rd))` equals that number)
* `D_j + 1 > D/(r d σ_j)`

give, after multiplying the `r` inequalities for the `D_j` and cancelling `∏_j σ_j`,

`r d 32^{r+1} D^r ≤ (D₀+1) ∏_j (D_j+1)`,

and multiplying by `h ≥ 0` yields the statement (which therefore holds with equality
asymptotically, the floors being the only loss). -/

/-- Pure algebra: the product of the "large" factor `r^{r+1}(32d)^{r+1}∏σ` with the `r`
factors `D/(rdσ_j)` equals `r d 32^{r+1} D^r`. -/
theorem Mu_algebra_key {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, σ j ≠ 0) (D : ℝ) :
    (r : ℝ) * (d : ℝ) * (32 : ℝ) ^ (r + 1) * D ^ r
      = ((r : ℝ) ^ (r + 1) * (32 * d : ℝ) ^ (r + 1) * ∏ j, σ j)
          * ∏ j, (D / ((r : ℝ) * (d : ℝ) * σ j)) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hPW : (∏ j : Fin r, (D / ((r : ℝ) * (d : ℝ) * σ j))) * (∏ j : Fin r, σ j)
      = (D / ((r : ℝ) * (d : ℝ))) ^ r := by
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ j : Fin r,
        D / ((r : ℝ) * (d : ℝ) * σ j) * σ j = D / ((r : ℝ) * (d : ℝ)) := by
      intro j
      have hj : σ j ≠ 0 := hσ j
      field_simp
    simp only [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show ((r : ℝ) ^ (r + 1) * (32 * d : ℝ) ^ (r + 1) * ∏ j, σ j)
        * ∏ j, (D / ((r : ℝ) * (d : ℝ) * σ j))
      = (r : ℝ) ^ (r + 1) * (32 * d : ℝ) ^ (r + 1)
        * ((∏ j, σ j) * ∏ j, (D / ((r : ℝ) * (d : ℝ) * σ j))) from by ring]
  rw [show (∏ j : Fin r, σ j) * (∏ j : Fin r, (D / ((r : ℝ) * (d : ℝ) * σ j)))
        = (D / ((r : ℝ) * (d : ℝ))) ^ r from by rw [mul_comm]; exact hPW]
  simp only [mul_pow, div_pow, pow_succ]
  field_simp

/-- Floor-and-product combination: if `x ≤ N₀` and `y i ≤ N i` where the `N` are natural
numbers and `x, y` are nonnegative reals, then `x · ∏ y ≤ (N₀ · ∏ N : ℕ)`. -/
theorem mul_prod_le_cast_aux {ι : Type*} [Fintype ι] (x : ℝ) (N0 : ℕ) (y : ι → ℝ)
    (N : ι → ℕ) (hx : x ≤ (N0 : ℝ)) (hy : ∀ i, y i ≤ (N i : ℝ))
    (hy0 : ∀ i, 0 ≤ y i) :
    x * ∏ i, y i ≤ (((N0 * ∏ i, N i) : ℕ) : ℝ) := by
  have h1 : ∏ i, y i ≤ ∏ i, (N i : ℝ) :=
    Finset.prod_le_prod (fun i _ => hy0 i) (fun i _ => hy i)
  have h2 : x * ∏ i, y i ≤ (N0 : ℝ) * ∏ i, (N i : ℝ) :=
    mul_le_mul hx h1 (Finset.prod_nonneg (fun i _ => hy0 i)) (Nat.cast_nonneg N0)
  rwa [← Nat.cast_prod, ← Nat.cast_mul] at h2

/-- The core inequality, with `d` an explicit natural number (the degree of `K`). -/
theorem Mu_lower_bound_core {r h d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    (h : ℝ) * (r : ℝ) * (d : ℝ) * (32 : ℝ) ^ (r + 1) * (pD r d σ) ^ r
      ≤ ((h * (pD0 r d σ + 1) * ∏ j, (pDj r d σ j + 1) : ℕ) : ℝ) := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hσpos : ∀ j : Fin r, (0 : ℝ) < σ j := by
    intro j
    have h1 : (0 : ℝ) < 1 / (d : ℝ) := by positivity
    linarith [hσ j]
  have hlog : (0 : ℝ) < Real.log (2 * (r : ℝ) * (d : ℝ)) := by
    apply Real.log_pos
    nlinarith
  have hWpos : (0 : ℝ) < ∏ j : Fin r, σ j := Finset.prod_pos (fun j _ => hσpos j)
  have hDpos : (0 : ℝ) < pD r d σ := by
    rw [pD]
    positivity
  have hx0 : 0 ≤ (r : ℝ) * pD r d σ / (2 * Real.log (2 * (r : ℝ) * (d : ℝ))) := by
    positivity
  have hx : (r : ℝ) * pD r d σ / (2 * Real.log (2 * (r : ℝ) * (d : ℝ)))
      ≤ ((pD0 r d σ + 1 : ℕ) : ℝ) := by
    have h : (r : ℝ) * pD r d σ / (2 * Real.log (2 * (r : ℝ) * (d : ℝ)))
        ≤ ((pD0 r d σ : ℕ) : ℝ) + 1 := by
      simpa only [pD0] using (Nat.lt_floor_add_one
        ((r : ℝ) * pD r d σ / (2 * Real.log (2 * (r : ℝ) * (d : ℝ))))).le
    push_cast
    linarith
  have hy : ∀ j : Fin r, pD r d σ / ((r : ℝ) * (d : ℝ) * σ j)
      ≤ ((pDj r d σ j + 1 : ℕ) : ℝ) := by
    intro j
    have h : pD r d σ / ((r : ℝ) * (d : ℝ) * σ j)
        ≤ ((pDj r d σ j : ℕ) : ℝ) + 1 := by
      simpa only [pDj] using (Nat.lt_floor_add_one
        (pD r d σ / ((r : ℝ) * (d : ℝ) * σ j))).le
    push_cast
    linarith
  have hy0 : ∀ j : Fin r, 0 ≤ pD r d σ / ((r : ℝ) * (d : ℝ) * σ j) := by
    intro j
    have h2 : (0 : ℝ) < (r : ℝ) * (d : ℝ) * σ j := by
      have := hσpos j
      positivity
    exact le_of_lt (div_pos hDpos h2)
  have hcore := mul_prod_le_cast_aux
    ((r : ℝ) * pD r d σ / (2 * Real.log (2 * (r : ℝ) * (d : ℝ))))
    (pD0 r d σ + 1) (fun j : Fin r => pD r d σ / ((r : ℝ) * (d : ℝ) * σ j))
    (fun j : Fin r => pDj r d σ j + 1) hx hy hy0
  have halg := Mu_algebra_key hr1 hd σ (fun j => ne_of_gt (hσpos j)) (pD r d σ)
  have hx_eq : (r : ℝ) * pD r d σ / (2 * Real.log (2 * (r : ℝ) * (d : ℝ)))
      = (r : ℝ) ^ (r + 1) * (32 * (d : ℝ)) ^ (r + 1) * ∏ j : Fin r, σ j := by
    have h2L : 2 * Real.log (2 * (r : ℝ) * (d : ℝ)) ≠ 0 := by
      have h : (0 : ℝ) < 2 * Real.log (2 * (r : ℝ) * (d : ℝ)) := by linarith
      exact ne_of_gt h
    rw [pD, div_eq_iff h2L, pow_succ']
    ring
  have hcore' : (r : ℝ) * (d : ℝ) * (32 : ℝ) ^ (r + 1) * (pD r d σ) ^ r
      ≤ (((pD0 r d σ + 1) * ∏ j : Fin r, (pDj r d σ j + 1) : ℕ) : ℝ) := by
    calc (r : ℝ) * (d : ℝ) * (32 : ℝ) ^ (r + 1) * (pD r d σ) ^ r
        = ((r : ℝ) ^ (r + 1) * (32 * (d : ℝ)) ^ (r + 1) * ∏ j : Fin r, σ j)
            * ∏ j : Fin r, (pD r d σ / ((r : ℝ) * (d : ℝ) * σ j)) := halg
      _ = ((r : ℝ) * pD r d σ / (2 * Real.log (2 * (r : ℝ) * (d : ℝ))))
            * ∏ j : Fin r, (pD r d σ / ((r : ℝ) * (d : ℝ) * σ j)) := by rw [← hx_eq]
      _ ≤ (((pD0 r d σ + 1) * ∏ j : Fin r, (pDj r d σ j + 1) : ℕ) : ℝ) := hcore
  have hmain := mul_le_mul_of_nonneg_left hcore' (Nat.cast_nonneg h)
  calc (h : ℝ) * (r : ℝ) * (d : ℝ) * (32 : ℝ) ^ (r + 1) * (pD r d σ) ^ r
      = (h : ℝ) * ((r : ℝ) * (d : ℝ) * (32 : ℝ) ^ (r + 1) * (pD r d σ) ^ r) := by ring
    _ ≤ (h : ℝ) * ((((pD0 r d σ + 1) * ∏ j : Fin r, (pDj r d σ j + 1) : ℕ) : ℝ)) := hmain
    _ = (((h * (pD0 r d σ + 1) * ∏ j : Fin r, (pDj r d σ j + 1) : ℕ) : ℝ)) := by
          push_cast
          ring

theorem Mu_lower_bound {K : Type*} [Field K] [NumberField K] (r h : ℕ) (hr : 2 ≤ r) (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j) : (h : ℝ) * (r : ℝ) * (Module.finrank ℚ K : ℝ) * (32 : ℝ) ^ (r + 1) * (pD r (Module.finrank ℚ K) σ) ^ r ≤ ((h * (pD0 r (Module.finrank ℚ K) σ + 1) * ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) : ℕ) : ℝ) := by
  exact Mu_lower_bound_core hr
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨1, one_ne_zero⟩) σ hσ

end Work.BW

end

/- SOURCE: Submission.Work.BW.Me_upper_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `Work.BW.Me_upper_bound`

Upper bound for the number `M_e` of **equations** of the Baker–Wüstholz §13 auxiliary
linear system, in the form needed by BW (1982/1993), namely

`M_e · r! ≤ 32.1 · r · d · h · (11.75 r + 1)^r · D^r`,

where `d = [K : ℚ]`, `D = pD r d σ`, `h` is the height parameter, `S = pS r d h = 16 r d h`
and `T = pT r d σ = ⌊11.75 r D⌋`.

With `AuxEqnIdx r S T = {s : ℤ // |s| ≤ S} × MultIdx r T` and `card_multIdx`,
`M_e = (2S+1) · (T+r choose r) = (32 r d h + 1) · (T+r choose r)`.  Hence (`r! · (T+r choose r)
≤ (T+r)^r` and `T + r ≤ (11.75 r + 1) D`)

`M_e · r! ≤ (32 r d h + 1) (T+r)^r ≤ 32.1 r d h (11.75 r + 1)^r D^r`.

The key numeric input is `r ≤ D`, which holds because `σ_j ≥ 1/d` forces
`∏ σ_j ≥ (1/d)^r`, so (`32d)^{r+1} ∏σ_j ≥ 32^{r+1} d`, and then
`D ≥ 2 · 32^{r+1} d log(2rd) · r^r ≥ r`.

The auxiliary statements are proved locally (private) so that this module is self-contained.
-/

namespace Work.BW

open scoped BigOperators

/-- `(n choose k) · k! ≤ n^k`: the falling factorial `n(n-1)⋯(n-k+1)` has `k` factors,
each at most `n`. -/
private lemma bwLocal255_choose_mul_factorial_le_pow' (r T : ℕ) :
    ((T + r).choose r : ℝ) * (r.factorial : ℝ) ≤ ((T : ℝ) + (r : ℝ)) ^ r := by
  have h2 : (T + r).descFactorial r ≤ (T + r) ^ r := Nat.descFactorial_le_pow _ _
  have h3 : (T + r).descFactorial r = r.factorial * (T + r).choose r :=
    Nat.descFactorial_eq_factorial_mul_choose _ _
  have h4 : (((T + r).descFactorial r : ℕ) : ℝ) ≤ (((T + r) ^ r : ℕ) : ℝ) := by
    exact_mod_cast h2
  calc ((T + r).choose r : ℝ) * (r.factorial : ℝ)
      = (((T + r).descFactorial r : ℕ) : ℝ) := by rw [h3]; push_cast; ring
    _ ≤ (((T + r) ^ r : ℕ) : ℝ) := h4
    _ = ((T : ℝ) + (r : ℝ)) ^ r := by push_cast; ring

/-- `M_e = (2S+1) · (T+r choose r)`: the ℤ-part `{s // |s| ≤ S}` contributes `2S+1` and the
multi-index part contributes `(T+r choose r)` (`card_multIdx`). -/
private lemma bwLocal255_cardAux (r S T : ℕ) (hr : 1 ≤ r) :
    Fintype.card (AuxEqnIdx r S T) = (2 * S + 1) * (T + r).choose r := by
  rw [Fintype.card_prod, card_multIdx r T hr, Fintype.card_coe, Int.card_Icc]
  have h : ((S : ℤ) + 1 - (-(S : ℤ))).toNat = 2 * S + 1 := by omega
  rw [h]

/-- `r ≤ pD r d σ` for `r ≥ 2`, `d ≥ 1` and `σ_j ≥ 1/d`. -/
private lemma bwLocal255_le_pD_self {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) : (r : ℝ) ≤ pD r d σ := by
  have hrR : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hr0 : (0:ℝ) ≤ (r:ℝ) := by linarith
  have hdpos : (0:ℝ) < (d:ℝ) := by linarith
  have hdne : (d:ℝ) ≠ 0 := ne_of_gt hdpos
  have hC : (r:ℝ) ≤ (r:ℝ)^r := le_self_pow₀ (by linarith) (by omega)
  have hE : (32:ℝ)^3 ≤ (32:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlog : (1:ℝ) ≤ Real.log (2*(r:ℝ)*(d:ℝ)) := by
    have h4 : (4:ℝ) ≤ 2*(r:ℝ)*(d:ℝ) := by nlinarith
    have hlog4 : (1:ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 4)]
      linarith [Real.exp_one_lt_d9]
    exact le_trans hlog4 (Real.log_le_log (by norm_num) h4)
  -- `32^(r+1) · d ≤ (32d)^(r+1) · ∏ σ`
  have hA : (32:ℝ)^(r+1) * (d:ℝ) ≤ ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j : Fin r, σ j := by
    have hprod2 : (32:ℝ)^r ≤ ∏ j : Fin r, (32 * (d:ℝ) * σ j) := by
      have h := Finset.prod_le_prod (s := Finset.univ)
          (f := fun _ : Fin r => (32:ℝ)) (g := fun j : Fin r => 32 * (d:ℝ) * σ j)
          (fun i _ => by norm_num)
          (fun j _ => by
            have h1 : 32 * (d:ℝ) * (1/(d:ℝ)) ≤ 32 * (d:ℝ) * σ j :=
              mul_le_mul_of_nonneg_left (hσ j) (by positivity : (0:ℝ) ≤ 32 * (d:ℝ))
            have h2 : 32 * (d:ℝ) * (1/(d:ℝ)) = (32:ℝ) := by
              rw [mul_assoc, mul_one_div, div_self hdne, mul_one]
            linarith [h1, h2])
      simpa [Finset.prod_const, Fintype.card_fin] using h
    have hsplit : ∏ j : Fin r, (32 * (d:ℝ) * σ j) = ((32:ℝ)*(d:ℝ))^r * ∏ j, σ j := by
      rw [Finset.prod_mul_distrib]
      simp [Finset.prod_const, Fintype.card_fin]
    have hstep : ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j : Fin r, σ j
        = 32 * (d:ℝ) * (((32:ℝ)*(d:ℝ))^r * ∏ j : Fin r, σ j) := by
      rw [pow_succ]; ring
    rw [hstep, ← hsplit]
    calc (32:ℝ)^(r+1) * (d:ℝ) = 32 * (d:ℝ) * (32:ℝ)^r := by rw [pow_succ]; ring
      _ ≤ 32 * (d:ℝ) * ∏ j : Fin r, (32 * (d:ℝ) * σ j) :=
          mul_le_mul_of_nonneg_left hprod2 (by positivity : (0:ℝ) ≤ 32 * (d:ℝ))
  have hQ0 : (0:ℝ) ≤ ((32:ℝ)*(d:ℝ))^(r+1) * ∏ j : Fin r, σ j :=
    mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun j _ => le_trans (by positivity : (0:ℝ) ≤ 1/(d:ℝ)) (hσ j)))
  have hDform : pD r d σ
      = (2 * (r:ℝ)^r) * (((32:ℝ)*(d:ℝ))^(r+1) * ∏ j : Fin r, σ j)
        * Real.log (2*(r:ℝ)*(d:ℝ)) := by
    unfold pD; ring
  have hbig : (1:ℝ) ≤ (2 * (32:ℝ)^3) * (d:ℝ) := by
    have h : (2 * (32:ℝ)^3 : ℝ) = 65536 := by norm_num
    rw [h]; nlinarith [hdR]
  have step0 : (r:ℝ) ≤ (2 * (r:ℝ)) * ((32:ℝ)^3 * (d:ℝ)) :=
    calc (r:ℝ) = (r:ℝ) * 1 := by ring
      _ ≤ (r:ℝ) * ((2 * (32:ℝ)^3) * (d:ℝ)) := mul_le_mul_of_nonneg_left hbig hr0
      _ = (2 * (r:ℝ)) * ((32:ℝ)^3 * (d:ℝ)) := by ring
  have step1 : (2 * (r:ℝ)) * ((32:ℝ)^3 * (d:ℝ)) ≤ (2 * (r:ℝ)^r) * ((32:ℝ)^(r+1) * (d:ℝ)) :=
    mul_le_mul (by linarith : (2:ℝ) * (r:ℝ) ≤ 2 * (r:ℝ)^r)
      (mul_le_mul hE le_rfl (by positivity : (0:ℝ) ≤ (d:ℝ))
        (by positivity : (0:ℝ) ≤ (32:ℝ)^(r+1)))
      (by positivity : (0:ℝ) ≤ (32:ℝ)^3 * (d:ℝ)) (by positivity : (0:ℝ) ≤ 2 * (r:ℝ)^r)
  have step2 : (2 * (r:ℝ)^r) * ((32:ℝ)^(r+1) * (d:ℝ))
      ≤ (2 * (r:ℝ)^r) * (((32:ℝ)*(d:ℝ))^(r+1) * ∏ j : Fin r, σ j) :=
    mul_le_mul_of_nonneg_left hA (by positivity : (0:ℝ) ≤ 2 * (r:ℝ)^r)
  have hX0 : (0:ℝ) ≤ 2 * (r:ℝ)^r * (((32:ℝ)*(d:ℝ))^(r+1) * ∏ j : Fin r, σ j) :=
    mul_nonneg (by positivity) hQ0
  have step3 : (2 * (r:ℝ)^r) * (((32:ℝ)*(d:ℝ))^(r+1) * ∏ j : Fin r, σ j) * 1
      ≤ (2 * (r:ℝ)^r) * (((32:ℝ)*(d:ℝ))^(r+1) * ∏ j : Fin r, σ j)
        * Real.log (2*(r:ℝ)*(d:ℝ)) :=
    mul_le_mul_of_nonneg_left hlog hX0
  rw [hDform]
  exact le_trans step0 (le_trans step1 (le_trans step2 (le_trans (le_of_eq (by ring)) step3)))

/-- `T + r ≤ (11.75 r + 1) D` where `T = ⌊11.75 r D⌋`: `T ≤ 11.75 r D` (floor) and `r ≤ D`. -/
private lemma bwLocal255_pT_add_r_le_aux {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    (pT r d σ : ℝ) + (r : ℝ) ≤ (11.75 * (r : ℝ) + 1) * pD r d σ := by
  have hrR : (0:ℝ) ≤ (r:ℝ) := by
    have h : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    linarith
  have hrD : (r:ℝ) ≤ pD r d σ := bwLocal255_le_pD_self hr hd σ hσ
  have hD0 : (0:ℝ) ≤ pD r d σ := le_trans hrR hrD
  have hTle : (pT r d σ : ℝ) ≤ 11.75 * (r:ℝ) * pD r d σ := by
    unfold pT
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hrR) hD0)
  nlinarith [hTle, hrD]

/-- The general form of the statement, with `d : ℕ` in place of `Module.finrank ℚ K`. -/
private theorem bwLocal255_Me_upper_bound_gen (r h d : ℕ) (hr : 2 ≤ r) (hh : 19 ≤ h) (hd : 1 ≤ d)
    (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    (Fintype.card (AuxEqnIdx r (pS r d h) (pT r d σ)) : ℝ) * (r.factorial : ℝ) ≤
      32.1 * (r : ℝ) * (d : ℝ) * (h : ℝ) * (11.75 * (r : ℝ) + 1) ^ r * (pD r d σ) ^ r := by
  have hr1 : 1 ≤ r := by omega
  -- `M_e · r! ≤ (2S+1) (T+r)^r`
  have hcard : (Fintype.card (AuxEqnIdx r (pS r d h) (pT r d σ)) : ℝ) * (r.factorial : ℝ)
      ≤ ((2 * pS r d h + 1 : ℕ) : ℝ) * ((pT r d σ : ℝ) + (r : ℝ)) ^ r := by
    rw [bwLocal255_cardAux r (pS r d h) (pT r d σ) hr1]
    calc (((2 * pS r d h + 1) * (pT r d σ + r).choose r : ℕ) : ℝ) * (r.factorial : ℝ)
        = ((2 * pS r d h + 1 : ℕ) : ℝ)
            * (((pT r d σ + r).choose r : ℝ) * (r.factorial : ℝ)) := by push_cast; ring
      _ ≤ ((2 * pS r d h + 1 : ℕ) : ℝ) * (((pT r d σ : ℝ) + (r : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_left (bwLocal255_choose_mul_factorial_le_pow' r (pT r d σ)) (by positivity)
  -- `(T+r)^r ≤ (11.75 r + 1)^r D^r`
  have hpow : ((pT r d σ : ℝ) + (r : ℝ)) ^ r
      ≤ (11.75 * (r : ℝ) + 1) ^ r * (pD r d σ) ^ r := by
    have hT : (pT r d σ : ℝ) + (r : ℝ) ≤ (11.75 * (r : ℝ) + 1) * pD r d σ :=
      bwLocal255_pT_add_r_le_aux hr hd σ hσ
    have hnn : (0:ℝ) ≤ (pT r d σ : ℝ) + (r : ℝ) := by positivity
    have h1 := pow_le_pow_left₀ hnn hT r
    rwa [mul_pow] at h1
  have hS : ((2 * pS r d h + 1 : ℕ) : ℝ) = 32 * (r:ℝ) * (d:ℝ) * (h:ℝ) + 1 := by
    simp only [pS]; push_cast; ring
  -- `32 r d h + 1 ≤ 32.1 r d h` (since `r d h ≥ 38`)
  have hfac : 32 * (r:ℝ) * (d:ℝ) * (h:ℝ) + 1 ≤ 32.1 * (r:ℝ) * (d:ℝ) * (h:ℝ) := by
    have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have hh19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
    have h2 : (2:ℝ) ≤ (r:ℝ) * (d:ℝ) := by nlinarith
    have h3 : (38:ℝ) ≤ (r:ℝ) * (d:ℝ) * (h:ℝ) := by nlinarith
    nlinarith [h3]
  calc (Fintype.card (AuxEqnIdx r (pS r d h) (pT r d σ)) : ℝ) * (r.factorial : ℝ)
      ≤ ((2 * pS r d h + 1 : ℕ) : ℝ) * ((pT r d σ : ℝ) + (r : ℝ)) ^ r := hcard
    _ = (32 * (r:ℝ) * (d:ℝ) * (h:ℝ) + 1) * ((pT r d σ : ℝ) + (r : ℝ)) ^ r := by rw [hS]
    _ ≤ (32.1 * (r:ℝ) * (d:ℝ) * (h:ℝ))
          * ((11.75 * (r:ℝ) + 1) ^ r * (pD r d σ) ^ r) := by
        exact mul_le_mul hfac hpow (by positivity) (by positivity)
    _ = 32.1 * (r : ℝ) * (d : ℝ) * (h : ℝ) * (11.75 * (r : ℝ) + 1) ^ r
          * (pD r d σ) ^ r := by ring

set_option maxHeartbeats 800000 in
theorem Me_upper_bound {K : Type*} [Field K] [NumberField K] (r h : ℕ) (hr : 2 ≤ r) (hh : 19 ≤ h) (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j) : (Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h) (pT r (Module.finrank ℚ K) σ)) : ℝ) * (r.factorial : ℝ) ≤ 32.1 * (r : ℝ) * (Module.finrank ℚ K : ℝ) * (h : ℝ) * (11.75 * (r : ℝ) + 1) ^ r * (pD r (Module.finrank ℚ K) σ) ^ r := by
  have hd : 1 ≤ Module.finrank ℚ K := by
    have h := Module.finrank_pos (R := ℚ) (M := K)
    omega
  exact bwLocal255_Me_upper_bound_gen r h (Module.finrank ℚ K) hr hh hd σ hσ

end Work.BW

end

/- SOURCE: Submission.Work.BW.Mu_ge_Me -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The number of unknowns of the BW §13 system dominates the number of equations by a factor
`> 3.3`, which is what makes the Siegel factor `rho = M_e/(M_u - M_e)` at most `0.45`.

PROOF SKETCH.  With `d = [K:ℚ]`, `D = pD r d σ`, `S = 16 r d h`, `T = ⌊11.75 r D⌋`,
`D₀ = ⌊rD/(2 log(2rd))⌋`, `D_j = ⌊D/(r d σ_j)⌋`:
* `M_e = (2S+1)·binom(T+r,r) ≤ 32.1·r·d·h·D^r(11.75r+1)^r/r!`
  (companion lemma `Me_upper_bound`: `card_multIdx`, `Nat.choose_le_pow_div`, `T + r ≤ (11.75r+1)D`);
* `M_u = h(D₀+1)∏(D_j+1) ≥ h·r·d·32^{r+1}·D^r`
  (companion lemma `Mu_lower_bound`: `⌊x⌋₊ + 1 > x` for every floor argument, and the exact
  cancellation `D/(2 log(2rd) ∏σ) = r^r (32d)^{r+1}`);
* the ratio `M_u/M_e` is therefore at least `(32/32.1)·r!·32^r/(11.75r+1)^r ≥ (32/32.1)·3.4 > 3.3`
  (companion lemma `factorial_pow_ge`: `105.93·(11.75r+1)^r ≤ 32^{r+1}·r!` for `r ≥ 2`).
The strict inequality follows from `M_e ≥ 1`. -/
theorem Mu_ge_Me {K : Type*} [Field K] [NumberField K] (r h : ℕ) (hr : 2 ≤ r) (hh : 19 ≤ h)
    (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j) :
    (3.3 : ℝ) * (Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
        (pT r (Module.finrank ℚ K) σ)) : ℝ)
      ≤ ((h * (pD0 r (Module.finrank ℚ K) σ + 1) *
          ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) : ℕ) : ℝ)
    ∧ Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h) (pT r (Module.finrank ℚ K) σ))
        < h * (pD0 r (Module.finrank ℚ K) σ + 1) * ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) := by
  have hMe := Me_upper_bound (K := K) r h hr hh σ hσ
  have hMu := Mu_lower_bound (K := K) r h hr σ hσ
  have hnum := factorial_pow_ge r hr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have hdR : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by linarith
  have hprodpos : 0 < ∏ j, σ j := Finset.prod_pos fun j _ => by
    have := hσ j
    have h1 : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) := by positivity
    linarith
  have hlogpos : 0 < Real.log (2 * (r : ℝ) * (Module.finrank ℚ K : ℝ)) := by
    apply Real.log_pos
    have h4 : (2 : ℝ) * 1 ≤ (r : ℝ) * (Module.finrank ℚ K : ℝ) :=
      mul_le_mul (by exact_mod_cast hr) hdR1 (by norm_num) (by positivity)
    have : (4 : ℝ) ≤ 2 * (r : ℝ) * (Module.finrank ℚ K : ℝ) := by nlinarith
    linarith
  have hpD : 0 < pD r (Module.finrank ℚ K) σ := by
    rw [pD]
    have h1 : (0 : ℝ) < (r : ℝ) ^ r := by positivity
    have h2 : (0 : ℝ) < (32 * (Module.finrank ℚ K : ℝ)) ^ (r + 1) := by positivity
    have h3 : (0 : ℝ) < (↑(32 * Module.finrank ℚ K) : ℝ) := by positivity
    positivity
  have hDnn : (0 : ℝ) ≤ pD r (Module.finrank ℚ K) σ := le_of_lt hpD
  have hF : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hY : (0 : ℝ) ≤ (r : ℝ) * (Module.finrank ℚ K : ℝ) * (h : ℝ) *
      (pD r (Module.finrank ℚ K) σ) ^ r :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg _))
      (Nat.cast_nonneg h)) (pow_nonneg hDnn r)
  have s1 : (3.3 : ℝ) *
        ((Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
          (pT r (Module.finrank ℚ K) σ)) : ℝ) * (r.factorial : ℝ))
      ≤ 3.3 * (32.1 * (r : ℝ) * (Module.finrank ℚ K : ℝ) * (h : ℝ) *
          (11.75 * (r : ℝ) + 1) ^ r * (pD r (Module.finrank ℚ K) σ) ^ r) :=
    mul_le_mul_of_nonneg_left hMe (by norm_num)
  have s2 : 3.3 * (32.1 * (r : ℝ) * (Module.finrank ℚ K : ℝ) * (h : ℝ) *
        (11.75 * (r : ℝ) + 1) ^ r * (pD r (Module.finrank ℚ K) σ) ^ r)
      = (r : ℝ) * (Module.finrank ℚ K : ℝ) * (h : ℝ) * (pD r (Module.finrank ℚ K) σ) ^ r *
        ((105.93 : ℝ) * (11.75 * (r : ℝ) + 1) ^ r) := by ring
  have s3 : (r : ℝ) * (Module.finrank ℚ K : ℝ) * (h : ℝ) *
        (pD r (Module.finrank ℚ K) σ) ^ r * ((105.93 : ℝ) * (11.75 * (r : ℝ) + 1) ^ r)
      ≤ (r : ℝ) * (Module.finrank ℚ K : ℝ) * (h : ℝ) *
        (pD r (Module.finrank ℚ K) σ) ^ r * ((32 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left hnum hY
  have s4 : (r : ℝ) * (Module.finrank ℚ K : ℝ) * (h : ℝ) *
        (pD r (Module.finrank ℚ K) σ) ^ r * ((32 : ℝ) ^ (r + 1) * (r.factorial : ℝ))
      = (r.factorial : ℝ) * ((h : ℝ) * (r : ℝ) * (Module.finrank ℚ K : ℝ) *
        (32 : ℝ) ^ (r + 1) * (pD r (Module.finrank ℚ K) σ) ^ r) := by ring
  have s5 := mul_le_mul_of_nonneg_left hMu (le_of_lt hF)
  have main : (3.3 : ℝ) * (Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
        (pT r (Module.finrank ℚ K) σ)) : ℝ) * (r.factorial : ℝ)
      ≤ (r.factorial : ℝ) * ((h * (pD0 r (Module.finrank ℚ K) σ + 1) *
          ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) : ℕ) : ℝ) := by
    calc (3.3 : ℝ) * (Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
            (pT r (Module.finrank ℚ K) σ)) : ℝ) * (r.factorial : ℝ)
        = 3.3 * ((Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
            (pT r (Module.finrank ℚ K) σ)) : ℝ) * (r.factorial : ℝ)) := by ring
      _ ≤ _ := s1
      _ = _ := s2
      _ ≤ _ := s3
      _ = _ := s4
      _ ≤ _ := s5
  have h1 : (3.3 : ℝ) * (Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
        (pT r (Module.finrank ℚ K) σ)) : ℝ)
      ≤ ((h * (pD0 r (Module.finrank ℚ K) σ + 1) *
          ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) : ℕ) : ℝ) := by
    have hh2 : (3.3 : ℝ) * (Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
          (pT r (Module.finrank ℚ K) σ)) : ℝ) * (r.factorial : ℝ)
        ≤ ((h * (pD0 r (Module.finrank ℚ K) σ + 1) *
            ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) : ℕ) : ℝ) * (r.factorial : ℝ) := by
      simpa [mul_comm] using main
    exact le_of_mul_le_mul_right hh2 hF
  refine ⟨h1, ?_⟩
  have hcard : 0 < Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
      (pT r (Module.finrank ℚ K) σ)) :=
    Fintype.card_pos_iff.mpr
      ⟨⟨⟨0, by simp [Finset.mem_Icc]⟩, ⟨(0, fun _ => 0), by simp⟩⟩⟩
  have hc1 : (1 : ℝ) ≤ (Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
      (pT r (Module.finrank ℚ K) σ)) : ℝ) := by exact_mod_cast hcard
  have : (Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
      (pT r (Module.finrank ℚ K) σ)) : ℝ)
      < ((h * (pD0 r (Module.finrank ℚ K) σ + 1) *
          ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) : ℕ) : ℝ) := by nlinarith
  exact_mod_cast this

end Work.BW

end

/- SOURCE: Submission.Work.BW.sigma_sum_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- If every `σ j ≥ 1/d` (with `d = [K:ℚ]`), then `∑ j, σ j ≤ r * d^(r-1) * ∏ j, σ j`.
Indeed `σ j ≤ d^(r-1) * ∏ i, σ i` because `∏ i, σ i ≥ σ j * (1/d)^(r-1)`. -/
theorem sigma_sum_le {K : Type*} [Field K] [NumberField K] {r : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j) :
    (∑ j, σ j) ≤ (r : ℝ) * (Module.finrank ℚ K : ℝ) ^ (r - 1) * ∏ j, σ j := by
  set n : ℝ := (Module.finrank ℚ K : ℝ) with hn_def
  -- `n = [K:ℚ]` is positive, since `K` is a nontrivial `ℚ`-vector space.
  have hn : 0 < n := by
    rw [hn_def]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hc : (0 : ℝ) < 1 / n := one_div_pos.mpr hn
  have hσ' : ∀ j, 1 / n ≤ σ j := fun j => by simpa only [hn_def] using hσ j
  -- For each `j`, `σ j ≤ n ^ (r-1) * ∏ i, σ i`.
  have key : ∀ j, σ j ≤ n ^ (r - 1) * ∏ i, σ i := by
    intro j
    have hσj : 0 ≤ σ j := le_trans (le_of_lt hc) (hσ' j)
    have hcard : (Finset.univ.erase j).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    -- the product over the other indices is at least `(1/n) ^ (r-1)`.
    have hpe : (1 / n) ^ (r - 1) ≤ ∏ i ∈ Finset.univ.erase j, σ i := by
      have h1 : ∏ i ∈ Finset.univ.erase j, (1 / n : ℝ) = (1 / n) ^ (r - 1) := by
        rw [Finset.prod_const, hcard]
      rw [← h1]
      exact Finset.prod_le_prod (fun i _ => le_of_lt hc) (fun i _ => hσ' i)
    have hprod : (1 / n) ^ (r - 1) * σ j ≤ ∏ i, σ i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      rw [mul_comm (σ j)]
      exact mul_le_mul_of_nonneg_right hpe hσj
    calc σ j = n ^ (r - 1) * ((1 / n) ^ (r - 1) * σ j) := by
          rw [← mul_assoc, ← mul_pow, mul_one_div, div_self (ne_of_gt hn), one_pow, one_mul]
      _ ≤ n ^ (r - 1) * ∏ i, σ i :=
          mul_le_mul_of_nonneg_left hprod (le_of_lt (pow_pos hn _))
  calc ∑ j, σ j ≤ ∑ j, n ^ (r - 1) * ∏ i, σ i := Finset.sum_le_sum (fun j _ => key j)
    _ = (r : ℝ) * (n ^ (r - 1) * ∏ i, σ i) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (r : ℝ) * n ^ (r - 1) * ∏ i, σ i := by ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.DefsMult -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! Definitions for the multiplicity block (P86* route). Install next to `Defs.lean` as
`Submission/Work/BW/DefsMult.lean`, wrapped in `namespace Work.BW` and importing
`Submission.Work.BW.Defs`. Notation: `G = G_a × G_m^N ⊂ (P¹)^{N+1}`; affine coordinates
`Y₀,…,Y_N` (variable `0` is `Y₀`, variable `i.succ` is `Y_{i+1}`); homogeneous coordinates
`X_{i0}, X_{i1}` with `Y_i = X_{i1}/X_{i0}`. -/

/-- Homogeneous coordinate ring of `(P¹)^{N+1}`: variable `(i, 0)` is `X_{i0}`, `(i, 1)` is `X_{i1}`. -/
abbrev MR (N : ℕ) := MvPolynomial (Fin (N + 1) × Fin 2) ℂ

/-- Multidegree weight: both variables of the `i`-th factor have weight `e_i`. -/
noncomputable def mdeg (N : ℕ) : Fin (N + 1) × Fin 2 → (Fin (N + 1) →₀ ℕ) :=
  fun v => Finsupp.single v.1 1

/-- Multihomogeneous polynomials of multidegree exactly `d`. -/
noncomputable def homPiece (N : ℕ) (d : Fin (N + 1) →₀ ℕ) : Submodule ℂ (MR N) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ (mdeg N) d

/-- A multihomogeneous ideal: stable under taking multihomogeneous components. -/
def MultiHom (N : ℕ) (I : Ideal (MR N)) : Prop :=
  ∀ p ∈ I, ∀ d, MvPolynomial.weightedHomogeneousComponent (mdeg N) d p ∈ I

/-- Ray Hilbert function `t ↦ dim_ℂ (R/I)_{tD}` (Hilbert function of the Segre–Veronese
section by `O(D)`). -/
noncomputable def rayHilb (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N)) (t : ℕ) : ℕ :=
  Module.finrank ℂ ((homPiece N (t • D)) ⧸
    Submodule.comap (homPiece N (t • D)).subtype (I.restrictScalars ℂ))

/-- `q` agrees with the ray Hilbert function for all large `t`. -/
def IsRayPoly (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N)) (q : Polynomial ℚ) : Prop :=
  ∀ᶠ t in Filter.atTop, ((rayHilb N D I t : ℕ) : ℚ) = q.eval (t : ℚ)

/-- The ray Hilbert polynomial (junk value `0` if none exists). -/
noncomputable def rayPoly (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N)) : Polynomial ℚ :=
  open Classical in
  if h : ∃ q, IsRayPoly N D I q then Classical.choose h else 0

/-- Dimension of `Z(I) ⊂ (P¹)^{N+1}` read off the ray Hilbert polynomial. -/
noncomputable def rayDim (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N)) : ℕ :=
  (rayPoly N D I).natDegree

/-- Philippon's `H(I; D)`: `(dim)!` times the leading coefficient of the ray Hilbert
polynomial (the degree of `Z(I)` in the embedding by `O(D)`). -/
noncomputable def rayDeg (N : ℕ) (D : Fin (N + 1) →₀ ℕ) (I : Ideal (MR N)) : ℚ :=
  ((rayPoly N D I).natDegree.factorial : ℚ) * (rayPoly N D I).leadingCoeff

/-- Length of `(R/I)_p` (the multiplicity of the primary component of `I` at `p`); `0` if
`p` is not prime. -/
noncomputable def primLen {R : Type*} [CommRing R] (I p : Ideal R) : ℕ∞ :=
  open Classical in
  if h : p.IsPrime then
    haveI := h
    Module.length (Localization.AtPrime p)
      (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)))
  else 0

/-- `x` lies on the affine cone over `G`: `X_{00} ≠ 0` and `X_{i0} X_{i1} ≠ 0` for `i ≥ 1`. -/
def OnG (N : ℕ) (x : Fin (N + 1) × Fin 2 → ℂ) : Prop :=
  x (0, 0) ≠ 0 ∧ ∀ i : Fin N, x (i.succ, 0) ≠ 0 ∧ x (i.succ, 1) ≠ 0

/-- The maximal ideal of the cone point `x`. -/
noncomputable def ptIdeal (N : ℕ) (x : Fin (N + 1) × Fin 2 → ℂ) : Ideal (MR N) :=
  RingHom.ker (MvPolynomial.eval x)

/-- Cone point over the affine point `y`: `X_{i0} = 1`, `X_{i1} = y_i`. -/
def conePt (N : ℕ) (y : Fin (N + 1) → ℂ) : Fin (N + 1) × Fin 2 → ℂ :=
  fun v => if v.2 = 0 then 1 else y v.1

/-- `y ∈ G' = G_a^ε × ker 𝒵`, where the rows of `M` span `𝒵 ⊂ ℤ^N`
(`ε = true`: the `G_a` factor is included; `ε = false`: `y₀ = 0`). -/
def InSub (N ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) (y : Fin (N + 1) → ℂ) : Prop :=
  (ε = false → y 0 = 0) ∧ (∀ i : Fin N, y i.succ ≠ 0) ∧
    ∀ j, ∏ i, (y i.succ) ^ (M j i) = 1

/-- Multihomogeneous ideal of the closure of `G' = G_a^ε × ker 𝒵` in `(P¹)^{N+1}`. -/
noncomputable def subIdeal (N ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) : Ideal (MR N) :=
  Ideal.span {F | (∃ d, F ∈ homPiece N d) ∧
    ∀ y, InSub N ρ ε M y → MvPolynomial.eval (conePt N y) F = 0}

/-- The `ρ × ρ` minor `Δ_J` of `M` on the columns `J` (in increasing order). -/
noncomputable def minorJ {ρ N : ℕ} (M : Fin ρ → Fin N → ℤ) (J : Finset (Fin N))
    (hJ : J.card = ρ) : ℤ :=
  Matrix.det (fun a b : Fin ρ => M a (J.orderEmbOfFin hJ b))

/-- Lie algebra of `G' = G_a^ε × ker 𝒵` inside `Lie G = ℂ^{1+N}` (coordinate `0` = `G_a`). -/
noncomputable def lieSub (N ρ : ℕ) (ε : Bool) (M : Fin ρ → Fin N → ℤ) :
    Submodule ℂ (Fin (N + 1) → ℂ) :=
  (if ε then ⊤ else LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) 0)) ⊓
    ⨅ j : Fin ρ, LinearMap.ker
      (∑ i : Fin N, ((M j i : ℂ)) • LinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) i.succ)

/-- The invariant derivation of `G = G_a × G_m^N` with Lie vector `v`:
`v₀ ∂/∂Y₀ + ∑ᵢ v_{i+1} Y_{i+1} ∂/∂Y_{i+1}`. -/
noncomputable def derC {N : ℕ} (v : Fin (N + 1) → ℂ) (P : MvPolynomial (Fin (N + 1)) ℂ) :
    MvPolynomial (Fin (N + 1)) ℂ :=
  MvPolynomial.C (v 0) * MvPolynomial.pderiv 0 P +
    ∑ i : Fin N, MvPolynomial.C (v i.succ) * MvPolynomial.X i.succ *
      MvPolynomial.pderiv i.succ P

/-- `∏_m (derC (w m))^{t m}` applied to `P`. -/
noncomputable def applyW {N q : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (N + 1)) ℂ) : MvPolynomial (Fin (N + 1)) ℂ :=
  (List.finRange q).foldr (fun m Q => (derC (w m))^[t m] Q) P

/-- The point `s·γ = (s, θ^s)` of `G = G_a × G_m^N`. -/
noncomputable def ptTheta {N : ℕ} (θ : Fin N → ℂ) (s : ℕ) : Fin (N + 1) → ℂ :=
  Fin.cons (s : ℂ) (fun i => θ i ^ s)

/-- Number of classes of `{0·γ, …, S·γ}` modulo `G' = G_a^ε × ker 𝒵`. -/
noncomputable def cardMod {N ρ : ℕ} (ε : Bool) (M : Fin ρ → Fin N → ℤ) (θ : Fin N → ℂ)
    (S : ℕ) : ℕ :=
  open Classical in
  ((Finset.range (S + 1)).image
    (fun s : ℕ => ((if ε then (0 : ℂ) else (s : ℂ)),
      fun j : Fin ρ => ∏ i, θ i ^ ((s : ℤ) * M j i)))).card

/-- BW §21 half split of a budget `x` into `r + 1` steps: `x/2` for step `0`, `x/(2r)` after. -/
noncomputable def halfSplit (r : ℕ) (x : ℝ) (m : ℕ) : ℕ :=
  if m = 0 then ⌊x / 2⌋₊ else ⌊x / (2 * r)⌋₊

/-- Constant of the `G_a × H'` case: `2^{1-ρ} (ρ!)² r^ρ (r+1)!/(r+1-ρ)!`. -/
noncomputable def constA (r ρ : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (r : ℝ) ^ ρ * ((r + 1).descFactorial ρ : ℝ)

/-- Constant of the `0 × H'` case: `2^{1-ρ} (ρ!)² r^ρ (r+1)!/(r-ρ)!`. -/
noncomputable def constB (r ρ : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 - (ρ : ℤ)) * (ρ.factorial : ℝ) ^ 2 * (r : ℝ) ^ ρ *
    ((r + 1).descFactorial (ρ + 1) : ℝ)

/-- The §21 multiplicity data built from `PolyOut` parameters: `𝒮 = 2ξ^{-rI}S`. -/
noncomputable def calS (r d h : ℕ) : ℝ :=
  2 * pxi r ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ)

/-- `𝒯 = ξ^{rI+1} T`. -/
noncomputable def calT (r d : ℕ) (σ : Fin r → ℝ) : ℝ :=
  pxi r * pxi r ^ (r * pI r d) * (pT r d σ : ℝ)

/-- `𝒟₀ = h(D₀+1)`, `𝒟_j = 2^{-I} D_j`. -/
noncomputable def calD (r d h : ℕ) (σ : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  Fin.cons ((h : ℝ) * ((pD0 r d σ : ℝ) + 1)) (fun i => (pDj r d σ i : ℝ) / 2 ^ pI r d)

/-- Philippon's `ℓ = codim_A(A ∩ G')`: `dim W − dim (W ∩ Lie G')`, `W = span (range w)`. -/
noncomputable def ellW {N q ρ : ℕ} (w : Fin q → Fin (N + 1) → ℂ) (ε : Bool)
    (M : Fin ρ → Fin N → ℤ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range w)) -
    Module.finrank ℂ ((Submodule.span ℂ (Set.range w) ⊓ lieSub N ρ ε M : Submodule ℂ _))

end Work.BW

end

/- SOURCE: Submission.Work.BW.split_aux -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Auxiliary facts for `Work.BW.split_conditions`. -/

namespace Work.BW

open Finset

/-! ## Part 1: `halfSplit` arithmetic -/

theorem halfSplit_zero (r : ℕ) (x : ℝ) : halfSplit r x 0 = ⌊x / 2⌋₊ := by
  simp [halfSplit]

theorem halfSplit_ne_zero {r m : ℕ} (hm : m ≠ 0) (x : ℝ) :
    halfSplit r x m = ⌊x / (2 * r)⌋₊ := by
  simp [halfSplit, hm]

theorem halfSplit_eq_succ (r m : ℕ) (x : ℝ) :
    halfSplit r x (m + 1) = ⌊x / (2 * r)⌋₊ := halfSplit_ne_zero (Nat.succ_ne_zero m) x

theorem halfSplit_anti {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    halfSplit r x (m + 1) ≤ halfSplit r x m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    rw [halfSplit_zero, halfSplit_eq_succ]
    refine Nat.floor_le_floor ?_
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp only [hr, Nat.cast_zero, mul_zero, div_zero]
      exact div_nonneg hx (by norm_num)
    · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      refine div_le_div_of_nonneg_left hx (by norm_num) ?_
      linarith
  · rw [halfSplit_eq_succ, halfSplit_ne_zero (Nat.pos_iff_ne_zero.mp h) x]

theorem halfSplit_sum_le {r : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ((∑ m ∈ Finset.range (r + 1), halfSplit r x m : ℕ) : ℝ) ≤ x := by
  rw [Finset.sum_range_succ']
  rw [Nat.cast_add]
  have h0 : ((halfSplit r x 0 : ℕ) : ℝ) ≤ x / 2 := by
    rw [halfSplit_zero]; exact Nat.floor_le (by linarith)
  have hrest : ((∑ k ∈ Finset.range r, halfSplit r x (k + 1) : ℕ) : ℝ) ≤ x / 2 := by
    rw [Nat.cast_sum]
    have hc : ∀ k ∈ Finset.range r,
        ((halfSplit r x (k + 1) : ℕ) : ℝ) ≤ x / (2 * r) := by
      intro k _
      rw [halfSplit_eq_succ]
      exact Nat.floor_le (by positivity)
    calc (∑ k ∈ Finset.range r, ((halfSplit r x (k + 1) : ℕ) : ℝ))
        ≤ ∑ _k ∈ Finset.range r, x / (2 * r) := Finset.sum_le_sum hc
      _ = (r : ℝ) * (x / (2 * r)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ x / 2 := by
            rcases Nat.eq_zero_or_pos r with hrr | hrr
            · rw [hrr]; simp only [Nat.cast_zero, mul_zero, div_zero]
              exact div_nonneg hx (by norm_num)
            · have hrne : (r:ℝ) ≠ 0 := by
                have : (0:ℝ) < r := by exact_mod_cast hrr
                positivity
              have heq : (r:ℝ) * (x / (2*r)) = x/2 := by field_simp
              exact le_of_eq heq
  linarith

/-! ## Part 2: basics on `pxi`, `pI`, logs -/

theorem two_rd_ge_four {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) : (4 : ℝ) ≤ 2 * r * d := by
  have h1 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h2 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith

theorem two_rd_pos {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) : (0 : ℝ) < 2 * r * d := by
  linarith [two_rd_ge_four hr hd]

theorem log_2rd_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    4 / 3 ≤ Real.log (2 * r * d) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h1 : Real.log 4 ≤ Real.log (2 * r * d) := by
    apply Real.log_le_log h4 (two_rd_ge_four hr hd)
  have h2 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  have h3 : Real.log 4 = 2 * Real.log 2 := by
    rw [h2, Real.log_pow]; norm_num
  have h5 : (4 : ℝ) / 3 ≤ 2 * Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  linarith

theorem log_2rd_pos {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    0 < Real.log (2 * r * d) := by
  linarith [log_2rd_ge hr hd]

theorem pxi_pos {r : ℕ} (hr : 2 ≤ r) : 0 < pxi r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr)
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have : (0.536 : ℝ) / r < 1 := by
    rw [div_lt_one hr']; linarith
  simp only [pxi]
  linarith

theorem pxi_le_one (r : ℕ) : pxi r ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with h | h
  · simp [pxi, h]
  · have hr' : (0 : ℝ) < r := by exact_mod_cast h
    have : 0 ≤ (0.536 : ℝ) / r := by positivity
    simp only [pxi]; linarith

theorem pxi_ge {r : ℕ} (hr : 2 ≤ r) : (0.7 : ℝ) ≤ pxi r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hr)
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hle : (0.536 : ℝ) / r ≤ 0.268 := by
    rw [div_le_iff₀ hr']
    linarith
  simp only [pxi]
  linarith

theorem pI_low {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    50 * Real.log (2 * r * d) - 1 ≤ (pI r d : ℝ) := by
  have h := Nat.lt_floor_add_one (50 * Real.log (2 * r * d))
  simp only [pI]
  linarith

/-! ## Part 3: `2 ^ pI` and `Theta` lower bounds -/

theorem one05_pow50_ge_e2 : Real.exp 2 ≤ (1.05 : ℝ) ^ (50:ℕ) := by
  have hnat : (11 : ℝ) ≤ (1.05 : ℝ) ^ (50:ℕ) := by
    have hb : (1.05 : ℝ) = (105:ℝ)/100 := by norm_num
    rw [hb]; norm_num
  have he2 : Real.exp 2 < 11 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring
    rw [h2]; nlinarith [Real.exp_pos 1]
  linarith

theorem pow_two_pI_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    (2 * r * d) ^ (34 : ℕ) / 2 ≤ (2 : ℝ) ^ pI r d := by
  have hpos := two_rd_pos hr hd
  have hLpos : 0 < Real.log (2 * r * d) := log_2rd_pos hr hd
  have hL : (0:ℝ) ≤ Real.log (2 * r * d) := le_of_lt hLpos
  -- (2rd)^34 = exp(34 * L)
  have e1 : (2 * r * d) ^ (34 : ℕ) = Real.exp (34 * Real.log (2 * r * d)) := by
    rw [show (34:ℝ) * Real.log (2 * r * d)
          = ((34:ℕ):ℝ) * Real.log (2 * r * d) by norm_num]
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  -- 2^(50L) = exp(50 L log 2)
  have e2 : (2:ℝ) ^ (50 * Real.log (2 * r * d))
      = Real.exp (50 * Real.log (2 * r * d) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num)]
    ring_nf
  have h34 : (34:ℝ) ≤ 50 * Real.log 2 := by
    have := Real.log_two_gt_d9; nlinarith
  have hle1 : (2 * r * d) ^ (34 : ℕ) ≤ (2:ℝ) ^ (50 * Real.log (2 * r * d)) := by
    rw [e1, e2]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hL (by linarith : (0:ℝ) ≤ (50:ℝ) * Real.log 2 - 34)]
  -- hsplit
  have hsplit : (2:ℝ) ^ (50 * Real.log (2 * r * d))
      = (2:ℝ) ^ (50 * Real.log (2 * r * d) - 1) * 2 := by
    have h := Real.rpow_add (show (0:ℝ) < 2 by norm_num)
      (50 * Real.log (2 * r * d) - 1) 1
    rw [show 50 * Real.log (2 * r * d) - 1 + 1 = 50 * Real.log (2 * r * d) by ring] at h
    rw [h]; norm_num
  have hmono : (2:ℝ) ^ (50 * Real.log (2 * r * d) - 1) ≤ (2:ℝ) ^ pI r d := by
    have hlow := pI_low hr hd
    have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hlow
    rwa [Real.rpow_natCast] at h
  calc (2 * r * d) ^ (34 : ℕ) / 2
      ≤ (2:ℝ) ^ (50 * Real.log (2 * r * d)) / 2 :=
        div_le_div_of_nonneg_right hle1 (by norm_num)
    _ = (2:ℝ) ^ (50 * Real.log (2 * r * d) - 1) := by rw [hsplit]; ring
    _ ≤ (2:ℝ) ^ pI r d := hmono

theorem inv_one_sub_sub_one {a : ℝ} (ha : a ≠ 1) : (1-a)⁻¹ - 1 = a * (1-a)⁻¹ := by
  field_simp; ring

theorem theta_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    (2 * r * d) ^ (2 : ℕ) / 2 ≤ (2 : ℝ) ^ pI r d * (pxi r) ^ (r * pI r d) := by
  have hpos := two_rd_pos hr hd
  have hxi := pxi_pos hr
  have hrw : (2 : ℝ) ^ pI r d * (pxi r) ^ (r * pI r d)
      = (2 * (pxi r) ^ r) ^ pI r d := by
    rw [mul_pow, ← pow_mul]
  rw [hrw]
  -- 2 * xi^r >= 1.05
  have h105 : (1.05 : ℝ) ≤ 2 * (pxi r) ^ r := by
    rcases lt_or_ge r 21 with h | h
    · interval_cases r <;> norm_num [pxi]
    · have h21 : (21 : ℝ) ≤ r := by exact_mod_cast h
      have hr' : (0 : ℝ) < r := by linarith
      have hy : (0.536 : ℝ) / r < 1 := by rw [div_lt_one hr']; linarith
      have hpos1 : (0:ℝ) < 1 - 0.536 / r := by linarith
      have ha : (0.536:ℝ)/r ≤ 0.536/21 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h21
      have ha1 : ((0.536:ℝ)/r) ≠ 1 := ne_of_lt hy
      have hA : -Real.log (1 - (0.536:ℝ)/r) ≤ (0.536:ℝ)/r * (1-(0.536:ℝ)/r)⁻¹ := by
        have h1 : -Real.log (1 - (0.536:ℝ)/r) = Real.log ((1 - (0.536:ℝ)/r)⁻¹) := by
          rw [Real.log_inv]
        rw [h1]
        have h2 : Real.log ((1 - (0.536:ℝ)/r)⁻¹) ≤ (1 - (0.536:ℝ)/r)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
        have h3 := inv_one_sub_sub_one ha1
        linarith
      have hkey : (r:ℝ) * (-Real.log (pxi r)) ≤ 0.64 := by
        have hxir : pxi r = 1 - 0.536 / r := rfl
        rw [hxir]
        have hmul : (r:ℝ) * (-Real.log (1 - (0.536:ℝ)/r))
            ≤ (r:ℝ) * ((0.536:ℝ)/r * (1-(0.536:ℝ)/r)⁻¹) :=
          mul_le_mul_of_nonneg_left hA (le_of_lt hr')
        have hsimp : (r:ℝ) * ((0.536:ℝ)/r * (1-(0.536:ℝ)/r)⁻¹)
            = 0.536 * (1-(0.536:ℝ)/r)⁻¹ := by
          field_simp
        have hlast : 0.536 * (1-(0.536:ℝ)/r)⁻¹ ≤ 0.64 := by
          rw [inv_eq_one_div, ← div_eq_mul_one_div]
          rw [div_le_iff₀ hpos1]
          nlinarith [ha]
        linarith
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog105 : Real.log (1.05:ℝ) ≤ 0.05 := by
        have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1.05 by norm_num)
        linarith
      have hlt : (0:ℝ) < 2 * (pxi r)^r := by
        have := pxi_pos hr
        positivity
      have hpos105 : (0:ℝ) < 1.05 := by norm_num
      have hloggoalle : Real.log (1.05:ℝ) ≤ Real.log (2 * (pxi r)^r) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos (pxi_pos hr) r)), Real.log_pow]
        nlinarith
      exact (Real.log_le_log_iff hpos105 hlt).mp hloggoalle
  have h105I : (1.05 : ℝ) ^ (pI r d) ≤ (2 * (pxi r) ^ r) ^ (pI r d) :=
    pow_le_pow_left₀ (by norm_num) h105 _
  have hLpos : 0 < Real.log (2 * r * d) := log_2rd_pos hr hd
  have hL : (0:ℝ) ≤ Real.log (2 * r * d) := le_of_lt hLpos
  -- 1.05^I ≥ (2rd)^2/2
  have hmono : (1.05 : ℝ) ^ (50 * Real.log (2 * r * d) - 1) ≤ (1.05 : ℝ) ^ pI r d := by
    have hlow := pI_low hr hd
    have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 1.05 by norm_num) hlow
    rwa [Real.rpow_natCast] at h
  have hb : Real.exp 2 ≤ (1.05:ℝ)^(50:ℕ) := one05_pow50_ge_e2
  have hb' : Real.exp 2 ≤ (1.05:ℝ)^(((50:ℕ)):ℝ) := by
    rw [Real.rpow_natCast]; exact hb
  have hmono2 : (Real.exp 2) ^ Real.log (2 * r * d)
      ≤ ((1.05:ℝ)^(((50:ℕ)):ℝ)) ^ Real.log (2 * r * d) :=
    Real.rpow_le_rpow (le_of_lt (Real.exp_pos 2)) hb' hL
  have hmul : ((1.05:ℝ)^(((50:ℕ)):ℝ)) ^ Real.log (2 * r * d)
      = (1.05:ℝ) ^ ((((50:ℕ)):ℝ) * Real.log (2 * r * d)) :=
    (Real.rpow_mul (show (0:ℝ) ≤ 1.05 by norm_num) (((50:ℕ)):ℝ)
      (Real.log (2 * r * d))).symm
  have hcast : (((50:ℕ)):ℝ) = (50:ℝ) := by norm_num
  have hexp2 : (Real.exp 2) ^ Real.log (2 * r * d) = (2 * r * d) ^ (2 : ℕ) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos 2), Real.log_exp]
    rw [show (2:ℝ) * Real.log (2 * r * d)
          = Real.log (2 * r * d) + Real.log (2 * r * d) by ring]
    rw [Real.exp_add, Real.exp_log hpos]
    ring
  have hsplit : (1.05:ℝ) ^ (50 * Real.log (2 * r * d))
      = (1.05:ℝ) ^ (50 * Real.log (2 * r * d) - 1) * 1.05 := by
    have h := Real.rpow_add (show (0:ℝ) < 1.05 by norm_num)
      (50 * Real.log (2 * r * d) - 1) 1
    rw [show 50 * Real.log (2 * r * d) - 1 + 1 = 50 * Real.log (2 * r * d) by ring] at h
    rw [h]; norm_num
  have hstep : (2 * r * d) ^ (2:ℕ) ≤ (1.05:ℝ) ^ pI r d * 1.05 := by
    calc (2 * r * d) ^ (2:ℕ) = (Real.exp 2) ^ Real.log (2 * r * d) := hexp2.symm
      _ ≤ ((1.05:ℝ)^(((50:ℕ)):ℝ)) ^ Real.log (2 * r * d) := hmono2
      _ = (1.05:ℝ) ^ ((((50:ℕ)):ℝ) * Real.log (2 * r * d)) := hmul
      _ = (1.05:ℝ) ^ (50 * Real.log (2 * r * d)) := by rw [hcast]
      _ = (1.05:ℝ) ^ (50 * Real.log (2 * r * d) - 1) * 1.05 := hsplit
      _ ≤ (1.05:ℝ) ^ pI r d * 1.05 :=
            mul_le_mul_of_nonneg_right hmono (by norm_num)
  have hpos105 : (0:ℝ) < (1.05:ℝ) ^ pI r d := by positivity
  calc (2 * r * d) ^ (2 : ℕ) / 2
      ≤ (1.05:ℝ) ^ pI r d := by nlinarith
    _ ≤ (2 * (pxi r) ^ r) ^ pI r d := h105I

/-! ## Part 4: `pD`, `pD0`, `pDj`, `pT`, `calS`, `calT`, `calD` facts -/

theorem prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 : f a ≤ g a := h a (Finset.mem_insert_self a s)
      have h2 : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have h3 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have h4 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul h1 h2 h4 (le_trans h3 h1)

theorem prod_sigma_ge {r d : ℕ} (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) : ((d:ℝ)^r)⁻¹ ≤ ∏ j, σ j := by
  have h1 : ∏ _j : Fin r, ((1:ℝ)/(d:ℝ)) ≤ ∏ j : Fin r, σ j :=
    prod_le_prod_of_nonneg (fun j _ => by positivity) (fun j _ => hσ j)
  have h2 : (∏ _j : Fin r, ((1:ℝ)/(d:ℝ))) = ((d:ℝ)^r)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [one_div, inv_pow]
  rwa [h2] at h1

theorem pD_pos {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) : 0 < pD r d σ := by
  have hL := log_2rd_pos hr hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hσpos : ∀ j, 0 < σ j := by
    intro j
    have h1 : (0:ℝ) < 1/(d:ℝ) := by positivity
    linarith [hσ j]
  have hr0 : (0:ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<2) hr)
  have hprod : 0 < ∏ j, σ j := Finset.prod_pos (fun j _ => hσpos j)
  rw [pD]
  positivity

theorem pD_low {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) :
    2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2*r*d) ≤ pD r d σ := by
  have hL := log_2rd_pos hr hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hr0 : (0:ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<2) hr)
  have hprod := prod_sigma_ge hd σ hσ
  have hDmin : 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2*r*d)
      = 2 * (r:ℝ)^r * (32*(d:ℝ))^(r+1) * Real.log (2*r*d) * ((d:ℝ)^r)⁻¹ := by
    rw [mul_pow, pow_succ]
    field_simp
    ring
  rw [pD, hDmin]
  have h2 : 0 ≤ 2 * (r:ℝ)^r * (32*(d:ℝ))^(r+1) * Real.log (2*r*d) := by positivity
  exact mul_le_mul_of_nonneg_left hprod h2

theorem pD_ge_one {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) : 1 ≤ pD r d σ := by
  have h := pD_low hr hd σ hσ
  have hr1 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hr0 : (0:ℝ) < r := by linarith
  have hL : (4:ℝ)/3 ≤ Real.log (2*r*d) := log_2rd_ge hr hd
  have h32 : (1:ℝ) ≤ (32:ℝ)^(r+1) := one_le_pow₀ (by norm_num)
  have hrr : (4:ℝ) ≤ (r:ℝ)^r := by
    have h1 : (2:ℝ)^(2:ℕ) ≤ (r:ℝ)^(2:ℕ) := pow_le_pow_left₀ (by norm_num) hr1 2
    have h2 : (r:ℝ)^(2:ℕ) ≤ (r:ℝ)^r := pow_le_pow_right₀ (by linarith) hr
    calc (4:ℝ) = (2:ℝ)^(2:ℕ) := by norm_num
      _ ≤ (r:ℝ)^(2:ℕ) := h1
      _ ≤ (r:ℝ)^r := h2
  have hprod : (1:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) * Real.log (2*r*d) := by
    have h1 : (1:ℝ) ≤ (r:ℝ)^r := by linarith [hrr]
    have h2 : (1:ℝ) ≤ (32:ℝ)^(r+1) := h32
    have h3 : (1:ℝ) ≤ (d:ℝ) := hd1
    have h4 : (1:ℝ) ≤ Real.log (2*r*d) := by linarith [hL]
    have h5 : (1:ℝ) ≤ 2 := by norm_num
    have hA : (1:ℝ) ≤ 2 * (r:ℝ)^r := by
      have := mul_le_mul h5 h1 (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2)
      simpa using this
    have hB : (1:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) := by
      have hnn : (0:ℝ) ≤ 2 * (r:ℝ)^r := by linarith [hA]
      have := mul_le_mul hA h2 (by norm_num : (0:ℝ) ≤ 1) hnn
      simpa using this
    have hC : (1:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) := by
      have hnn : (0:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) := by linarith [hB]
      have := mul_le_mul hB h3 (by norm_num : (0:ℝ) ≤ 1) hnn
      simpa using this
    have hnn : (0:ℝ) ≤ 2 * (r:ℝ)^r * (32:ℝ)^(r+1) * (d:ℝ) := by linarith [hC]
    have := mul_le_mul hC h4 (by norm_num : (0:ℝ) ≤ 1) hnn
    simpa using this
  linarith [h, hprod]

theorem pD0_le {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) :
    (pD0 r d σ : ℝ) ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2*r*d)) := by
  apply Nat.floor_le
  have hL := log_2rd_pos hr hd
  have hD := pD_pos hr hd σ hσ
  positivity

theorem pD0_ge (r d : ℕ) (σ : Fin r → ℝ) :
    (r:ℝ) * pD r d σ / (2 * Real.log (2*r*d)) ≤ (pD0 r d σ : ℝ) + 1 := by
  have h := Nat.lt_floor_add_one ((r:ℝ) * pD r d σ / (2 * Real.log (2*r*d)))
  simp only [pD0]
  linarith

theorem pDj_le {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) (j : Fin r) :
    (pDj r d σ j : ℝ) ≤ pD r d σ / ((r:ℝ) * (d:ℝ) * σ j) := by
  apply Nat.floor_le
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hσj : 0 < σ j := by
    have h1 : (0:ℝ) < 1/(d:ℝ) := by positivity
    linarith [hσ j]
  have hr0 : (0:ℝ) < r := by
    have : (0:ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<2) hr)
    exact this
  have hD : 0 ≤ pD r d σ := le_of_lt (pD_pos hr hd σ hσ)
  have hrd : 0 < (r:ℝ) * (d:ℝ) := mul_pos hr0 hd0
  exact div_nonneg hD (le_of_lt (mul_pos hrd hσj))

theorem pDj_le_r {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) (j : Fin r) :
    (pDj r d σ j : ℝ) ≤ pD r d σ / (r:ℝ) := by
  have hD := pD_pos hr hd σ hσ
  have h1 := pDj_le hr hd σ hσ j
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hσj : 1 ≤ (d:ℝ) * σ j := by
    have h2 := hσ j
    rw [div_le_iff₀ hd0] at h2
    linarith
  have hrpos : 0 < (r:ℝ) := by
    have : (0:ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<2) hr)
    exact this
  have hden : (r:ℝ) ≤ (r:ℝ) * (d:ℝ) * σ j := by nlinarith
  calc (pDj r d σ j : ℝ) ≤ pD r d σ / ((r:ℝ) * (d:ℝ) * σ j) := h1
    _ ≤ pD r d σ / (r:ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt hD) hrpos hden

theorem pT_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) : 11 * (r:ℝ) * pD r d σ ≤ (pT r d σ : ℝ) := by
  have hD1 := pD_ge_one hr hd σ hσ
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h := Nat.lt_floor_add_one ((11.75:ℝ) * r * pD r d σ)
  have h2 : (11:ℝ) * r * pD r d σ ≤ (11.75:ℝ) * r * pD r d σ - 1 := by nlinarith
  simp only [pT]
  linarith [h]

theorem calS_eq (r d h : ℕ) :
    calS r d h = 2 * (pxi r) ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ) := rfl

theorem calS_div_two (r d h : ℕ) :
    calS r d h / 2 = (pxi r) ^ (-((r * pI r d : ℕ) : ℤ)) * (pS r d h : ℝ) := by
  rw [calS_eq]; ring

theorem calS_div_two_r {r d h : ℕ} (hr : r ≠ 0) :
    calS r d h / (2*(r:ℝ)) = (pxi r) ^ (-((r * pI r d : ℕ) : ℤ)) * (16*(d:ℝ)*(h:ℝ)) := by
  have hr0 : (0:ℝ) < r := by
    have : (0:ℕ) < r := Nat.pos_of_ne_zero hr
    exact_mod_cast this
  have hS : (pS r d h : ℝ) = 16 * (r:ℝ) * (d:ℝ) * (h:ℝ) := by
    simp only [pS]; push_cast; ring
  rw [calS_eq, hS]
  field_simp

theorem calT_eq (r d : ℕ) (σ : Fin r → ℝ) :
    calT r d σ = pxi r * (pxi r) ^ (r * pI r d) * (pT r d σ : ℝ) := rfl

theorem calT_div_two (r d : ℕ) (σ : Fin r → ℝ) :
    calT r d σ / 2 = pxi r * (pxi r) ^ (r * pI r d) * (pT r d σ : ℝ) / 2 := by
  rw [calT_eq]

theorem calT_div_two_r (r d : ℕ) (σ : Fin r → ℝ) :
    calT r d σ / (2*(r:ℝ)) = pxi r * (pxi r) ^ (r * pI r d) * (pT r d σ : ℝ) / (2*(r:ℝ)) := by
  rw [calT_eq]

theorem calD_zero (r d h : ℕ) (σ : Fin r → ℝ) :
    calD r d h σ 0 = (h:ℝ) * ((pD0 r d σ : ℝ) + 1) := by
  simp [calD]

theorem calD_succ (r d h : ℕ) (σ : Fin r → ℝ) (j : Fin r) :
    calD r d h σ j.succ = (pDj r d σ j : ℝ) / (2:ℝ)^(pI r d) := by
  simp [calD]

theorem calD_nonneg (r d h : ℕ) (σ : Fin r → ℝ) (i : Fin (r+1)) :
    0 ≤ calD r d h σ i := by
  rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, rfl⟩
  · rw [h, calD_zero]; positivity
  · rw [calD_succ]; positivity

theorem calD_succ_le_M {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (h : ℕ) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) (j : Fin r) :
    calD r d h σ j.succ ≤ pD r d σ / ((r:ℝ) * (2:ℝ)^(pI r d)) := by
  rw [calD_succ]
  have h1 := pDj_le_r hr hd σ hσ j
  have h2 : (0:ℝ) < (2:ℝ)^(pI r d) := by positivity
  have hr0 : (0:ℝ) < r := by
    have : (0:ℝ) < r := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<2) hr)
    exact this
  rw [div_le_iff₀ h2]
  have heq : pD r d σ / ((r:ℝ) * (2:ℝ)^(pI r d)) * (2:ℝ)^(pI r d) = pD r d σ / (r:ℝ) := by
    field_simp
  rw [heq]
  exact h1

theorem two_log_le_sq_mul_pow {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    2 * Real.log (2*r*d) ≤ (r:ℝ)^2 * (2:ℝ)^(pI r d) := by
  have hpos := two_rd_pos hr hd
  have hLpos := log_2rd_pos hr hd
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hrnn : (0:ℝ) ≤ r := by linarith
  have hI := pow_two_pI_ge hr hd
  have hLle : Real.log (2*r*d) ≤ 2*r*d := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h8 : 8*(d:ℝ) ≤ (r:ℝ) * (2*r*d)^34 := by
    rw [mul_pow]
    have h32 : (2:ℝ)^34 ≤ (2*r)^34 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 34
    have hd34 : (d:ℝ) ≤ d^34 := by
      calc (d:ℝ) = d^1 := by ring
        _ ≤ d^34 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 : (8:ℝ) ≤ (r:ℝ) * (2:ℝ)^34 := by
      have h2 : (1:ℝ) ≤ (2:ℝ)^34 := one_le_pow₀ (by norm_num)
      nlinarith [hr2, h2]
    have s1 : 8*(d:ℝ) ≤ ((r:ℝ) * (2:ℝ)^34) * (d:ℝ)^34 :=
      mul_le_mul h1 hd34 (by linarith) (by positivity)
    have s2 : ((r:ℝ) * (2:ℝ)^34) * (d:ℝ)^34 ≤ ((r:ℝ) * (2*r)^34) * (d:ℝ)^34 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h32 hrnn) (by positivity)
    calc 8*(d:ℝ) ≤ ((r:ℝ) * (2:ℝ)^34) * (d:ℝ)^34 := s1
      _ ≤ ((r:ℝ) * (2*r)^34) * (d:ℝ)^34 := s2
      _ = (r:ℝ) * ((2*r)^34 * (d:ℝ)^34) := by ring
  have h4 : 4*(r:ℝ)*(d:ℝ) ≤ (r:ℝ)^2 * (2*r*d)^34 / 2 := by
    have hmul : (r:ℝ) * (8*(d:ℝ)) ≤ (r:ℝ) * ((r:ℝ) * (2*r*d)^34) :=
      mul_le_mul_of_nonneg_left h8 hrnn
    linarith [hmul]
  have h2 : 2 * Real.log (2*r*d) ≤ 4*(r:ℝ)*(d:ℝ) := by linarith
  have h5 : (r:ℝ)^2 * (2*r*d)^34 / 2 ≤ (r:ℝ)^2 * (2:ℝ)^(pI r d) := by
    have h6 : (2*r*d)^34/2 ≤ (2:ℝ)^(pI r d) := hI
    calc (r:ℝ)^2 * (2*r*d)^34 / 2 = (r:ℝ)^2 * ((2*r*d)^34/2) := by ring
      _ ≤ (r:ℝ)^2 * (2:ℝ)^(pI r d) := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
  linarith

theorem M_le_calD_zero {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (h : ℕ) (hh : 1 ≤ h)
    (σ : Fin r → ℝ) (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) :
    pD r d σ / ((r:ℝ) * (2:ℝ)^(pI r d)) ≤ calD r d h σ 0 := by
  rw [calD_zero]
  have hD0 := pD0_ge r d σ
  have hkey := two_log_le_sq_mul_pow hr hd
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hLpos : 0 < Real.log (2*r*d) := log_2rd_pos hr hd
  have hDnn : 0 ≤ pD r d σ := le_of_lt (pD_pos hr hd σ hσ)
  have h2I : (0:ℝ) < (2:ℝ)^(pI r d) := by positivity
  have hcomp : pD r d σ / ((r:ℝ) * (2:ℝ)^(pI r d))
      ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2*r*d)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left hkey hDnn
    have heq : pD r d σ * ((r:ℝ)^2 * (2:ℝ)^(pI r d))
        = ((r:ℝ) * pD r d σ) * ((r:ℝ) * (2:ℝ)^(pI r d)) := by ring
    rwa [heq] at h2
  have h1 : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have h3 : (0:ℝ) ≤ (pD0 r d σ : ℝ) := Nat.cast_nonneg _
  nlinarith [hcomp, hD0, h1, h3]

theorem choose_lower (Tq k : ℕ) :
    (((Tq + 1 : ℕ) : ℝ)) ^ k / ((k.factorial : ℕ) : ℝ) ≤ ((Tq + k).choose k : ℝ) := by
  have h := Nat.pow_sub_le_descFactorial (Tq + k) k
  have hsimp : Tq + k + 1 - k = Tq + 1 := by omega
  rw [hsimp, Nat.descFactorial_eq_factorial_mul_choose] at h
  have hR : ((Tq : ℝ) + 1)^k ≤ ((k.factorial : ℕ) : ℝ) * ((Tq + k).choose k : ℝ) := by
    exact_mod_cast h
  have hk : (0:ℝ) < ((k.factorial : ℕ) : ℝ) := by exact_mod_cast k.factorial_pos
  rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ hk]
  calc ((Tq : ℝ) + 1)^k ≤ ((k.factorial : ℕ) : ℝ) * ((Tq + k).choose k : ℝ) := hR
    _ = ((Tq + k).choose k : ℝ) * ((k.factorial : ℕ) : ℝ) := by ring

theorem prod_pow_one_le {r : ℕ} {f : Fin (r+1) → ℝ} {e : Fin (r+1) → ℕ} {M : ℝ} {m : ℕ}
    (he : ∀ i, e i ≤ 1) (hsum : ∑ i, e i = m + 1)
    (hM : 0 ≤ M) (hf0 : M ≤ f 0) (hfn : 0 ≤ f 0)
    (hfj0 : ∀ j : Fin r, 0 ≤ f j.succ) (hfj : ∀ j : Fin r, f j.succ ≤ M) :
    ∏ i, f i ^ e i ≤ f 0 * M ^ m := by
  have h1 : ∏ j : Fin r, f j.succ ^ e j.succ ≤ ∏ j : Fin r, M ^ e j.succ := by
    apply prod_le_prod_of_nonneg
    · intro j _
      exact pow_nonneg (hfj0 j) _
    · intro j _
      exact pow_le_pow_left₀ (hfj0 j) (hfj j) _
  have h2 : (∏ j : Fin r, M ^ e j.succ) = M ^ (∑ j : Fin r, e j.succ) :=
    Finset.prod_pow_eq_pow_sum _ _ _
  have h3 : ∑ j : Fin r, e j.succ = m + 1 - e 0 := by
    have hh := Fin.sum_univ_succ e
    omega
  have he0 : e 0 ≤ 1 := he 0
  have hstep : f 0 ^ e 0 * M ^ (m + 1 - e 0) ≤ f 0 * M ^ m := by
    rcases (show e 0 = 0 ∨ e 0 = 1 by omega) with h0 | h0
    · rw [h0, Nat.sub_zero, pow_zero, one_mul, pow_succ]
      calc M ^ m * M = M * M ^ m := by ring
        _ ≤ f 0 * M ^ m := mul_le_mul_of_nonneg_right hf0 (pow_nonneg hM m)
    · rw [h0, Nat.add_sub_cancel, pow_one]
  rw [Fin.prod_univ_succ]
  calc f 0 ^ e 0 * ∏ j : Fin r, f j.succ ^ e j.succ
      ≤ f 0 ^ e 0 * ∏ j : Fin r, M ^ e j.succ :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hfn _)
    _ = f 0 ^ e 0 * M ^ (∑ j : Fin r, e j.succ) := by rw [h2]
    _ = f 0 ^ e 0 * M ^ (m + 1 - e 0) := by rw [h3]
    _ ≤ f 0 * M ^ m := hstep

theorem pxi_pos' (r : ℕ) : 0 < pxi r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · simp [pxi, h]
  · have hr1 : (1:ℝ) ≤ r := by exact_mod_cast h
    have h1 : (0.536 : ℝ) / r ≤ 0.536 :=
      div_le_self (by norm_num) hr1
    simp only [pxi]; linarith

theorem calS_nonneg (r d h : ℕ) : 0 ≤ calS r d h := by
  have hx := pxi_pos' r
  rw [calS_eq]
  have h1 : 0 < (pxi r) ^ (-((r * pI r d : ℕ) : ℤ)) := zpow_pos hx _
  have h2 : (0:ℝ) ≤ (pS r d h : ℝ) := Nat.cast_nonneg _
  positivity

theorem calT_nonneg (r d : ℕ) (σ : Fin r → ℝ) : 0 ≤ calT r d σ := by
  have hx := pxi_pos' r
  rw [calT_eq]
  positivity

theorem log_le_two_rd {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    Real.log (2*r*d) ≤ 2*r*d := by
  have := Real.log_le_sub_one_of_pos (two_rd_pos hr hd)
  linarith

/-- `2 r² d L ≤ pD`. -/
theorem pD_low2 {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1/(d:ℝ) ≤ σ j) : 2 * (r:ℝ)^2 * (d:ℝ) * Real.log (2*r*d) ≤ pD r d σ := by
  have h := pD_low hr hd σ hσ
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) ≤ r := by linarith
  have hL := log_2rd_pos hr hd
  have h32 : (1:ℝ) ≤ (32:ℝ)^(r+1) := one_le_pow₀ (by norm_num)
  have hrr : (r:ℝ)^2 ≤ (r:ℝ)^r := by
    have hr1 : (1:ℝ) ≤ r := by linarith
    have h1 : (r:ℝ)^(2:ℕ) ≤ (r:ℝ)^r := pow_le_pow_right₀ hr1 hr
    simpa using h1
  have h3 : (0:ℝ) ≤ (r:ℝ)^r := by positivity
  have h2 : (r:ℝ)^2 ≤ (r:ℝ)^r * (32:ℝ)^(r+1) := by
    have h4 : (r:ℝ)^2 * 1 ≤ (r:ℝ)^r * (32:ℝ)^(r+1) :=
      mul_le_mul hrr h32 (by norm_num) h3
    linarith
  have h5 : 2 * (r:ℝ)^2 * (d:ℝ) * Real.log (2*r*d)
      ≤ 2 * ((r:ℝ)^r * (32:ℝ)^(r+1)) * (d:ℝ) * Real.log (2*r*d) := by
    have hd0 : (0:ℝ) ≤ d := by positivity
    have hL0 : (0:ℝ) ≤ Real.log (2*r*d) := by positivity
    have h6 : 2 * (r:ℝ)^2 ≤ 2 * ((r:ℝ)^r * (32:ℝ)^(r+1)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h7 : 2 * (r:ℝ)^2 * (d:ℝ) ≤ 2 * ((r:ℝ)^r * (32:ℝ)^(r+1)) * (d:ℝ) :=
      mul_le_mul_of_nonneg_right h6 hd0
    exact mul_le_mul_of_nonneg_right h7 hL0
  linarith [h5, h]


/-- Positivity of `n.descFactorial k`. -/
theorem descFactorial_pos_le {n k : ℕ} (hk : k ≤ n) : 0 < n.descFactorial k := by
  induction k with
  | zero => simp
  | succ j ih =>
      rw [Nat.descFactorial_succ]
      have h1 : 0 < n - j := by omega
      have h2 : 0 < n.descFactorial j := ih (by omega)
      positivity

/-- Descending-factorial recursion for the `Q`-quantity. -/
theorem descFact_ratio (r k : ℕ) (hk : k < r) :
    (((r+1).descFactorial (k+2) : ℕ) : ℝ) * (((k+2).factorial : ℕ) : ℝ) * (r:ℝ) / (r:ℝ)^(k+1)
      = ((((r+1).descFactorial (k+1) : ℕ) : ℝ) * (((k+1).factorial : ℕ) : ℝ) * (r:ℝ) / (r:ℝ)^k)
        * (((r:ℝ) - k) * (k+2) / (r:ℝ)) := by
  have hr0 : (r:ℝ) ≠ 0 := by
    have h : (0:ℝ) < r := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hk)
    positivity
  have h1 : (r+1) - (k+1) = r - k := by omega
  have h2 : (((r+1).descFactorial (k+2) : ℕ) : ℝ)
      = (((r+1).descFactorial (k+1) : ℕ) : ℝ) * ((r:ℝ) - k) := by
    rw [Nat.descFactorial_succ, h1]; push_cast
    rw [Nat.cast_sub (le_of_lt hk)]
    ring
  have h3 : (((k+2).factorial : ℕ) : ℝ) = (((k+1).factorial : ℕ) : ℝ) * ((k:ℝ)+2) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [h2, h3, pow_succ]
  field_simp

/-- The one-step recursion for the auxiliary quantity `G`. -/
theorem gf_step (r d k : ℕ) (hk : k < r) :
    (((r+1).descFactorial (k+2) : ℕ) : ℝ) * (((k+2).factorial : ℕ) : ℝ) * (r:ℝ) / (r:ℝ)^(k+1)
        * (2:ℝ)^(k+1) / ((3.85:ℝ)^(k+1) * (2*(r:ℝ)*(d:ℝ))^(2*(k+1)))
      = ((((r+1).descFactorial (k+1) : ℕ) : ℝ) * (((k+1).factorial : ℕ) : ℝ) * (r:ℝ) / (r:ℝ)^k)
          * (2:ℝ)^k / ((3.85:ℝ)^k * (2*(r:ℝ)*(d:ℝ))^(2*k))
        * (((r:ℝ) - k) * ((k:ℝ)+2) * 2 / ((r:ℝ) * 3.85 * (2*(r:ℝ)*(d:ℝ))^2)) := by
  rw [descFact_ratio r k hk]
  rw [pow_succ (2:ℝ) k, pow_succ (3.85:ℝ) k,
      show 2*(k+1) = 2*k+2 by ring, pow_add]
  field_simp

/-- The recursion factor is at most one. -/
theorem gf_factor_le {r d k : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (hk : k < r) :
    ((r:ℝ) - k) * ((k:ℝ)+2) * 2 / ((r:ℝ) * 3.85 * (2*(r:ℝ)*(d:ℝ))^2) ≤ 1 := by
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hkr : (k:ℝ) < r := by exact_mod_cast hk
  rw [div_le_one (by positivity)]
  have h2 : ((r:ℝ) - k) * ((k:ℝ)+2) ≤ (r:ℝ)^2 := by
    have h3 : ((r:ℝ)-k + ((k:ℝ)+2))^2 ≤ (2*(r:ℝ))^2 := by nlinarith [hr2]
    nlinarith [sq_nonneg (((r:ℝ)-k) - ((k:ℝ)+2)), h3]
  calc ((r:ℝ) - k) * ((k:ℝ)+2) * 2 ≤ (r:ℝ)^2 * 2 := by nlinarith [h2]
    _ ≤ (r:ℝ) * 3.85 * (2*(r:ℝ)*(d:ℝ))^2 := by
        have h3 : (r:ℝ) * 3.85 * (2*(r:ℝ)*(d:ℝ))^2 = 15.4 * (r:ℝ)^3 * (d:ℝ)^2 := by ring
        rw [h3]
        have h4 : (2:ℝ) ≤ 15.4*(r:ℝ)*(d:ℝ)^2 := by nlinarith [hr2, hd1]
        nlinarith [h4, hr2]

end Work.BW

end

/- SOURCE: Submission.Work.BW.card_AuxEqnIdx_mul_factorial_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The cardinality of the equation-index set: `|s| ≤ S` and `t₀ + ∑ t ≤ T`, i.e.
`(2S+1) · (T+r choose r)`. -/
theorem card_AuxEqnIdx (r S T : ℕ) (hr : 1 ≤ r) :
    Fintype.card (AuxEqnIdx r S T) = (2 * S + 1) * (T + r).choose r := by
  rw [Fintype.card_prod, card_multIdx r T hr, Fintype.card_coe, Int.card_Icc]
  congr 1
  omega

/-- `(T+r choose r) · r! ≤ (T+r)^r`: the falling factorial `(T+r)(T+r-1)···(T+1)` has `r`
factors, each at most `T+r`. -/
theorem choose_mul_factorial_le_pow (r T : ℕ) :
    ((T + r).choose r : ℝ) * (r.factorial : ℝ) ≤ (((T + r : ℕ) : ℝ)) ^ r := by
  have h2 : (T + r).descFactorial r ≤ (T + r) ^ r := Nat.descFactorial_le_pow _ _
  have h3 : ((T + r).descFactorial r : ℕ) = r.factorial * (T + r).choose r :=
    Nat.descFactorial_eq_factorial_mul_choose _ _
  have h4 : (((T + r).descFactorial r : ℕ) : ℝ) ≤ (((T + r) ^ r : ℕ) : ℝ) := by
    exact_mod_cast h2
  calc ((T + r).choose r : ℝ) * (r.factorial : ℝ)
      = (((T + r).descFactorial r : ℕ) : ℝ) := by rw [h3]; push_cast; ring
    _ ≤ (((T + r) ^ r : ℕ) : ℝ) := h4
    _ = (((T + r : ℕ) : ℝ)) ^ r := by push_cast; ring

theorem card_AuxEqnIdx_mul_factorial_le (r S T : ℕ) (hr : 1 ≤ r) :
    (Fintype.card (AuxEqnIdx r S T) : ℝ) * (r.factorial : ℝ)
      ≤ ((2 * S + 1 : ℕ) : ℝ) * ((T : ℝ) + (r : ℝ)) ^ r := by
  rw [card_AuxEqnIdx r S T hr]
  calc ((2 * S + 1) * (T + r).choose r : ℕ) * r.factorial
      = ((2 * S + 1 : ℕ) : ℝ) * (((T + r).choose r : ℝ) * (r.factorial : ℝ)) := by
        push_cast; ring
    _ ≤ ((2 * S + 1 : ℕ) : ℝ) * ((((T + r : ℕ) : ℝ)) ^ r) :=
        mul_le_mul_of_nonneg_left (choose_mul_factorial_le_pow r T) (by positivity)
    _ = ((2 * S + 1 : ℕ) : ℝ) * ((T : ℝ) + (r : ℝ)) ^ r := by push_cast; ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.D_ge -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Numeric core of `D_ge`, for an arbitrary degree `d ≥ 1`.

Since each `σ j ≥ 1/d` we have `∏ j, σ j ≥ (1/d)^r`, hence
`(32d)^(r+1) · ∏ j, σ j ≥ 32^(r+1) · d ≥ 32^3 · d`, and together with `r^r ≥ 4`
and `log(2rd) ≥ log 4`:
`pD = 2·r^r·(32d)^(r+1)·log(2rd)·∏σ ≥ 2·4·32768·log 4 · d ≥ 363408·d`. -/
private lemma bwLocal261_pD_ge_of {r d : ℕ} (hr : 2 ≤ r) (hd : 0 < d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 / (d : ℝ) ≤ σ j) :
    363408 * (d : ℝ) ≤ pD r d σ := by
  have hdr : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hσnn : (0:ℝ) ≤ ∏ j : Fin r, σ j :=
    Finset.prod_nonneg (fun j _ => le_trans (by positivity) (hσ j))
  have hprod : (1/(d:ℝ))^r ≤ ∏ j : Fin r, σ j := by
    have h := Finset.prod_le_prod (s := Finset.univ)
        (f := fun _ : Fin r => 1/(d:ℝ)) (g := σ)
        (fun j _ => by positivity) (fun j _ => hσ j)
    simpa using h
  have hkey : (d:ℝ)^(r+1) * (1/(d:ℝ))^r = (d:ℝ) := by
    have ha : (d:ℝ) ≠ 0 := ne_of_gt hdr
    have h := pow_sub₀ (d:ℝ) ha (show r ≤ r+1 by omega)
    rw [one_div, inv_pow, ← h, show (r+1)-r = 1 by omega, pow_one]
  have hdprod : (d:ℝ) ≤ (d:ℝ)^(r+1) * ∏ j : Fin r, σ j := by
    calc (d:ℝ) = (d:ℝ)^(r+1) * (1/(d:ℝ))^r := hkey.symm
      _ ≤ (d:ℝ)^(r+1) * ∏ j : Fin r, σ j :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
  have hpow : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
    have h : (32:ℝ)^3 ≤ (32:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hc : (32768:ℝ) * (d:ℝ) ≤ (32*d:ℝ)^(r+1) * ∏ j : Fin r, σ j := by
    have hdprod' : (32768:ℝ) * (d:ℝ) ≤
        (32:ℝ)^(r+1) * ((d:ℝ)^(r+1) * ∏ j : Fin r, σ j) :=
      mul_le_mul hpow hdprod (by positivity) (by positivity)
    rw [mul_pow]
    simpa only [mul_assoc] using hdprod'
  have hb : (4:ℝ) ≤ (r:ℝ)^r := by
    have h1 : (2:ℝ)^2 ≤ (2:ℝ)^r := pow_le_pow_right₀ (by norm_num) hr
    have h2 : (2:ℝ)^r ≤ (r:ℝ)^r := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr) r
    norm_num at h1
    linarith
  have hle4 : (4:ℝ) ≤ 2 * (r:ℝ) * (d:ℝ) := by
    have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    nlinarith
  have he : Real.log 4 ≤ Real.log (2 * r * d) := Real.log_le_log (by norm_num) hle4
  have hlog4 : (363408:ℝ) ≤ 262144 * Real.log 4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [h4]
    nlinarith [Real.log_two_gt_d9]
  have hlog4nn : (0:ℝ) ≤ Real.log 4 := by
    have : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hstep1 : 2 * (4 * (32768 * (d:ℝ))) ≤
      2 * ((r:ℝ)^r * ((32*d:ℝ)^(r+1) * ∏ j : Fin r, σ j)) := by
    have h4c : (4:ℝ) * (32768 * (d:ℝ)) ≤
        (r:ℝ)^r * ((32*d:ℝ)^(r+1) * ∏ j : Fin r, σ j) :=
      mul_le_mul hb hc (by positivity) (by positivity)
    linarith [h4c]
  have hXn : (0:ℝ) ≤ 2 * ((r:ℝ)^r * ((32*d:ℝ)^(r+1) * ∏ j : Fin r, σ j)) := by
    have h1 : (0:ℝ) ≤ (r:ℝ)^r := pow_nonneg (by positivity) r
    have h2 : (0:ℝ) ≤ (32*d:ℝ)^(r+1) := pow_nonneg (by positivity) _
    positivity
  have hstep1' : 2 * (4 * (32768 * (d:ℝ))) * Real.log 4
      ≤ 2 * ((r:ℝ)^r * ((32*d:ℝ)^(r+1) * ∏ j : Fin r, σ j)) * Real.log 4 :=
    mul_le_mul_of_nonneg_right hstep1 hlog4nn
  have hstep2 : 2 * ((r:ℝ)^r * ((32*d:ℝ)^(r+1) * ∏ j : Fin r, σ j)) * Real.log 4
      ≤ 2 * ((r:ℝ)^r * ((32*d:ℝ)^(r+1) * ∏ j : Fin r, σ j)) * Real.log (2 * r * d) :=
    mul_le_mul_of_nonneg_left he hXn
  have hpd : pD r d σ =
      2 * ((r:ℝ)^r * ((32*d:ℝ)^(r+1) * ∏ j : Fin r, σ j)) * Real.log (2 * r * d) := by
    rw [pD]; ring
  have hstart : 363408 * (d:ℝ) ≤ 2 * (4 * (32768 * (d:ℝ))) * Real.log 4 := by
    have := mul_le_mul_of_nonneg_right hlog4 (le_of_lt hdr)
    nlinarith [this]
  rw [hpd]
  linarith [hstart, hstep1', hstep2]

/-- `pD r d σ ≥ 363408 * d` under `r ≥ 2`, `σ j ≥ 1/d`, `d = [K:ℚ]`.
Since `∏ j, σ j ≥ (1/d)^r` and `(32d)^(r+1) / d^r = 32^(r+1) * d ≥ 32^3`:
`pD = 2*r^r*(32d)^(r+1)*log(2rd)*∏σ ≥ 2*4*32768*log 4 * d ≥ 363408*d`. In particular `pD > 0`. -/
theorem D_ge {K : Type*} [Field K] [NumberField K] {r : ℕ} (hr : 2 ≤ r)
    (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j) :
    363408 * (Module.finrank ℚ K : ℝ) ≤ pD r (Module.finrank ℚ K) σ := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  exact bwLocal261_pD_ge_of hr hd σ hσ

end Work.BW

end

/- SOURCE: Submission.Work.BW.aux_poly_arith -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

private lemma bwLocal262_one_le_mul_real' {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have h := mul_le_mul ha hb zero_le_one (le_trans zero_le_one ha)
  simpa using h

set_option maxHeartbeats 4000000 in
theorem aux_poly_arith {K : Type*} [Field K] [NumberField K] {r : ℕ} (hr : 2 ≤ r)
    (h : ℕ) (hh : 19 ≤ h) (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j) :
    let d : ℝ := Module.finrank ℚ K
    let D : ℝ := pD r (Module.finrank ℚ K) σ
    let S : ℕ := pS r (Module.finrank ℚ K) h
    let D0 : ℕ := pD0 r (Module.finrank ℚ K) σ
    let Dj : Fin r → ℕ := pDj r (Module.finrank ℚ K) σ
    let Mu : ℕ := h * (D0 + 1) * ∏ j, (Dj j + 1)
    let Me : ℕ := Fintype.card (AuxEqnIdx r S (pT r (Module.finrank ℚ K) σ))
    let rho : ℝ := (Me : ℝ) / ((Mu : ℝ) - Me)
    (1 / 2) * d * rho * Real.log (Mu : ℝ) + d ^ 2 * ((∑ j, σ j) + (1 / 2) * r * Real.log 2)
      + d * rho * (1.7 * (h : ℝ) * (11.75 * r * D)
          + (D / d) * ((S : ℝ) * (S + 1) / (2 * (S : ℝ) + 1)))
      ≤ 0.85 * (S : ℝ) * D := by
  dsimp only
  have hdn : 1 ≤ Module.finrank ℚ K := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨1, one_ne_zero⟩
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
  set D : ℝ := pD r (Module.finrank ℚ K) σ with hD
  set S : ℝ := (pS r (Module.finrank ℚ K) h : ℝ) with hS
  set Mu : ℝ := ((h * (pD0 r (Module.finrank ℚ K) σ + 1) *
    ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) : ℕ) : ℝ) with hMu
  set Me : ℝ := (Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
    (pT r (Module.finrank ℚ K) σ)) : ℝ) with hMe
  set rho : ℝ := Me / (Mu - Me) with hrho
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hh19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hd1 : (1:ℝ) ≤ d := by rw [hd]; exact_mod_cast hdn
  have hd0 : (0:ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hhpos : (0:ℝ) < (h:ℝ) := by linarith
  -- Mu facts
  have hMu_ge1_nat : 1 ≤ h * (pD0 r (Module.finrank ℚ K) σ + 1) *
      ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) := by
    have h1 : 1 ≤ h := by omega
    have h2 : 1 ≤ pD0 r (Module.finrank ℚ K) σ + 1 := Nat.le_add_left 1 _
    have h3 : 1 ≤ ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) :=
      Finset.one_le_prod (fun j _ => Nat.le_add_left 1 _)
    calc (1:ℕ) = 1 * 1 * 1 := by norm_num
      _ ≤ h * (pD0 r (Module.finrank ℚ K) σ + 1) * ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) := by
          gcongr
  have hMu_pos : 0 < Mu := by
    rw [hMu]; exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hMu_ge1_nat)
  have hMu_ge1 : (1:ℝ) ≤ Mu := by rw [hMu]; exact_mod_cast hMu_ge1_nat
  have hlogMu_nn : 0 ≤ Real.log Mu := Real.log_nonneg hMu_ge1
  -- rho bound from Mu >= 3.3 Me
  have hMe3 : (3.3:ℝ) * Me ≤ Mu := by
    rw [hMe, hMu]
    exact (Mu_ge_Me r h hr hh σ hσ).1
  have hsub_pos : 0 < Mu - Me := by nlinarith [hMe3, hMu_pos]
  have hρ : rho ≤ 0.435 := by
    rw [hrho, div_le_iff₀ hsub_pos]
    nlinarith [hMe3, hMu_pos]
  -- S is 16 r d h
  have hSeq : S = 16 * (r:ℝ) * d * (h:ℝ) := by
    rw [hS, hd]; unfold pS; push_cast; ring
  have hSge : (608:ℝ) ≤ S := by
    rw [hSeq]
    have h2 : (2:ℝ) ≤ (r:ℝ) := hr2
    have hd : (1:ℝ) ≤ d := hd1
    have hh2 : (19:ℝ) ≤ (h:ℝ) := hh19
    have hrd : (2*1:ℝ) ≤ (r:ℝ)*d := mul_le_mul h2 hd (by norm_num) (by linarith)
    have hrde : (2*1*19:ℝ) ≤ (r:ℝ)*d*(h:ℝ) := mul_le_mul hrd hh2 (by norm_num) (by positivity)
    linarith [hrde]
  -- D positive and >= d
  have hDpos : 0 < D := by rw [hD]; exact pD_pos hr hdn σ hσ
  have hrr : (4:ℝ) ≤ (r:ℝ)^r := by
    have h1 : (2:ℝ)^2 ≤ (r:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hr2 2
    have h2 : (r:ℝ)^2 ≤ (r:ℝ)^r := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ (r:ℝ)) hr
    calc (4:ℝ) = (2:ℝ)^2 := by norm_num
      _ ≤ (r:ℝ)^2 := h1
      _ ≤ (r:ℝ)^r := h2
  have hlog1 : (1:ℝ) ≤ Real.log (2*(r:ℝ)*d) := by
    rw [Real.le_log_iff_exp_le (by positivity : (0:ℝ) < 2*(r:ℝ)*d)]
    nlinarith [Real.exp_one_lt_d9, hr2, hd1]
  have hD_d : d ≤ D := by
    have hlow := pD_low hr hdn σ hσ
    rw [hD]
    rw [← hd] at hlow
    have h32 : (1:ℝ) ≤ (32:ℝ)^(r+1) := one_le_pow₀ (by norm_num)
    have hfac : (1:ℝ) ≤ 2*(r:ℝ)^r*(32:ℝ)^(r+1)*Real.log (2*(r:ℝ)*d) := by
      have h2 : (1:ℝ) ≤ 2*(r:ℝ)^r*(32:ℝ)^(r+1) :=
        bwLocal262_one_le_mul_real' (bwLocal262_one_le_mul_real' (by norm_num) (le_trans (by norm_num) hrr)) h32
      exact bwLocal262_one_le_mul_real' h2 hlog1
    nlinarith [hlow, hfac, hd1]
  -- the four term bounds
  have hlog : Real.log Mu ≤ 0.7*(r:ℝ)*(h:ℝ)*D := by
    have hDge : 363408*d ≤ D := by rw [hd, hD]; exact D_ge hr σ hσ
    have hD2 : (2:ℝ) ≤ D := by nlinarith [hDge, hd1]
    have hDnn : (0:ℝ) ≤ D := le_of_lt hDpos
    have hD0 : ((pD0 r (Module.finrank ℚ K) σ : ℕ) : ℝ) + 1 ≤ (r:ℝ)*D := by
      have hfl := pD0_le hr hdn σ hσ
      rw [← hD, ← hd] at hfl
      have hrD : (0:ℝ) ≤ (r:ℝ)*D := by positivity
      have h2 : (r:ℝ)*D/(2*Real.log (2*(r:ℝ)*d)) ≤ (r:ℝ)*D/2 :=
        div_le_div_of_nonneg_left hrD (by norm_num) (by linarith [hlog1])
      have h3 : (r:ℝ)*D/2 + 1 ≤ (r:ℝ)*D := by nlinarith [hrD, hD2, hr2]
      linarith [hfl, h2]
    have hDj : ∀ j, ((pDj r (Module.finrank ℚ K) σ j : ℕ) : ℝ) + 1 ≤ D := by
      intro j
      have hfl := pDj_le hr hdn σ hσ j
      rw [← hD, ← hd] at hfl
      have hσj : (1:ℝ) ≤ d*(σ j) := by
        have h := hσ j
        rw [div_le_iff₀ hd0] at h
        linarith [h]
      have hrdσ : (r:ℝ) ≤ (r:ℝ)*d*(σ j) := by nlinarith [hσj, hr2, le_of_lt hd0]
      have h1 : D/((r:ℝ)*d*σ j) ≤ D/(r:ℝ) :=
        div_le_div_of_nonneg_left hDnn hrpos hrdσ
      have h2r : D/(r:ℝ) ≤ D/2 := div_le_div_of_nonneg_left hDnn (by norm_num) (by linarith)
      linarith [hfl, h1, h2r]
    have hMu_le : Mu ≤ (h:ℝ)*((r:ℝ)*D)*D^r := by
      have hpr : ∏ j, (((pDj r (Module.finrank ℚ K) σ j : ℕ) : ℝ) + 1) ≤ D^r := by
        have h1 := prod_le_prod_of_nonneg (s := Finset.univ)
          (f := fun j : Fin r => ((pDj r (Module.finrank ℚ K) σ j : ℕ) : ℝ) + 1)
          (g := fun _ : Fin r => D) (fun j _ => by positivity) (fun j _ => hDj j)
        simpa [Finset.prod_const, Fintype.card_fin] using h1
      have hprodnn : (0:ℝ) ≤ ∏ j, (((pDj r (Module.finrank ℚ K) σ j : ℕ) : ℝ) + 1) :=
        Finset.prod_nonneg (fun j _ => by positivity)
      have hh0 : (0:ℝ) ≤ (h:ℝ) := by positivity
      calc Mu = (h:ℝ)*(((pD0 r (Module.finrank ℚ K) σ : ℕ) : ℝ) + 1)
            * ∏ j, (((pDj r (Module.finrank ℚ K) σ j : ℕ) : ℝ) + 1) := by
            rw [hMu]; push_cast; ring
        _ ≤ (h:ℝ)*((r:ℝ)*D)*D^r :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD0 hh0) hpr hprodnn (by positivity)
    have hlogMu : Real.log Mu ≤ Real.log ((h:ℝ)*((r:ℝ)*D)*D^r) :=
      Real.log_le_log hMu_pos hMu_le
    have heq : Real.log ((h:ℝ)*((r:ℝ)*D)*D^r)
        = Real.log (h:ℝ) + Real.log (r:ℝ) + Real.log D + (r:ℝ)*Real.log D := by
      have h1 : Real.log ((h:ℝ)*((r:ℝ)*D)*D^r)
          = Real.log ((h:ℝ)*((r:ℝ)*D)) + Real.log (D^r) :=
        Real.log_mul (by positivity) (by positivity)
      have h2 : Real.log ((h:ℝ)*((r:ℝ)*D)) = Real.log (h:ℝ) + Real.log ((r:ℝ)*D) :=
        Real.log_mul (ne_of_gt hhpos) (by positivity)
      have h3 : Real.log ((r:ℝ)*D) = Real.log (r:ℝ) + Real.log D :=
        Real.log_mul (ne_of_gt hrpos) (ne_of_gt hDpos)
      have h4 : Real.log (D^r) = (r:ℝ)*Real.log D := Real.log_pow D r
      rw [h1, h2, h3, h4]; ring
    have hbound : Real.log ((h:ℝ)*((r:ℝ)*D)*D^r) ≤ (h:ℝ) + (r:ℝ) + D + (r:ℝ)*D := by
      rw [heq]
      have hlh : Real.log (h:ℝ) ≤ (h:ℝ) := by
        have := Real.log_le_sub_one_of_pos hhpos; linarith
      have hlr : Real.log (r:ℝ) ≤ (r:ℝ) := by
        have := Real.log_le_sub_one_of_pos hrpos; linarith
      have hlD : Real.log D ≤ D := by
        have := Real.log_le_sub_one_of_pos hDpos; linarith
      have hmul : (r:ℝ)*Real.log D ≤ (r:ℝ)*D := mul_le_mul_of_nonneg_left hlD (le_of_lt hrpos)
      linarith [hlh, hlr, hlD, hmul]
    have hfinal1 : (h:ℝ) + (r:ℝ) + D + (r:ℝ)*D ≤ 0.7*(r:ℝ)*(h:ℝ)*D := by
      have hrDpos : 0 < (r:ℝ)*D := mul_pos hrpos hDpos
      have h1 : (h:ℝ) ≤ 0.07*(r:ℝ)*(h:ℝ)*D := by
        have : (1:ℝ) ≤ 0.07*(r:ℝ)*D := by nlinarith [hDge, hr2, hd1]
        nlinarith [this, hh19]
      have h2 : (r:ℝ) ≤ 0.07*(r:ℝ)*(h:ℝ)*D := by
        have : (1:ℝ) ≤ 0.07*(h:ℝ)*D := by nlinarith [hh19, hD2]
        nlinarith [this, hr2]
      have h3 : D ≤ 0.07*(r:ℝ)*(h:ℝ)*D := by
        have : (1:ℝ) ≤ 0.07*(r:ℝ)*(h:ℝ) := by nlinarith [hr2, hh19]
        nlinarith [this, hDnn]
      have h4 : (r:ℝ)*D ≤ 0.42*(r:ℝ)*(h:ℝ)*D := by
        have : (1:ℝ) ≤ 0.42*(h:ℝ) := by nlinarith [hh19]
        nlinarith [this, hrDpos]
      linarith [h1, h2, h3, h4]
    linarith [hlogMu, hbound, hfinal1]
  have hlogterm : (1/2)*d*rho*Real.log Mu ≤ 0.155*(r:ℝ)*d*(h:ℝ)*D := by
    have h1 : rho * Real.log Mu ≤ 0.435 * (0.7*(r:ℝ)*(h:ℝ)*D) := by
      nlinarith [hρ, hlog, hlogMu_nn]
    nlinarith [h1, hd0]
  have hsum : (∑ j, σ j) ≤ (r:ℝ) * d^(r-1) * ∏ j, σ j := by
    have := sigma_sum_le (K := K) σ hσ
    rw [hd]; exact this
  have hSig : d^2 * (∑ j, σ j) ≤ 0.5*(r:ℝ)*d*(h:ℝ)*D := by
    have hprod_nn : 0 ≤ ∏ j, σ j := Finset.prod_nonneg (fun j _ => by
      have hj := hσ j
      have hp : (0:ℝ) < 1/d := one_div_pos.mpr hd0
      linarith)
    have hstep : d^2 * (∑ j, σ j) ≤ d^2 * ((r:ℝ) * d^(r-1) * ∏ j, σ j) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hpow : d^2 * d^(r-1) = d^(r+1) := by rw [← pow_add]; congr 1; omega
    have hDdef : D = 2*(r:ℝ)^r*(32*d)^(r+1)*Real.log (2*(r:ℝ)*d)*∏ j, σ j := by
      rw [hD, hd]; unfold pD; ring
    have hFac : (1:ℝ) ≤ (h:ℝ)*(r:ℝ)^r*(32:ℝ)^(r+1)*d*Real.log (2*(r:ℝ)*d) := by
      have h32 : (1:ℝ) ≤ (32:ℝ)^(r+1) := one_le_pow₀ (by norm_num)
      have hh1 : (1:ℝ) ≤ (h:ℝ) := by linarith
      exact bwLocal262_one_le_mul_real' (bwLocal262_one_le_mul_real' (bwLocal262_one_le_mul_real' (bwLocal262_one_le_mul_real' hh1 (le_trans (by norm_num) hrr)) h32) hd1) hlog1
    have heq : 0.5*(r:ℝ)*d*(h:ℝ)*D
        = ((r:ℝ) * d^(r+1) * ∏ j, σ j) * ((h:ℝ)*(r:ℝ)^r*(32:ℝ)^(r+1)*d*Real.log (2*(r:ℝ)*d)) := by
      rw [hDdef, mul_pow]; ring
    rw [heq]
    calc d^2 * (∑ j, σ j) ≤ d^2 * ((r:ℝ) * d^(r-1) * ∏ j, σ j) := hstep
      _ = (r:ℝ) * d^(r+1) * ∏ j, σ j := by rw [show d^2 * ((r:ℝ) * d^(r-1) * ∏ j, σ j)
            = (r:ℝ) * (d^2 * d^(r-1)) * ∏ j, σ j from by ring, hpow]
      _ ≤ ((r:ℝ) * d^(r+1) * ∏ j, σ j) * ((h:ℝ)*(r:ℝ)^r*(32:ℝ)^(r+1)*d*Real.log (2*(r:ℝ)*d)) :=
          le_mul_of_one_le_right (by positivity) hFac
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  have hlog2 : d^2 * ((1/2)*(r:ℝ)*Real.log 2) ≤ 0.45*(r:ℝ)*d*(h:ℝ)*D := by
    have hdD : d ≤ 0.9*(h:ℝ)*D := by nlinarith [hh19, hd1, hD_d, hDpos]
    have hkey : Real.log 2 * d^2 ≤ (0.9*(h:ℝ)*D) * d := by
      calc Real.log 2 * d^2 ≤ 1 * d^2 := mul_le_mul_of_nonneg_right hlog2le (by positivity)
        _ = d * d := by ring
        _ ≤ (0.9*(h:ℝ)*D) * d := mul_le_mul_of_nonneg_right hdD (le_of_lt hd0)
    calc d^2 * ((1/2)*(r:ℝ)*Real.log 2) = (1/2)*(r:ℝ) * (Real.log 2 * d^2) := by ring
      _ ≤ (1/2)*(r:ℝ) * ((0.9*(h:ℝ)*D) * d) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 0.45*(r:ℝ)*d*(h:ℝ)*D := by ring
  have hSpos : (0:ℝ) < S := by linarith [hSge]
  have hfrac : S*(S+1)/(2*S+1) ≤ 0.501*S := by
    have hpos : (0:ℝ) < 2*S+1 := by linarith [hSge]
    have h501 : (S+1)/(2*S+1) ≤ 0.501 := by
      rw [div_le_iff₀ hpos]; linarith [hSge]
    rw [mul_div_assoc]
    have := mul_le_mul_of_nonneg_left h501 (le_of_lt hSpos)
    linarith [this]
  have hbr : d*rho*(1.7*(h:ℝ)*(11.75*(r:ℝ)*D) + (D/d)*(S*(S+1)/(2*S+1)))
      ≤ 12.2*(r:ℝ)*d*(h:ℝ)*D := by
    set X : ℝ := 1.7*(h:ℝ)*(11.75*(r:ℝ)*D) + (D/d)*(S*(S+1)/(2*S+1)) with hX
    have hXnn : 0 ≤ X := by
      rw [hX]
      apply add_nonneg (by positivity)
      apply mul_nonneg
      · exact div_nonneg (le_of_lt hDpos) (le_of_lt hd0)
      · positivity
    have hdX : d*X = 19.975*(r:ℝ)*d*(h:ℝ)*D + D*(S*(S+1)/(2*S+1)) := by
      rw [hX]; field_simp; ring
    have hX3 : d*X ≤ 27.991*(r:ℝ)*d*(h:ℝ)*D := by
      rw [hdX]
      have h1 : D*(S*(S+1)/(2*S+1)) ≤ D*(0.501*S) :=
        mul_le_mul_of_nonneg_left hfrac (le_of_lt hDpos)
      rw [hSeq] at h1 ⊢
      linarith [h1]
    have hstep1 : d*rho*X ≤ d*(0.435*X) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ hXnn) (le_of_lt hd0)
    have hstep2 : d*(0.435*X) ≤ 12.2*(r:ℝ)*d*(h:ℝ)*D := by
      have hdX2 : d*(0.435*X) = 0.435*(d*X) := by ring
      rw [hdX2]
      calc 0.435*(d*X) ≤ 0.435*(27.991*(r:ℝ)*d*(h:ℝ)*D) :=
            mul_le_mul_of_nonneg_left hX3 (by norm_num)
        _ = (0.435*27.991)*((r:ℝ)*d*(h:ℝ)*D) := by ring
        _ ≤ 12.2*((r:ℝ)*d*(h:ℝ)*D) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 12.2*(r:ℝ)*d*(h:ℝ)*D := by ring
    calc d*rho*X ≤ d*(0.435*X) := hstep1
      _ ≤ 12.2*(r:ℝ)*d*(h:ℝ)*D := hstep2
  have hfinal : 1 / 2 * d * rho * Real.log Mu + d ^ 2 * (∑ j, σ j)
      + d ^ 2 * ((1/2)*(r:ℝ)*Real.log 2)
      + d * rho * (1.7 * (h:ℝ) * (11.75 * (r:ℝ) * D) + (D / d) * (S * (S + 1) / (2 * S + 1)))
      ≤ 13.6*(r:ℝ)*d*(h:ℝ)*D := by
    have hnn : (0:ℝ) ≤ (r:ℝ)*d*(h:ℝ)*D := by positivity
    linarith [hlogterm, hSig, hlog2, hbr, hnn]
  calc 1 / 2 * d * rho * Real.log Mu
        + d ^ 2 * ((∑ j, σ j) + (1/2)*(r:ℝ)*Real.log 2)
        + d * rho * (1.7 * (h:ℝ) * (11.75 * (r:ℝ) * D) + (D / d) * (S * (S + 1) / (2 * S + 1)))
      = 1 / 2 * d * rho * Real.log Mu + d ^ 2 * (∑ j, σ j) + d ^ 2 * ((1/2)*(r:ℝ)*Real.log 2)
        + d * rho * (1.7 * (h:ℝ) * (11.75 * (r:ℝ) * D) + (D / d) * (S * (S + 1) / (2 * S + 1))) := by ring
    _ ≤ 13.6*(r:ℝ)*d*(h:ℝ)*D := hfinal
    _ = 0.85 * S * D := by rw [hSeq]; ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.aux_poly_arith_core -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

private lemma bwLocal263_one_le_mul_real' {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have h := mul_le_mul ha hb zero_le_one (le_trans zero_le_one ha)
  simpa using h

set_option maxHeartbeats 4000000 in
/-- The three arithmetic terms of `aux_poly_arith` (BW (12)) -- the `log Mu` term, the `d^2` term
and the `rho` term -- are together at most `13.4 r d h D`.  This is exactly the intermediate bound
established inside the (proved) `aux_poly_arith` proof (`0.155 + 0.5 + 0.45 + 12.2 = 13.305`
units of `r d h D`), with the final constant `13.6` of that proof relaxed to `13.4`.  It is the
input to `aux_poly_arith_ball`, which adds the Siegel term `d log(4 d Mu)` on top. -/
theorem aux_poly_arith_core {K : Type*} [Field K] [NumberField K] {r : ℕ} (hr : 2 ≤ r)
    (h : ℕ) (hh : 19 ≤ h) (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j) :
    let d : ℝ := Module.finrank ℚ K
    let D : ℝ := pD r (Module.finrank ℚ K) σ
    let S : ℕ := pS r (Module.finrank ℚ K) h
    let D0 : ℕ := pD0 r (Module.finrank ℚ K) σ
    let Dj : Fin r → ℕ := pDj r (Module.finrank ℚ K) σ
    let Mu : ℕ := h * (D0 + 1) * ∏ j, (Dj j + 1)
    let Me : ℕ := Fintype.card (AuxEqnIdx r S (pT r (Module.finrank ℚ K) σ))
    let rho : ℝ := (Me : ℝ) / ((Mu : ℝ) - Me)
    (1 / 2) * d * rho * Real.log (Mu : ℝ) + d ^ 2 * ((∑ j, σ j) + (1 / 2) * r * Real.log 2)
      + d * rho * (1.7 * (h : ℝ) * (11.75 * r * D)
          + (D / d) * ((S : ℝ) * (S + 1) / (2 * (S : ℝ) + 1)))
      ≤ 13.4 * (r : ℝ) * d * (h : ℝ) * D := by
  dsimp only
  have hdn : 1 ≤ Module.finrank ℚ K := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨1, one_ne_zero⟩
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
  set D : ℝ := pD r (Module.finrank ℚ K) σ with hD
  set S : ℝ := (pS r (Module.finrank ℚ K) h : ℝ) with hS
  set Mu : ℝ := ((h * (pD0 r (Module.finrank ℚ K) σ + 1) *
    ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) : ℕ) : ℝ) with hMu
  set Me : ℝ := (Fintype.card (AuxEqnIdx r (pS r (Module.finrank ℚ K) h)
    (pT r (Module.finrank ℚ K) σ)) : ℝ) with hMe
  set rho : ℝ := Me / (Mu - Me) with hrho
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hh19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hd1 : (1:ℝ) ≤ d := by rw [hd]; exact_mod_cast hdn
  have hd0 : (0:ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hhpos : (0:ℝ) < (h:ℝ) := by linarith
  -- Mu facts
  have hMu_ge1_nat : 1 ≤ h * (pD0 r (Module.finrank ℚ K) σ + 1) *
      ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) := by
    have h1 : 1 ≤ h := by omega
    have h2 : 1 ≤ pD0 r (Module.finrank ℚ K) σ + 1 := Nat.le_add_left 1 _
    have h3 : 1 ≤ ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) :=
      Finset.one_le_prod (fun j _ => Nat.le_add_left 1 _)
    calc (1:ℕ) = 1 * 1 * 1 := by norm_num
      _ ≤ h * (pD0 r (Module.finrank ℚ K) σ + 1) * ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) := by
          gcongr
  have hMu_pos : 0 < Mu := by
    rw [hMu]; exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hMu_ge1_nat)
  have hMu_ge1 : (1:ℝ) ≤ Mu := by rw [hMu]; exact_mod_cast hMu_ge1_nat
  have hlogMu_nn : 0 ≤ Real.log Mu := Real.log_nonneg hMu_ge1
  -- rho bound from Mu >= 3.3 Me
  have hMe3 : (3.3:ℝ) * Me ≤ Mu := by
    rw [hMe, hMu]
    exact (Mu_ge_Me r h hr hh σ hσ).1
  have hsub_pos : 0 < Mu - Me := by nlinarith [hMe3, hMu_pos]
  have hρ : rho ≤ 0.435 := by
    rw [hrho, div_le_iff₀ hsub_pos]
    nlinarith [hMe3, hMu_pos]
  -- S is 16 r d h
  have hSeq : S = 16 * (r:ℝ) * d * (h:ℝ) := by
    rw [hS, hd]; unfold pS; push_cast; ring
  have hSge : (608:ℝ) ≤ S := by
    rw [hSeq]
    have h2 : (2:ℝ) ≤ (r:ℝ) := hr2
    have hd : (1:ℝ) ≤ d := hd1
    have hh2 : (19:ℝ) ≤ (h:ℝ) := hh19
    have hrd : (2*1:ℝ) ≤ (r:ℝ)*d := mul_le_mul h2 hd (by norm_num) (by linarith)
    have hrde : (2*1*19:ℝ) ≤ (r:ℝ)*d*(h:ℝ) := mul_le_mul hrd hh2 (by norm_num) (by positivity)
    linarith [hrde]
  -- D positive and >= d
  have hDpos : 0 < D := by rw [hD]; exact pD_pos hr hdn σ hσ
  have hrr : (4:ℝ) ≤ (r:ℝ)^r := by
    have h1 : (2:ℝ)^2 ≤ (r:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hr2 2
    have h2 : (r:ℝ)^2 ≤ (r:ℝ)^r := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ (r:ℝ)) hr
    calc (4:ℝ) = (2:ℝ)^2 := by norm_num
      _ ≤ (r:ℝ)^2 := h1
      _ ≤ (r:ℝ)^r := h2
  have hlog1 : (1:ℝ) ≤ Real.log (2*(r:ℝ)*d) := by
    rw [Real.le_log_iff_exp_le (by positivity : (0:ℝ) < 2*(r:ℝ)*d)]
    nlinarith [Real.exp_one_lt_d9, hr2, hd1]
  have hD_d : d ≤ D := by
    have hlow := pD_low hr hdn σ hσ
    rw [hD]
    rw [← hd] at hlow
    have h32 : (1:ℝ) ≤ (32:ℝ)^(r+1) := one_le_pow₀ (by norm_num)
    have hfac : (1:ℝ) ≤ 2*(r:ℝ)^r*(32:ℝ)^(r+1)*Real.log (2*(r:ℝ)*d) := by
      have h2 : (1:ℝ) ≤ 2*(r:ℝ)^r*(32:ℝ)^(r+1) :=
        bwLocal263_one_le_mul_real' (bwLocal263_one_le_mul_real' (by norm_num) (le_trans (by norm_num) hrr)) h32
      exact bwLocal263_one_le_mul_real' h2 hlog1
    nlinarith [hlow, hfac, hd1]
  -- the four term bounds
  have hlog : Real.log Mu ≤ 0.7*(r:ℝ)*(h:ℝ)*D := by
    have hDge : 363408*d ≤ D := by rw [hd, hD]; exact D_ge hr σ hσ
    have hD2 : (2:ℝ) ≤ D := by nlinarith [hDge, hd1]
    have hDnn : (0:ℝ) ≤ D := le_of_lt hDpos
    have hD0 : ((pD0 r (Module.finrank ℚ K) σ : ℕ) : ℝ) + 1 ≤ (r:ℝ)*D := by
      have hfl := pD0_le hr hdn σ hσ
      rw [← hD, ← hd] at hfl
      have hrD : (0:ℝ) ≤ (r:ℝ)*D := by positivity
      have h2 : (r:ℝ)*D/(2*Real.log (2*(r:ℝ)*d)) ≤ (r:ℝ)*D/2 :=
        div_le_div_of_nonneg_left hrD (by norm_num) (by linarith [hlog1])
      have h3 : (r:ℝ)*D/2 + 1 ≤ (r:ℝ)*D := by nlinarith [hrD, hD2, hr2]
      linarith [hfl, h2]
    have hDj : ∀ j, ((pDj r (Module.finrank ℚ K) σ j : ℕ) : ℝ) + 1 ≤ D := by
      intro j
      have hfl := pDj_le hr hdn σ hσ j
      rw [← hD, ← hd] at hfl
      have hσj : (1:ℝ) ≤ d*(σ j) := by
        have h := hσ j
        rw [div_le_iff₀ hd0] at h
        linarith [h]
      have hrdσ : (r:ℝ) ≤ (r:ℝ)*d*(σ j) := by nlinarith [hσj, hr2, le_of_lt hd0]
      have h1 : D/((r:ℝ)*d*σ j) ≤ D/(r:ℝ) :=
        div_le_div_of_nonneg_left hDnn hrpos hrdσ
      have h2r : D/(r:ℝ) ≤ D/2 := div_le_div_of_nonneg_left hDnn (by norm_num) (by linarith)
      linarith [hfl, h1, h2r]
    have hMu_le : Mu ≤ (h:ℝ)*((r:ℝ)*D)*D^r := by
      have hpr : ∏ j, (((pDj r (Module.finrank ℚ K) σ j : ℕ) : ℝ) + 1) ≤ D^r := by
        have h1 := prod_le_prod_of_nonneg (s := Finset.univ)
          (f := fun j : Fin r => ((pDj r (Module.finrank ℚ K) σ j : ℕ) : ℝ) + 1)
          (g := fun _ : Fin r => D) (fun j _ => by positivity) (fun j _ => hDj j)
        simpa [Finset.prod_const, Fintype.card_fin] using h1
      have hprodnn : (0:ℝ) ≤ ∏ j, (((pDj r (Module.finrank ℚ K) σ j : ℕ) : ℝ) + 1) :=
        Finset.prod_nonneg (fun j _ => by positivity)
      have hh0 : (0:ℝ) ≤ (h:ℝ) := by positivity
      calc Mu = (h:ℝ)*(((pD0 r (Module.finrank ℚ K) σ : ℕ) : ℝ) + 1)
            * ∏ j, (((pDj r (Module.finrank ℚ K) σ j : ℕ) : ℝ) + 1) := by
            rw [hMu]; push_cast; ring
        _ ≤ (h:ℝ)*((r:ℝ)*D)*D^r :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD0 hh0) hpr hprodnn (by positivity)
    have hlogMu : Real.log Mu ≤ Real.log ((h:ℝ)*((r:ℝ)*D)*D^r) :=
      Real.log_le_log hMu_pos hMu_le
    have heq : Real.log ((h:ℝ)*((r:ℝ)*D)*D^r)
        = Real.log (h:ℝ) + Real.log (r:ℝ) + Real.log D + (r:ℝ)*Real.log D := by
      have h1 : Real.log ((h:ℝ)*((r:ℝ)*D)*D^r)
          = Real.log ((h:ℝ)*((r:ℝ)*D)) + Real.log (D^r) :=
        Real.log_mul (by positivity) (by positivity)
      have h2 : Real.log ((h:ℝ)*((r:ℝ)*D)) = Real.log (h:ℝ) + Real.log ((r:ℝ)*D) :=
        Real.log_mul (ne_of_gt hhpos) (by positivity)
      have h3 : Real.log ((r:ℝ)*D) = Real.log (r:ℝ) + Real.log D :=
        Real.log_mul (ne_of_gt hrpos) (ne_of_gt hDpos)
      have h4 : Real.log (D^r) = (r:ℝ)*Real.log D := Real.log_pow D r
      rw [h1, h2, h3, h4]; ring
    have hbound : Real.log ((h:ℝ)*((r:ℝ)*D)*D^r) ≤ (h:ℝ) + (r:ℝ) + D + (r:ℝ)*D := by
      rw [heq]
      have hlh : Real.log (h:ℝ) ≤ (h:ℝ) := by
        have := Real.log_le_sub_one_of_pos hhpos; linarith
      have hlr : Real.log (r:ℝ) ≤ (r:ℝ) := by
        have := Real.log_le_sub_one_of_pos hrpos; linarith
      have hlD : Real.log D ≤ D := by
        have := Real.log_le_sub_one_of_pos hDpos; linarith
      have hmul : (r:ℝ)*Real.log D ≤ (r:ℝ)*D := mul_le_mul_of_nonneg_left hlD (le_of_lt hrpos)
      linarith [hlh, hlr, hlD, hmul]
    have hfinal1 : (h:ℝ) + (r:ℝ) + D + (r:ℝ)*D ≤ 0.7*(r:ℝ)*(h:ℝ)*D := by
      have hrDpos : 0 < (r:ℝ)*D := mul_pos hrpos hDpos
      have h1 : (h:ℝ) ≤ 0.07*(r:ℝ)*(h:ℝ)*D := by
        have : (1:ℝ) ≤ 0.07*(r:ℝ)*D := by nlinarith [hDge, hr2, hd1]
        nlinarith [this, hh19]
      have h2 : (r:ℝ) ≤ 0.07*(r:ℝ)*(h:ℝ)*D := by
        have : (1:ℝ) ≤ 0.07*(h:ℝ)*D := by nlinarith [hh19, hD2]
        nlinarith [this, hr2]
      have h3 : D ≤ 0.07*(r:ℝ)*(h:ℝ)*D := by
        have : (1:ℝ) ≤ 0.07*(r:ℝ)*(h:ℝ) := by nlinarith [hr2, hh19]
        nlinarith [this, hDnn]
      have h4 : (r:ℝ)*D ≤ 0.42*(r:ℝ)*(h:ℝ)*D := by
        have : (1:ℝ) ≤ 0.42*(h:ℝ) := by nlinarith [hh19]
        nlinarith [this, hrDpos]
      linarith [h1, h2, h3, h4]
    linarith [hlogMu, hbound, hfinal1]
  have hlogterm : (1/2)*d*rho*Real.log Mu ≤ 0.155*(r:ℝ)*d*(h:ℝ)*D := by
    have h1 : rho * Real.log Mu ≤ 0.435 * (0.7*(r:ℝ)*(h:ℝ)*D) := by
      nlinarith [hρ, hlog, hlogMu_nn]
    nlinarith [h1, hd0]
  have hsum : (∑ j, σ j) ≤ (r:ℝ) * d^(r-1) * ∏ j, σ j := by
    have := sigma_sum_le (K := K) σ hσ
    rw [hd]; exact this
  have hSig : d^2 * (∑ j, σ j) ≤ 0.5*(r:ℝ)*d*(h:ℝ)*D := by
    have hprod_nn : 0 ≤ ∏ j, σ j := Finset.prod_nonneg (fun j _ => by
      have hj := hσ j
      have hp : (0:ℝ) < 1/d := one_div_pos.mpr hd0
      linarith)
    have hstep : d^2 * (∑ j, σ j) ≤ d^2 * ((r:ℝ) * d^(r-1) * ∏ j, σ j) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hpow : d^2 * d^(r-1) = d^(r+1) := by rw [← pow_add]; congr 1; omega
    have hDdef : D = 2*(r:ℝ)^r*(32*d)^(r+1)*Real.log (2*(r:ℝ)*d)*∏ j, σ j := by
      rw [hD, hd]; unfold pD; ring
    have hFac : (1:ℝ) ≤ (h:ℝ)*(r:ℝ)^r*(32:ℝ)^(r+1)*d*Real.log (2*(r:ℝ)*d) := by
      have h32 : (1:ℝ) ≤ (32:ℝ)^(r+1) := one_le_pow₀ (by norm_num)
      have hh1 : (1:ℝ) ≤ (h:ℝ) := by linarith
      exact bwLocal263_one_le_mul_real' (bwLocal263_one_le_mul_real' (bwLocal263_one_le_mul_real' (bwLocal263_one_le_mul_real' hh1 (le_trans (by norm_num) hrr)) h32) hd1) hlog1
    have heq : 0.5*(r:ℝ)*d*(h:ℝ)*D
        = ((r:ℝ) * d^(r+1) * ∏ j, σ j) * ((h:ℝ)*(r:ℝ)^r*(32:ℝ)^(r+1)*d*Real.log (2*(r:ℝ)*d)) := by
      rw [hDdef, mul_pow]; ring
    rw [heq]
    calc d^2 * (∑ j, σ j) ≤ d^2 * ((r:ℝ) * d^(r-1) * ∏ j, σ j) := hstep
      _ = (r:ℝ) * d^(r+1) * ∏ j, σ j := by rw [show d^2 * ((r:ℝ) * d^(r-1) * ∏ j, σ j)
            = (r:ℝ) * (d^2 * d^(r-1)) * ∏ j, σ j from by ring, hpow]
      _ ≤ ((r:ℝ) * d^(r+1) * ∏ j, σ j) * ((h:ℝ)*(r:ℝ)^r*(32:ℝ)^(r+1)*d*Real.log (2*(r:ℝ)*d)) :=
          le_mul_of_one_le_right (by positivity) hFac
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  have hlog2 : d^2 * ((1/2)*(r:ℝ)*Real.log 2) ≤ 0.45*(r:ℝ)*d*(h:ℝ)*D := by
    have hdD : d ≤ 0.9*(h:ℝ)*D := by nlinarith [hh19, hd1, hD_d, hDpos]
    have hkey : Real.log 2 * d^2 ≤ (0.9*(h:ℝ)*D) * d := by
      calc Real.log 2 * d^2 ≤ 1 * d^2 := mul_le_mul_of_nonneg_right hlog2le (by positivity)
        _ = d * d := by ring
        _ ≤ (0.9*(h:ℝ)*D) * d := mul_le_mul_of_nonneg_right hdD (le_of_lt hd0)
    calc d^2 * ((1/2)*(r:ℝ)*Real.log 2) = (1/2)*(r:ℝ) * (Real.log 2 * d^2) := by ring
      _ ≤ (1/2)*(r:ℝ) * ((0.9*(h:ℝ)*D) * d) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 0.45*(r:ℝ)*d*(h:ℝ)*D := by ring
  have hSpos : (0:ℝ) < S := by linarith [hSge]
  have hfrac : S*(S+1)/(2*S+1) ≤ 0.501*S := by
    have hpos : (0:ℝ) < 2*S+1 := by linarith [hSge]
    have h501 : (S+1)/(2*S+1) ≤ 0.501 := by
      rw [div_le_iff₀ hpos]; linarith [hSge]
    rw [mul_div_assoc]
    have := mul_le_mul_of_nonneg_left h501 (le_of_lt hSpos)
    linarith [this]
  have hbr : d*rho*(1.7*(h:ℝ)*(11.75*(r:ℝ)*D) + (D/d)*(S*(S+1)/(2*S+1)))
      ≤ 12.2*(r:ℝ)*d*(h:ℝ)*D := by
    set X : ℝ := 1.7*(h:ℝ)*(11.75*(r:ℝ)*D) + (D/d)*(S*(S+1)/(2*S+1)) with hX
    have hXnn : 0 ≤ X := by
      rw [hX]
      apply add_nonneg (by positivity)
      apply mul_nonneg
      · exact div_nonneg (le_of_lt hDpos) (le_of_lt hd0)
      · positivity
    have hdX : d*X = 19.975*(r:ℝ)*d*(h:ℝ)*D + D*(S*(S+1)/(2*S+1)) := by
      rw [hX]; field_simp; ring
    have hX3 : d*X ≤ 27.991*(r:ℝ)*d*(h:ℝ)*D := by
      rw [hdX]
      have h1 : D*(S*(S+1)/(2*S+1)) ≤ D*(0.501*S) :=
        mul_le_mul_of_nonneg_left hfrac (le_of_lt hDpos)
      rw [hSeq] at h1 ⊢
      linarith [h1]
    have hstep1 : d*rho*X ≤ d*(0.435*X) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ hXnn) (le_of_lt hd0)
    have hstep2 : d*(0.435*X) ≤ 12.2*(r:ℝ)*d*(h:ℝ)*D := by
      have hdX2 : d*(0.435*X) = 0.435*(d*X) := by ring
      rw [hdX2]
      calc 0.435*(d*X) ≤ 0.435*(27.991*(r:ℝ)*d*(h:ℝ)*D) :=
            mul_le_mul_of_nonneg_left hX3 (by norm_num)
        _ = (0.435*27.991)*((r:ℝ)*d*(h:ℝ)*D) := by ring
        _ ≤ 12.2*((r:ℝ)*d*(h:ℝ)*D) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 12.2*(r:ℝ)*d*(h:ℝ)*D := by ring
    calc d*rho*X ≤ d*(0.435*X) := hstep1
      _ ≤ 12.2*(r:ℝ)*d*(h:ℝ)*D := hstep2
  have hfinal : 1 / 2 * d * rho * Real.log Mu + d ^ 2 * (∑ j, σ j)
      + d ^ 2 * ((1/2)*(r:ℝ)*Real.log 2)
      + d * rho * (1.7 * (h:ℝ) * (11.75 * (r:ℝ) * D) + (D / d) * (S * (S + 1) / (2 * S + 1)))
      ≤ 13.4*(r:ℝ)*d*(h:ℝ)*D := by
    have hnn : (0:ℝ) ≤ (r:ℝ)*d*(h:ℝ)*D := by positivity
    linarith [hlogterm, hSig, hlog2, hbr, hnn]

  calc 1 / 2 * d * rho * Real.log Mu
        + d ^ 2 * ((∑ j, σ j) + (1/2)*(r:ℝ)*Real.log 2)
        + d * rho * (1.7 * (h:ℝ) * (11.75 * (r:ℝ) * D) + (D / d) * (S * (S + 1) / (2 * S + 1)))
      = 1 / 2 * d * rho * Real.log Mu + d ^ 2 * (∑ j, σ j) + d ^ 2 * ((1/2)*(r:ℝ)*Real.log 2)
        + d * rho * (1.7 * (h:ℝ) * (11.75 * (r:ℝ) * D) + (D / d) * (S * (S + 1) / (2 * S + 1))) := by ring
    _ ≤ 13.4*(r:ℝ)*d*(h:ℝ)*D := hfinal

end Work.BW

end

/- SOURCE: Submission.Work.BW.aux_poly_arith_ball -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 4000000

/-! Guidance from the project lead (the requester):

LEAD NOTES (BW phase 5, requests/bw5/ROUTES.md below). Your node is `aux_poly_arith_ball`, part of the Vaaler-FREE Siegel route. It replaces vaalerSection with the inscribed-ellipsoid ball-section bound; the extra loss is d·log(4dN) ≈ 2·10⁻⁷·SD against a real margin of ≈ 0.20·SD in (12). aux_poly's statement is unchanged; its proof switches to siegel_numberField_ball + aux_poly_arith_ball. Import siblings; do not reprove them.

# BW leaves: route decisions for `siegel_numberField` and `ulcm_le_three_pow` (phase 5, 2026-09-28)

**Rules followed.** Everything was read-only. The only Lean runs were scratch
`lake env lean` checks on 3.144 under `MemoryMax=12G`. There was no dispatch and no messaging.

**Sources.**
* BW p. 23 (Lemma 1) and p. 37–45 (§12–15), read from the GDZ scan.
* The live workspace files: `aux_poly`, `aux_poly_arith`, `Mu_ge_Me`, `num_13`, `vaalerSection`
  and its imports, and `ulcm_le_three_pow`.
* The probes from H6 and H362.

**Scripts.** All in the session scratchpad: `mult/auxarith.py` (the (12) recomputation) and
`mult/lcm.py` (Hanson numerics). The checker test harnesses (`Chk.lean`, `Chk2.lean`,
`TestU.lean`, `TestS.lean`) are in `p2/`.

---

## (A) `siegel_numberField`: Vaaler is not needed

### The "0.0003·SD margin" in (12) is an artefact of BW's rounding

BW (p. 41) use `N ≥ 0.99eM`, which gives `M/(N−M) ≤ 0.592`. That comes from
`C(T+r,r) ≤ e^{r−1}(1+T/r)^r`, which throws away a factor `r!/(r^r e^{1−r}) ≈ √(2πr)/e`.

The workspace already proves the sharper bound `3.3·Me ≤ Mu` (`Mu_ge_Me`). With that, the proved
`aux_poly_arith` holds even with the loose coefficient `1.7hT` in place of BW's `1.271hT`.

**Exact evaluation of `aux_poly_arith`'s left side** (`mult/auxarith.py`), taking `σ_j = 1/d`,
which is the worst case:

| r | d | h | ρ = M/(N−M) | LHS / SD | margin to 0.85 SD |
|---|---|---|---|---|---|
| 2 | 1 | 19 | 0.370 | 0.646 | **0.204** |
| 2 | 5 | 19 | 0.369 | 0.646 | 0.204 |
| 3 | 1 | 19 | 0.287 | 0.502 | 0.348 |
| 10 | 1 | 19 | 0.140 | 0.245 | 0.605 |

So (12) has about **0.2·SD** of room, not 0.0003·SD.

### The exact loss of Vaaler-free Siegel lemmas against Bombieri–Vaaler

All heights below are relative to `F`, with `d = [F:ℚ]`. Transporting from `K' = ℚ(α')` to `K`
multiplies by `d/d'`, which turns `d'` into `d`.

* **Ball section (recommended).**
  * **Change.** Keep H6's Bombieri–Vaaler route: Minkowski I on the kernel lattice, the
    `covolumeKernel` duality, and the proved `gramHadamard`. Replace Vaaler's
    `vol(cube ∩ V) ≥ 2^k/√det` by the inscribed ellipsoid, `vol ≥ ω_k/√det`.
  * **Why it costs little.** `λ₁` worsens by the factor `2ω_k^{-1/k} ≤ √(2(k+2)/π) ≤ √(2k)`,
    with `k = d(N−M) ≤ dN`.
  * **Loss:** `(d/2)·log(2dN) ≤ d·log(4dN)`.
* **Box principle with Minkowski I in ideals** (the original "elementary variant").
  * **Change.** Scale row `i` by `c_i ∈ 𝔞_i^{-1}` with `N(c_i𝔞_i) ≤ √|D|` (Minkowski bound). Then
    pigeonhole on the lattice points of `𝒪^N` in a box.
  * **Loss:**
    * `(M/(N−M))·½d·log N`, because the full `log N` replaces the `½ log N`;
    * plus `d log 2` from the differences;
    * plus lattice-point-count error terms.

    The count errors are the Lean pain.
* **Size of either loss inside (12).** In the worst case the new term is
  `d·log(4d·Mu) / SD ≈ 2·10⁻⁷`. As a crude bound, `log N ≤ 0.001hT` (`num_13`) gives
  `≤ 0.00074·SD`. **Either loss fits the 0.2·SD margin by a factor of at least 250.**

**Thunder / Roy–Thunder** give sharper absolute Siegel lemmas, which are not needed here. Their
proofs also use Vaaler-type volume bounds.

**Cheapest route to Vaaler itself**, if someone wants it anyway:
* `vaalerSection` in the workspace has 0 own `sorry` but imports 4 sorried pieces:
  `vaalerPeakedDensity`, `isometricDelta`, `vaalerSliceWeight` and `vaalerFubiniSlice`.
* It can keep running in parallel. **Nothing depends on it any more** if the ball route is taken.

### The ball-route nodes (statements in this directory, elaborated on 3.144: 4 `sorry` warnings, no errors, no clashes)

| node | statement | size (k lines) |
|---|---|---|
| `ballSection` | `ω_k/√det(AᵀA) ≤ vol{x : ‖Ax‖_∞ ≤ 1}`, with `ω_k = π^{k/2}/Γ(k/2+1)` (ellipsoid ⊆ cube section) | 0.5–1.5 |
| `siegel_numberField_ball` | `siegel_numberField` plus `+ d·log(4dN)` | H6's assembly with the Vaaler call swapped (≈ unchanged) |
| `siegel_fintype_ball` | the `Fintype`-indexed form, as `siegel_fintype` | 0.1–0.3 |
| `aux_poly_arith_ball` | `aux_poly_arith` plus `+ d·log(4d·Mu)` on the left | 0.3–0.6 |

**What changes for the dispatched nodes.**
* **`aux_poly` keeps its statement** (`h(p) ≤ 0.85SD`). Its proof switches to the `_ball`
  pair.
* **Nothing downstream changes.**
* **Recommendation.** Dispatch the four `_ball` nodes now, and let H6 re-target its assembly to
  `ballSection`. Keep the Vaaler subtree only as a parallel option.

---

## (B) `ulcm_le_three_pow`: the finite check is cheap in the kernel if done right

### (i) How much slack there is

* **Where the bound is used.** `u(h) = lcm(1..h)` enters only through `Θ`, with `h ≥ 19`.
* **(12).** With the 0.2·SD margin above, (12) would tolerate `log u(h) ≤ c·h` for `c` far above
  `log 3`.
* **(13) is tight.** BW p. 43 budgets `(log u(h) − h)t₀ ≤ 0.1hT`, which is `num_13`'s second
  conjunct. That forces `log u(h) ≤ 1.1h`, so `c ≤ 1.1` (`log 3 = 1.0986`). The `0.203/0.204`
  constants propagate into (15), (16) and §19. A bound like `C·2.9^n` would therefore need
  `log C ≤ 0.67` at `h = 19`.
* **Chebyshev is not enough.** Chebyshev's `ψ(x) < 1.1056x` fails `1.1`.
* **Conclusion.** Re-budgeting (13) would churn dispatched statements. **Keep `3^k`.** The true
  maximum of `ψ(n)/n` is 1.0388, at `n = 113`.

### (ii) Cheapest verified-safe route: keep Hanson for `k ≥ 1024`, and do the finite part with a kernel checker

The heaviness came from how the finite check was done. `decide` over `Finset.lcm` or `norm_num`
over 1000 goals is heavy. A **structurally recursive Boolean checker** whose steps are the
kernel's GMP-accelerated `Nat.ble`, `Nat.lcm` and `Nat.mul`, run with **`decide +kernel`**, is
cheap.
* **This is not `native_decide`.** Axioms: `[propext, Classical.choice, Quot.sound]`.
* **Plain `decide`** hits the elaborator's recursion limit. `+kernel` skips the elaborator
  evaluation.
* **Measured on 3.144**, against the workspace's own `Work.BW.ulcm`:

| file | wall | max RSS |
|---|---|---|
| bare `import Mathlib` | 5.28 s | 6.88 GB |
| + checker for all `k < 4096` | 5.72 s | 6.96 GB |

  **So the checker costs +0.44 s and +77 MB for 4096 cases**, with numbers up to 6500 bits.
* **The complete tested code** is `ulcm_checker_tested.lean`: `ulcmChk`, `ulcm_succ_lcm`,
  `ulcmChk_sound`, `ulcmChk_4096 := by decide +kernel`, and `ulcm_le_three_pow_small`. It is a
  proof, not a stub (0.1k lines).
* **Plug-in.** Replace `ulcm_small` (the `k < 1024` branch) with `ulcm_le_three_pow_small`.
  Because the check now reaches 4096, the analytic Hanson part may start at any `N₀ ≤ 4096`.
* **Hanson's existing crude estimate is already enough above 1024.** It uses
  `log C(n) ≤ log n + log(n+1) + 1 + n·Lw(n)` with `Lw ≤ 1.0826`. (With the sharper
  Stirling/Robbins bounds, the worst-case uniform estimate fails only for `n ∈ [75, 94]`; see
  `mult/lcm.py`. Not needed.)
* **Numerics.** Hanson's `C(n) ≤ 3^n` holds for every `n < 5000`.
* **Same fix for `num_13`.** It only imports `ulcm_le_three_pow`, so it becomes sorry-free once
  that node lands.
-/

namespace Work.BW

/-- `Real.log x ≤ 0.05 * x` for `x ≥ 1600` (from `log x ≤ 2√x` and `√x ≥ 40`). -/
lemma bwLog_le_point05 {x : ℝ} (hx : 1600 ≤ x) : Real.log x ≤ 0.05 * x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ 2 * Real.sqrt x := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    linarith
  have hs : 40 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    linarith
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hsn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  nlinarith [hs, hs2, hsn]

/-- The Siegel term of `aux_poly_arith_ball`: `d · log (4 d Mu) ≤ 0.1 r d h D`.

Here `D₀ + 1 ≤ rD` and `D_j + 1 ≤ D` (from `pD0_le`, `pDj_le` of `split_aux`), so that
`Mu ≤ h·(rD)·D^r`, and with `D ≥ 363408 d ≥ 1600` (`D_ge`), `log D ≤ 0.05 D`, `d ≤ D`, we get
`log (4 d Mu) ≤ 3 + 0.05D + h + r + 0.075 rD`, whose `d`-fold is at most `0.1 r d h D`
(`r ≥ 2`, `h ≥ 19`, `D ≥ 1600`).  This is the input that `aux_poly_arith_ball` adds on top of the
`13.4 r d h D` of `aux_poly_arith_core`. -/
lemma log_four_mul_Mu_le {K : Type*} [Field K] [NumberField K] {r : ℕ} (hr : 2 ≤ r)
    (h : ℕ) (hh : 19 ≤ h) (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j) :
    let d : ℝ := Module.finrank ℚ K
    let D : ℝ := pD r (Module.finrank ℚ K) σ
    let D0 : ℕ := pD0 r (Module.finrank ℚ K) σ
    let Dj : Fin r → ℕ := pDj r (Module.finrank ℚ K) σ
    let Mu : ℕ := h * (D0 + 1) * ∏ j, (Dj j + 1)
    d * Real.log (4 * d * (Mu : ℝ)) ≤ 0.1 * (r : ℝ) * d * (h : ℝ) * D := by
  dsimp only
  have hdn : 1 ≤ Module.finrank ℚ K := by
    have := Module.finrank_pos (R := ℚ) (M := K); omega
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
  set D : ℝ := pD r (Module.finrank ℚ K) σ with hD
  set Mu : ℕ := h * (pD0 r (Module.finrank ℚ K) σ + 1) *
    ∏ j, (pDj r (Module.finrank ℚ K) σ j + 1) with hMu
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hh19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have hd1 : (1:ℝ) ≤ d := by rw [hd]; exact_mod_cast hdn
  have hd0 : (0:ℝ) < d := by linarith
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hhpos : (0:ℝ) < (h:ℝ) := by linarith
  have hDpos : 0 < D := by rw [hD]; exact pD_pos hr hdn σ hσ
  have hDge : 363408 * d ≤ D := by rw [hd, hD]; exact D_ge hr σ hσ
  have hD1600 : (1600:ℝ) ≤ D := by nlinarith [hDge, hd1]
  have hlogD : Real.log D ≤ 0.05 * D := bwLog_le_point05 hD1600
  have hdD : d ≤ D := by nlinarith [hDge, hd1]
  have hMu_eq : (Mu : ℝ) = (h:ℝ) * ((pD0 r (Module.finrank ℚ K) σ : ℝ) + 1)
      * ∏ j, ((pDj r (Module.finrank ℚ K) σ j : ℝ) + 1) := by
    rw [hMu]; push_cast; ring
  have hD0le : ((pD0 r (Module.finrank ℚ K) σ : ℝ) + 1) ≤ (r:ℝ) * D := by
    have hfl := pD0_le (r := r) (d := Module.finrank ℚ K) hr hdn σ hσ
    rw [← hD] at hfl
    have hL1 : (2:ℝ) ≤ 2 * Real.log (2 * (r:ℝ) * (Module.finrank ℚ K : ℝ)) := by
      have h := log_2rd_ge hr hdn
      linarith
    have h2 : (r:ℝ) * D / (2 * Real.log (2 * (r:ℝ) * (Module.finrank ℚ K : ℝ)))
        ≤ (r:ℝ) * D / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hL1
    have hrD : (2:ℝ) ≤ (r:ℝ) * D := by nlinarith [hr2, hD1600]
    linarith
  have hDjle : ∀ j : Fin r, ((pDj r (Module.finrank ℚ K) σ j : ℝ) + 1) ≤ D := by
    intro j
    have hfl := pDj_le (r := r) (d := Module.finrank ℚ K) hr hdn σ hσ j
    rw [← hD] at hfl
    have hσj : (1:ℝ) ≤ d * σ j := by
      have h2 := hσ j
      rw [div_le_iff₀ hd0] at h2
      linarith
    have hrdσ : (2:ℝ) ≤ (r:ℝ) * d * σ j := by nlinarith [hσj, hr2]
    have h1 : D / ((r:ℝ) * d * σ j) ≤ D / 2 :=
      div_le_div_of_nonneg_left (le_of_lt hDpos) (by norm_num) hrdσ
    have h2 : D / 2 + 1 ≤ D := by linarith
    linarith
  have hpr : ∏ j, ((pDj r (Module.finrank ℚ K) σ j : ℝ) + 1) ≤ D^r := by
    have h1 := prod_le_prod_of_nonneg (s := Finset.univ)
      (f := fun j : Fin r => ((pDj r (Module.finrank ℚ K) σ j : ℝ) + 1))
      (g := fun _ : Fin r => D) (fun j _ => by positivity) (fun j _ => hDjle j)
    simpa [Finset.prod_const, Fintype.card_fin] using h1
  have hprnn : (0:ℝ) ≤ ∏ j, ((pDj r (Module.finrank ℚ K) σ j : ℝ) + 1) :=
    Finset.prod_nonneg (fun j _ => by positivity)
  have hMu_le : (Mu : ℝ) ≤ (h:ℝ) * ((r:ℝ)*D) * D^r := by
    rw [hMu_eq]
    calc (h:ℝ) * ((pD0 r (Module.finrank ℚ K) σ : ℝ) + 1)
          * ∏ j, ((pDj r (Module.finrank ℚ K) σ j : ℝ) + 1)
        = (h:ℝ) * (((pD0 r (Module.finrank ℚ K) σ : ℝ) + 1)
            * ∏ j, ((pDj r (Module.finrank ℚ K) σ j : ℝ) + 1)) := by ring
      _ ≤ (h:ℝ) * (((r:ℝ)*D) * D^r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hD0le hpr hprnn (by positivity)) (le_of_lt hhpos)
      _ = (h:ℝ) * ((r:ℝ)*D) * D^r := by ring
  have h4dMu_le : 4 * d * (Mu:ℝ) ≤ 4 * d * ((h:ℝ) * ((r:ℝ)*D) * D^r) :=
    mul_le_mul_of_nonneg_left hMu_le (by positivity)
  have hpos1 : 0 < 4 * d * (Mu:ℝ) := by positivity
  have hlog_le : Real.log (4 * d * (Mu:ℝ))
      ≤ Real.log (4 * d * ((h:ℝ) * ((r:ℝ)*D) * D^r)) := Real.log_le_log hpos1 h4dMu_le
  have hsplit : Real.log (4 * d * ((h:ℝ) * ((r:ℝ)*D) * D^r))
      = Real.log 4 + Real.log d + Real.log (h:ℝ) + Real.log (r:ℝ)
        + ((r:ℝ)+1) * Real.log D := by
    have e1 : Real.log (4 * d * ((h:ℝ) * ((r:ℝ)*D) * D^r))
        = Real.log (4*d) + Real.log ((h:ℝ) * ((r:ℝ)*D) * D^r) :=
      Real.log_mul (by positivity) (by positivity)
    have e2 : Real.log (4*d) = Real.log 4 + Real.log d :=
      Real.log_mul (by norm_num) (ne_of_gt hd0)
    have e3 : Real.log ((h:ℝ) * ((r:ℝ)*D) * D^r)
        = Real.log ((h:ℝ) * ((r:ℝ)*D)) + Real.log (D^r) :=
      Real.log_mul (by positivity) (by positivity)
    have e4 : Real.log ((h:ℝ) * ((r:ℝ)*D)) = Real.log (h:ℝ) + Real.log ((r:ℝ)*D) :=
      Real.log_mul (ne_of_gt hhpos) (by positivity)
    have e5 : Real.log ((r:ℝ)*D) = Real.log (r:ℝ) + Real.log D :=
      Real.log_mul (ne_of_gt hrpos) (ne_of_gt hDpos)
    have e6 : Real.log (D^r) = (r:ℝ) * Real.log D := Real.log_pow D r
    rw [e1, e2, e3, e4, e5, e6]
    ring
  have hlogMu_le : Real.log (4 * d * (Mu:ℝ))
      ≤ 3 + 0.05 * D + (h:ℝ) + (r:ℝ) + 0.075 * (r:ℝ) * D := by
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4); linarith
    have hd' : Real.log d ≤ 0.05 * D := le_trans (Real.log_le_log hd0 hdD) hlogD
    have hh' : Real.log (h:ℝ) ≤ (h:ℝ) := by
      have := Real.log_le_sub_one_of_pos hhpos; linarith
    have hr' : Real.log (r:ℝ) ≤ (r:ℝ) := by
      have := Real.log_le_sub_one_of_pos hrpos; linarith
    have hD' : ((r:ℝ) + 1) * Real.log D ≤ 0.075 * (r:ℝ) * D := by
      have h1 : ((r:ℝ) + 1) * Real.log D ≤ ((r:ℝ) + 1) * (0.05 * D) :=
        mul_le_mul_of_nonneg_left hlogD (by linarith)
      nlinarith [h1, hr2, hDpos]
    linarith [hlog_le, hsplit, h4, hd', hh', hr', hD']
  have hrh : (2:ℝ) * 19 ≤ (r:ℝ) * (h:ℝ) := mul_le_mul hr2 hh19 (by norm_num) (by linarith)
  have hrhD : (2:ℝ) * 19 * 1600 ≤ (r:ℝ) * (h:ℝ) * D :=
    mul_le_mul hrh hD1600 (by norm_num) (by positivity)
  have h3d : 3 * d ≤ 0.005 * (r:ℝ) * d * (h:ℝ) * D := by nlinarith [hrhD, hd1]
  have hdD' : 0.05 * d * D ≤ 0.005 * (r:ℝ) * d * (h:ℝ) * D := by nlinarith [hrh, hd1, hDpos]
  have hdh : d * (h:ℝ) ≤ 0.005 * (r:ℝ) * d * (h:ℝ) * D := by nlinarith [hr2, hD1600, hd1]
  have hdr : d * (r:ℝ) ≤ 0.005 * (r:ℝ) * d * (h:ℝ) * D := by nlinarith [hh19, hD1600, hd1]
  have hrD' : 0.075 * (r:ℝ) * d * D ≤ 0.05 * (r:ℝ) * d * (h:ℝ) * D := by
    nlinarith [hh19, hd1, hr2, hDpos]
  calc d * Real.log (4 * d * (Mu:ℝ))
      ≤ d * (3 + 0.05 * D + (h:ℝ) + (r:ℝ) + 0.075 * (r:ℝ) * D) :=
        mul_le_mul_of_nonneg_left hlogMu_le (le_of_lt hd0)
    _ = 3*d + 0.05*d*D + d*(h:ℝ) + d*(r:ℝ) + 0.075*(r:ℝ)*d*D := by ring
    _ ≤ 0.1 * (r:ℝ) * d * (h:ℝ) * D := by linarith [h3d, hdD', hdh, hdr, hrD']


/-- The BW (12) arithmetic of `aux_poly_arith` with the extra Siegel loss `d log(4 d Mu)`
(`d' ≤ d` after transport from `ℚ(α')` to `K`). Recomputed margin: the proved left side is at most
`0.647 SD` (`rho ≤ 0.370` at `r = 2`, falling with `r`), and the new term is below `10⁻⁶ SD`.
Proof: `aux_poly_arith`'s bounds plus `log Mu ≤ 0.001 h T` (`num_13`, fourth conjunct) and
`d log(4d) ≤ 10⁻³ S D`. Size 0.3–0.6k. -/
theorem aux_poly_arith_ball {K : Type*} [Field K] [NumberField K] {r : ℕ} (hr : 2 ≤ r)
    (h : ℕ) (hh : 19 ≤ h) (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j) :
    let d : ℝ := Module.finrank ℚ K
    let D : ℝ := pD r (Module.finrank ℚ K) σ
    let S : ℕ := pS r (Module.finrank ℚ K) h
    let D0 : ℕ := pD0 r (Module.finrank ℚ K) σ
    let Dj : Fin r → ℕ := pDj r (Module.finrank ℚ K) σ
    let Mu : ℕ := h * (D0 + 1) * ∏ j, (Dj j + 1)
    let Me : ℕ := Fintype.card (AuxEqnIdx r S (pT r (Module.finrank ℚ K) σ))
    let rho : ℝ := (Me : ℝ) / ((Mu : ℝ) - Me)
    (1 / 2) * d * rho * Real.log (Mu : ℝ) + d ^ 2 * ((∑ j, σ j) + (1 / 2) * r * Real.log 2)
      + d * rho * (1.7 * (h : ℝ) * (11.75 * r * D)
          + (D / d) * ((S : ℝ) * (S + 1) / (2 * (S : ℝ) + 1)))
      + d * Real.log (4 * d * (Mu : ℝ))
      ≤ 0.85 * (S : ℝ) * D := by
  dsimp only
  have hcore := aux_poly_arith_core (K := K) hr h hh σ hσ
  dsimp only at hcore
  have hT4 := log_four_mul_Mu_le (K := K) hr h hh σ hσ
  dsimp only at hT4
  have hS : (pS r (Module.finrank ℚ K) h : ℝ) = 16 * (r:ℝ) * (Module.finrank ℚ K : ℝ) * (h:ℝ) := by
    simp only [pS]; push_cast; ring
  have hgoal : 0.85 * (pS r (Module.finrank ℚ K) h : ℝ) * pD r (Module.finrank ℚ K) σ
      = 13.6 * (r:ℝ) * (Module.finrank ℚ K : ℝ) * (h:ℝ) * pD r (Module.finrank ℚ K) σ := by
    rw [hS]; ring
  rw [hgoal]
  have hdn : 1 ≤ Module.finrank ℚ K := by
    have := Module.finrank_pos (R := ℚ) (M := K); omega
  have hR : (0:ℝ) ≤ (r:ℝ) * (Module.finrank ℚ K : ℝ) * (h:ℝ) * pD r (Module.finrank ℚ K) σ := by
    have h := pD_pos hr hdn σ hσ
    positivity
  linarith [hcore, hT4, hR]

end Work.BW

end

/- SOURCE: Submission.Work.BW.aux_poly_arith_final -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 4000000

/-! # BW (12): the final arithmetic, with room for the discriminant slack

`aux_poly_arith_ball` bounds the Siegel right-hand side by `0.85·S·D`, but its proof only
establishes `13.5·r·d·h·D = 0.84375·S·D` (via `aux_poly_arith_core`, `13.4`, plus
`log_four_mul_Mu_le`, `0.1`).  The `aux_poly` assembly needs a little of that slack: the
discriminant term is bounded by `discr_term_le_tiny` with an *additive* error `0.001·S·D`, so the
arithmetic input must hold with `0.849·S·D` on the right.  Since `13.5 ≤ 0.849·16 = 13.584` this is
free; we re-run `aux_poly_arith_ball`'s final bookkeeping with the tighter constant. -/

namespace Work.BW

theorem aux_poly_arith_final {K : Type*} [Field K] [NumberField K] {r : ℕ} (hr : 2 ≤ r)
    (h : ℕ) (hh : 19 ≤ h) (σ : Fin r → ℝ) (hσ : ∀ j, 1 / (Module.finrank ℚ K : ℝ) ≤ σ j) :
    let d : ℝ := Module.finrank ℚ K
    let D : ℝ := pD r (Module.finrank ℚ K) σ
    let S : ℕ := pS r (Module.finrank ℚ K) h
    let D0 : ℕ := pD0 r (Module.finrank ℚ K) σ
    let Dj : Fin r → ℕ := pDj r (Module.finrank ℚ K) σ
    let Mu : ℕ := h * (D0 + 1) * ∏ j, (Dj j + 1)
    let Me : ℕ := Fintype.card (AuxEqnIdx r S (pT r (Module.finrank ℚ K) σ))
    let rho : ℝ := (Me : ℝ) / ((Mu : ℝ) - Me)
    (1 / 2) * d * rho * Real.log (Mu : ℝ) + d ^ 2 * ((∑ j, σ j) + (1 / 2) * r * Real.log 2)
      + d * rho * (1.7 * (h : ℝ) * (11.75 * r * D)
          + (D / d) * ((S : ℝ) * (S + 1) / (2 * (S : ℝ) + 1)))
      + d * Real.log (4 * d * (Mu : ℝ))
      ≤ 0.849 * (S : ℝ) * D := by
  dsimp only
  have hcore := aux_poly_arith_core (K := K) hr h hh σ hσ
  dsimp only at hcore
  have hT4 := log_four_mul_Mu_le (K := K) hr h hh σ hσ
  dsimp only at hT4
  have hS : (pS r (Module.finrank ℚ K) h : ℝ) = 16 * (r:ℝ) * (Module.finrank ℚ K : ℝ) * (h:ℝ) := by
    simp only [pS]; push_cast; ring
  have hgoal : 0.849 * (pS r (Module.finrank ℚ K) h : ℝ) * pD r (Module.finrank ℚ K) σ
      = 13.584 * (r:ℝ) * (Module.finrank ℚ K : ℝ) * (h:ℝ) * pD r (Module.finrank ℚ K) σ := by
    rw [hS]; ring
  rw [hgoal]
  have hR : (0:ℝ) ≤ (r:ℝ) * (Module.finrank ℚ K : ℝ) * (h:ℝ) * pD r (Module.finrank ℚ K) σ := by
    have hdn : 1 ≤ Module.finrank ℚ K := by
      have := Module.finrank_pos (R := ℚ) (M := K); omega
    have hDpos : 0 < pD r (Module.finrank ℚ K) σ := pD_pos hr hdn σ hσ
    have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    have hh19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
    have hd1 : (1:ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hdn
    have h1 : (0:ℝ) ≤ (r:ℝ) * (Module.finrank ℚ K : ℝ) := by positivity
    have h2 : (0:ℝ) ≤ (h:ℝ) := by linarith
    positivity
  linarith [hcore, hT4, hR]

end Work.BW

end

/- SOURCE: Submission.Work.BW.monomialDefs -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Monomials in a tuple of generators of a number field

For a number field `F`, a tuple `β : Fin n → F`, and `d := Module.finrank ℚ F` we consider

* the *unrestricted* monomials `allMono β e = ∏ i, β i ^ (e i)`, for `e : Fin n → ℕ`;
* the *bounded* monomials `bMono β e = ∏ i, β i ^ (e i)`, for `e : Fin n → Fin d`
  (all exponents `< d`).

The point of the bounded ones is that there are only `d ^ n` of them, while (when `β` generates
`F` over `ℚ`) they already span `F`, so one can extract a `ℚ`-basis of `F` consisting of
monomials with exponents `< d`.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace Work.BW

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}

/-- The unrestricted monomial `∏ i, β i ^ (e i)`. -/
noncomputable def allMono (β : Fin n → F) (e : Fin n → ℕ) : F := ∏ i, β i ^ e i

/-- The bounded monomial `∏ i, β i ^ (e i)`, where each exponent is `< Module.finrank ℚ F`. -/
noncomputable def bMono (β : Fin n → F) (e : Fin n → Fin (Module.finrank ℚ F)) : F :=
  ∏ i, β i ^ (e i : ℕ)

@[simp]
lemma allMono_zero (β : Fin n → F) : allMono β 0 = 1 := by
  simp only [allMono, Pi.zero_apply, pow_zero, Finset.prod_const_one]

lemma allMono_add (β : Fin n → F) (e e' : Fin n → ℕ) :
    allMono β (e + e') = allMono β e * allMono β e' := by
  simp only [allMono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- The monomial of the indicator exponent vector is the corresponding generator. -/
lemma allMono_update_zero (β : Fin n → F) (i : Fin n) :
    allMono β (Function.update 0 i 1) = β i := by
  rw [allMono, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Function.update_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- `bMono` is `allMono` of the coerced exponent vector. -/
lemma bMono_eq_allMono (β : Fin n → F) (e : Fin n → Fin (Module.finrank ℚ F)) :
    bMono β e = allMono β (fun i => (e i : ℕ)) := rfl

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_finset_card_finrank_linearIndepOn -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

namespace Work.BW

/-- If a finite family `v : ι → M` spans a subspace of dimension `n`, then some `n` of its
elements are linearly independent: there is a `Finset` of `n` indices on which `v` is linearly
independent. -/
theorem exists_finset_card_finrank_linearIndepOn {K : Type*} [Field K] {M : Type*}
    [AddCommGroup M] [Module K M] {ι : Type*} [Fintype ι] {v : ι → M} {n : ℕ}
    (h : Module.finrank K (Submodule.span K (Set.range v)) = n) :
    ∃ s : Finset ι, s.card = n ∧ LinearIndepOn K v (↑s) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- The index type is empty: the spanning set is empty, so `n = 0`.
    haveI := hι
    refine ⟨∅, ?_, ?_⟩
    · rw [Finset.card_empty]
      have h0 : Module.finrank K (Submodule.span K (Set.range v)) = 0 := by
        rw [Set.range_eq_empty v, Submodule.span_empty, finrank_bot]
      rw [← h, h0]
    · rw [Finset.coe_empty]
      exact linearIndepOn_empty K v
  · haveI := hι
    -- The span of `v` is finite-dimensional, so it has a linearly independent spanning
    -- subset `t` of `range v` of cardinality `n`.
    haveI : Module.Finite K (Submodule.span K (Set.range v)) :=
      Module.Finite.span_of_finite K (Set.finite_range v)
    obtain ⟨t, ht_sub, ht_card, _ht_span, ht_indep⟩ :=
      Submodule.exists_finset_span_eq_linearIndepOn K (Set.range v)
    -- Choose a preimage under `v` for every element of `t`.
    let c : M → ι := fun x => if hx : x ∈ Set.range v then hx.choose else Classical.arbitrary ι
    have hc : ∀ x ∈ (t : Set M), v (c x) = x := by
      intro x hx
      have hxr : x ∈ Set.range v := ht_sub hx
      simp only [c, dif_pos hxr]
      exact hxr.choose_spec
    have hinj : Set.InjOn c (t : Set M) := by
      intro x hx y hy hxy
      rw [← hc x hx, ← hc y hy, hxy]
    refine ⟨t.image c, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj, ht_card, h]
    · -- `v` is injective on the chosen index set and its image is exactly `t`.
      have hveq : v '' ((t.image c : Finset ι) : Set ι) = (t : Set M) := by
        ext x
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [Finset.mem_coe, Finset.mem_image] at hi
          obtain ⟨y, hy, rfl⟩ := hi
          rw [hc y hy]
          exact hy
        · intro hx
          refine ⟨c x, ?_, hc x hx⟩
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨x, hx, rfl⟩
      have hinjV : Set.InjOn v ((t.image c : Finset ι) : Set ι) := by
        intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_image] at hi hj
        obtain ⟨x, hx, rfl⟩ := hi
        obtain ⟨y, hy, rfl⟩ := hj
        rw [hc x hx, hc y hy] at hij
        rw [hij]
      rw [linearIndepOn_iff_image (f := v) hinjV, hveq]
      exact ht_indep

end Work.BW

end

/- SOURCE: Submission.Work.BW.exists_monomial_basis -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Existence of a monomial basis with bounded exponents

If `β : Fin n → F` generates a number field `F` over `ℚ`, then there are
`d = Module.finrank ℚ F` distinct monomials `∏ i, β i ^ (e j i)` with all exponents
`e j i < d` that are `ℚ`-linearly independent.

The proof has two halves:

* the *unrestricted* monomials `allMono β e` (`e : Fin n → ℕ`) span `F` because the
  subalgebra `ℚ[β]` is a finite-dimensional subalgebra of the field `F`, hence a field,
  hence contains the field `ℚ(β) = F` (`span_allMono_eq_top`);
* every monomial is a `ℚ`-linear combination of monomials with exponents `< d`, because
  each `β i` is algebraic of degree `≤ d` over `ℚ` (`range_allMono_subset_span_bMono`).

From these, finitely many bounded monomials span `F`, and since `F` has dimension `d`,
some `d` of them are linearly independent (`exists_finset_card_finrank_linearIndepOn`).
-/

namespace Work.BW

open scoped BigOperators

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}

/-- The monomial `allMono β (Function.update e i v)` is the product of all monomial factors of
`allMono β e` except the `i`-th, times `β i ^ v`. -/
lemma allMono_update (β : Fin n → F) (e : Fin n → ℕ) (i : Fin n) (v : ℕ) :
    allMono β (Function.update e i v)
      = (∏ j ∈ Finset.univ.erase i, β j ^ e j) * (β i) ^ v := by
  rw [allMono, ← Finset.prod_erase_mul Finset.univ
      (fun j => β j ^ (Function.update e i v) j) (Finset.mem_univ i)]
  congr 1
  · refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [Finset.mem_erase] at hj
    rw [Function.update_of_ne hj.1]
  · rw [Function.update_self]

/-- `allMono β e` is the product of all monomial factors except the `i`-th, times `β i ^ (e i)`. -/
lemma allMono_eq_prod_erase (β : Fin n → F) (e : Fin n → ℕ) (i : Fin n) :
    allMono β e = (∏ j ∈ Finset.univ.erase i, β j ^ e j) * (β i) ^ (e i) := by
  rw [allMono, ← Finset.prod_erase_mul Finset.univ (fun j => β j ^ e j) (Finset.mem_univ i)]

/-- If `β` generates `F` over `ℚ`, the unrestricted monomials span `F`. -/
theorem span_allMono_eq_top (β : Fin n → F)
    (hgen : IntermediateField.adjoin ℚ (Set.range β) = ⊤) :
    Submodule.span ℚ (Set.range (allMono β)) = ⊤ := by
  have hA : Algebra.adjoin ℚ (Set.range β) = ⊤ :=
    IntermediateField.adjoin_eq_top_iff.mp hgen
  have hspan : Submodule.span ℚ (↑(Submonoid.closure (Set.range β)) : Set F) = ⊤ := by
    rw [← Algebra.adjoin_eq_span ℚ (Set.range β), hA, Algebra.top_toSubmodule]
  have hclosure : (↑(Submonoid.closure (Set.range β)) : Set F) ⊆ Set.range (allMono β) := by
    have hle : Submonoid.closure (Set.range β) ≤
        ({ carrier := Set.range (allMono β)
           one_mem' := ⟨0, allMono_zero β⟩
           mul_mem' := by
             rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
             exact ⟨e + e', allMono_add β e e'⟩ } : Submonoid F) :=
      Submonoid.closure_le.mpr (by
        rintro x ⟨i, rfl⟩
        exact ⟨Function.update 0 i 1, allMono_update_zero β i⟩)
    intro x hx
    exact hle hx
  rw [eq_top_iff]
  calc ⊤ = Submodule.span ℚ (↑(Submonoid.closure (Set.range β)) : Set F) := hspan.symm
    _ ≤ Submodule.span ℚ (Set.range (allMono β)) := Submodule.span_mono hclosure

/-- Every monomial is a `ℚ`-linear combination of monomials with all exponents `< finrank ℚ F`. -/
theorem range_allMono_subset_span_bMono (β : Fin n → F) :
    Set.range (allMono β) ⊆ Submodule.span ℚ (Set.range (bMono β)) := by
  classical
  set S : Submodule ℚ F := Submodule.span ℚ (Set.range (bMono β))
  -- Each `β i` satisfies a monic relation of degree `m ≤ finrank ℚ F`.
  have hrel : ∀ i : Fin n, ∃ m : ℕ, 0 < m ∧ m ≤ Module.finrank ℚ F ∧ ∃ c : ℕ → ℚ,
      (β i) ^ m = ∑ k ∈ Finset.range m, c k • (β i) ^ k := by
    intro i
    have hint : IsIntegral ℚ (β i) := Algebra.IsIntegral.isIntegral (β i)
    refine ⟨(minpoly ℚ (β i)).natDegree, minpoly.natDegree_pos hint, minpoly.natDegree_le (β i),
      fun k => -((minpoly ℚ (β i)).coeff k), ?_⟩
    have hmonic : (minpoly ℚ (β i)).Monic := minpoly.monic hint
    have haeval : (Polynomial.aeval (β i)) (minpoly ℚ (β i)) = 0 := minpoly.aeval ℚ (β i)
    rw [Polynomial.aeval_eq_sum_range] at haeval
    rw [Finset.sum_range_succ] at haeval
    rw [hmonic.coeff_natDegree, one_smul] at haeval
    have heq : (β i) ^ (minpoly ℚ (β i)).natDegree
        = -∑ k ∈ Finset.range (minpoly ℚ (β i)).natDegree,
            (minpoly ℚ (β i)).coeff k • (β i) ^ k := by
      rw [add_comm] at haeval
      exact eq_neg_of_add_eq_zero_left haeval
    have heq2 : -∑ k ∈ Finset.range (minpoly ℚ (β i)).natDegree,
          (minpoly ℚ (β i)).coeff k • (β i) ^ k
        = ∑ k ∈ Finset.range (minpoly ℚ (β i)).natDegree,
            (-((minpoly ℚ (β i)).coeff k)) • (β i) ^ k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun k _ => by rw [← neg_smul])
    exact heq.trans heq2
  -- Strong induction on the total degree.
  have key : ∀ M, ∀ e : Fin n → ℕ, (∑ i, e i) = M → allMono β e ∈ S := by
    intro M
    refine Nat.strong_induction_on M ?_
    intro N ih e he
    by_cases hbdd : ∀ i, e i < Module.finrank ℚ F
    · have heq : allMono β e = bMono β (fun i => ⟨e i, hbdd i⟩) := rfl
      rw [heq]
      exact Submodule.subset_span ⟨fun i => ⟨e i, hbdd i⟩, rfl⟩
    · obtain ⟨i, hi⟩ := not_forall.mp hbdd
      have hi' : Module.finrank ℚ F ≤ e i := not_lt.mp hi
      obtain ⟨m, hmpos, hmle, c, hc⟩ := hrel i
      have hm : m ≤ e i := le_trans hmle hi'
      have hpow : (β i) ^ (e i)
          = ∑ k ∈ Finset.range m, c k • ((β i) ^ (e i - m) * (β i) ^ k) := by
        calc (β i) ^ (e i)
            = (β i) ^ (e i - m + m) := by rw [Nat.sub_add_cancel hm]
          _ = (β i) ^ (e i - m) * (β i) ^ m := by rw [pow_add]
          _ = (β i) ^ (e i - m) * (∑ k ∈ Finset.range m, c k • (β i) ^ k) := by rw [hc]
          _ = ∑ k ∈ Finset.range m, c k • ((β i) ^ (e i - m) * (β i) ^ k) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun k _ =>
                  (Algebra.mul_smul_comm (c k) ((β i) ^ (e i - m)) ((β i) ^ k)))
      have hidentity : allMono β e
          = ∑ k ∈ Finset.range m, c k • allMono β (Function.update e i (e i - m + k)) := by
        rw [allMono_eq_prod_erase β e i, hpow, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Algebra.mul_smul_comm, ← pow_add, ← allMono_update β e i (e i - m + k)]
      rw [hidentity]
      refine Submodule.sum_mem S (fun k hk => ?_)
      refine Submodule.smul_mem S (c k) ?_
      have hk' : k < m := Finset.mem_range.mp hk
      have hlt : (∑ j, (Function.update e i (e i - m + k)) j) < N := by
        rw [← he]
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · rw [Function.update_apply]
          split_ifs with h
          · rw [h]; omega
          · exact le_rfl
        · rw [Function.update_self]; omega
      exact ih (∑ j, (Function.update e i (e i - m + k)) j) hlt _ rfl
  rintro _ ⟨e, rfl⟩
  exact key (∑ i, e i) e rfl

theorem exists_monomial_basis {F : Type*} [Field F] [NumberField F] {n : ℕ} (β : Fin n → F)
    (hgen : IntermediateField.adjoin ℚ (Set.range β) = ⊤) :
    ∃ (m : Fin (Module.finrank ℚ F) → F) (e : Fin (Module.finrank ℚ F) → Fin n → ℕ),
      (∀ j, m j = ∏ i, β i ^ (e j i)) ∧
      (∀ j i, e j i < Module.finrank ℚ F) ∧
      LinearIndependent ℚ m := by
  classical
  have hspan_all : Submodule.span ℚ (Set.range (allMono β)) = ⊤ := span_allMono_eq_top β hgen
  have hsubset : Set.range (allMono β) ⊆ Submodule.span ℚ (Set.range (bMono β)) :=
    range_allMono_subset_span_bMono β
  have htop : Submodule.span ℚ (Set.range (bMono β)) = ⊤ := by
    rw [eq_top_iff]
    calc ⊤ = Submodule.span ℚ (Set.range (allMono β)) := hspan_all.symm
      _ ≤ Submodule.span ℚ (Set.range (bMono β)) := (Submodule.span_le).mpr hsubset
  have hfin : Module.finrank ℚ (Submodule.span ℚ (Set.range (bMono β)))
      = Module.finrank ℚ F := by
    rw [htop, finrank_top]
  obtain ⟨s, hcard, hind⟩ := exists_finset_card_finrank_linearIndepOn (K := ℚ) (v := bMono β)
      (n := Module.finrank ℚ F) hfin
  let φ : ↥s ≃ Fin (Module.finrank ℚ F) := Finset.equivFinOfCardEq hcard
  let g : Fin (Module.finrank ℚ F) → (Fin n → Fin (Module.finrank ℚ F)) :=
    fun j => (φ.symm j : Fin n → Fin (Module.finrank ℚ F))
  refine ⟨fun j => bMono β (g j), fun j i => (g j i : ℕ), ?_, ?_, ?_⟩
  · intro j; rfl
  · intro j i; exact (g j i).isLt
  · exact hind.comp φ.symm φ.symm.injective

end Work.BW

end

/- SOURCE: Submission.Work.BW.discr_le_discr_of_isIntegral_basis -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Module Matrix
open NumberField

/-- **Field discriminant vs. an integral basis.**  For a `ℚ`-basis `b` of the number field `F` all
of whose elements are algebraic integers, the field discriminant is bounded in absolute value by
`discr ℚ b`.

Key step: express the basis `b` in the `ℤ`-basis `NumberField.RingOfIntegers.basis F` of `𝓞 F`
(possible since each `b i` is integral, so the coordinate matrix `A` is over `ℤ`); then
`Algebra.discr_of_matrix_vecMul` gives `discr ℚ b = (det A)² * discr ℚ (integralBasis F)`, and
`NumberField.coe_discr` identifies `discr ℚ (integralBasis F) = (NumberField.discr F : ℚ)`.
Since `b` is a `ℚ`-basis, `det A ≠ 0`, so `(det A)² ≥ 1` and `|disc F| ≤ |disc ℚ b|`. -/
theorem discr_le_discr_of_isIntegral_basis {F : Type*} [Field F] [NumberField F]
    (b : Module.Basis (Fin (Module.finrank ℚ F)) ℚ F) (hint : ∀ i, IsIntegral ℤ (b i)) :
    |((NumberField.discr F : ℤ) : ℝ)| ≤
      |((Algebra.discr ℚ (b : Fin (Module.finrank ℚ F) → F) : ℚ) : ℝ)| := by
  classical
  -- Reindex everything by the index type of the `ℤ`-basis of `𝓞 F`.
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Module.finrank ℚ F := by
    rw [← finrank_eq_card_chooseBasisIndex ℤ (𝓞 F), NumberField.RingOfIntegers.rank F]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin (Module.finrank ℚ F) :=
    Fintype.equivFinOfCardEq hcard
  let b' : Basis (Free.ChooseBasisIndex ℤ (𝓞 F)) ℚ F := b.reindex e.symm
  let b₀ : Basis (Free.ChooseBasisIndex ℤ (𝓞 F)) ℚ F := NumberField.integralBasis F
  -- `b'` again consists of algebraic integers, hence lies in `𝓞 F`.
  have hint' : ∀ i, IsIntegral ℤ (b' i) := by
    intro i
    simp only [b', Basis.reindex_apply, Equiv.symm_symm]
    exact hint (e i)
  -- Reindexing does not change the discriminant.
  have hdiscr_b : Algebra.discr ℚ (b' : _ → F) = Algebra.discr ℚ (b : _ → F) := by
    have h := Algebra.discr_reindex ℚ b e.symm
    simpa [b', Basis.coe_reindex] using h
  -- The elements of `𝓞 F` corresponding to `b'`, and the (integer) coordinate matrix of `b'`
  -- in the `ℤ`-basis `RingOfIntegers.basis F`.
  let c : Free.ChooseBasisIndex ℤ (𝓞 F) → 𝓞 F := NumberField.RingOfIntegers.restrict b' hint'
  let A : Matrix (Free.ChooseBasisIndex ℤ (𝓞 F)) (Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ :=
    (NumberField.RingOfIntegers.basis F).toMatrix c
  -- The coordinate matrix of `b'` in the `ℚ`-basis `integralBasis F`.
  let P : Matrix (Free.ChooseBasisIndex ℤ (𝓞 F)) (Free.ChooseBasisIndex ℤ (𝓞 F)) ℚ :=
    b₀.toMatrix b'
  have hcoe : ∀ j, b' j = algebraMap (𝓞 F) F (c j) := fun j => rfl
  -- `P` is the image of the integer matrix `A` under `ℤ → ℚ`.
  have hP : P = A.map (algebraMap ℤ ℚ) := by
    ext i j
    rw [show P i j = (NumberField.integralBasis F).repr (b' j) i from rfl]
    rw [hcoe j, NumberField.integralBasis_repr_apply]
    rfl
  -- `b'` is obtained from the basis `b₀` by the matrix `P`.
  have hvec : (b₀ ᵥ* P.map (algebraMap ℚ F)) = (b' : _ → F) := by
    rw [show P = b₀.toMatrix b' from rfl]
    exact Basis.toMatrix_map_vecMul b₀ (b' : _ → F)
  -- The discriminant formula: `discr ℚ b' = (det P)² * disc F`.
  have hdiscr_eq : Algebra.discr ℚ (b' : _ → F) = P.det ^ 2 * (NumberField.discr F : ℚ) := by
    rw [← hvec, Algebra.discr_of_matrix_vecMul]
    rw [show Algebra.discr ℚ (b₀ : _ → F) = (NumberField.discr F : ℚ) from
      (NumberField.coe_discr F).symm]
  -- `det P ≠ 0`, because `P` is a change-of-basis matrix between two bases.
  have hdetP : P.det ≠ 0 := by
    have h := Basis.toMatrix_mul_toMatrix_flip b₀ b'
    have h2 : P.det * (b'.toMatrix b₀).det = 1 := by
      rw [← Matrix.det_mul, h, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one h2
  -- `det P` is an integer.
  have hdetP' : P.det = (A.det : ℚ) := by
    have h := RingHom.map_det (algebraMap ℤ ℚ) A
    rw [RingHom.mapMatrix_apply] at h
    rw [hP, ← h]
    rfl
  have hdetA : A.det ≠ 0 := fun h0 => hdetP (by rw [hdetP', h0, Int.cast_zero])
  -- Hence `(det P)² ≥ 1`.
  have hsqZ : (1 : ℤ) ≤ A.det ^ 2 := by
    have h := sq_pos_of_ne_zero hdetA
    omega
  have hcast : (P.det : ℝ) = ((A.det : ℤ) : ℝ) := by
    rw [hdetP']
    exact Rat.cast_intCast A.det
  have hsqR : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
    rw [hcast]
    have h : (1 : ℝ) ≤ ((A.det : ℤ) : ℝ) ^ 2 := by exact_mod_cast hsqZ
    exact h
  have hQ : Algebra.discr ℚ (b : Fin (Module.finrank ℚ F) → F)
      = P.det ^ 2 * (NumberField.discr F : ℚ) := by
    rw [← hdiscr_b, hdiscr_eq]
  have hmain : ((Algebra.discr ℚ (b : Fin (Module.finrank ℚ F) → F) : ℚ) : ℝ)
      = (P.det : ℝ) ^ 2 * ((NumberField.discr F : ℤ) : ℝ) := by
    rw [hQ, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast]
  rw [hmain, abs_mul, abs_of_nonneg (sq_nonneg (P.det : ℝ))]
  have hc := abs_nonneg (((NumberField.discr F : ℤ) : ℝ))
  nlinarith [hsqR, hc]

end Work.BW

end

/- SOURCE: Submission.Work.BW.discr_le_of_embeddings_bound -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- **Discriminant vs. conjugate size.**  If every conjugate of every element of a family
`b : Fin d → F` (a number field) is bounded by `M ≥ 0`, then `|discr ℚ b| ≤ (d! · M^d)²`.

Via `Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two` (the discriminant of a family is the
square of the determinant of the matrix `(σ (b i))`, `σ : F →ₐ[ℚ] ℂ`, after identifying the index
type with the embeddings via any bijection — available since `Fintype.card (F →ₐ[ℚ] ℂ) = d`), and
the Leibniz-formula bound `Matrix.det_le` for the complex absolute value. -/
theorem discr_le_of_embeddings_bound {F : Type*} [Field F] [NumberField F]
    (b : Fin (Module.finrank ℚ F) → F) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ (i : Fin (Module.finrank ℚ F)) (σ : F →ₐ[ℚ] ℂ), ‖σ (b i)‖ ≤ M) :
    |((Algebra.discr ℚ b : ℚ) : ℝ)| ≤
      (((Module.finrank ℚ F).factorial : ℝ) * M ^ (Module.finrank ℚ F)) ^ 2 := by
  classical
  -- Identify `Fin d` with the set of embeddings of `F` in `ℂ`.
  let e : Fin (Module.finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) :=
    (Fintype.equivFinOfCardEq (AlgHom.card ℚ F ℂ)).symm
  -- The discriminant is the square of the determinant of the embedding matrix.
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  -- Every entry of that matrix is a conjugate, hence bounded by `M` in absolute value.
  have hent : ∀ i j, ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e) i j‖ ≤ M := by
    intro i j
    rw [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Algebra.embeddingsMatrix_apply]
    exact hb i _
  -- Leibniz-formula bound for the determinant.
  have hdet := Matrix.det_le (A := Algebra.embeddingsMatrixReindex ℚ ℂ b e)
      (abv := IsAbsoluteValue.toAbsoluteValue (fun z : ℂ => ‖z‖)) (x := M) hent
  simp only [Fintype.card_fin, IsAbsoluteValue.toAbsoluteValue_apply, nsmul_eq_mul] at hdet
  -- Compare norms in the discriminant identity.
  have hnorm : ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ b)‖
      = ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ^ 2 := by
    rw [hdisc, norm_pow]
  have hma : (algebraMap ℚ ℂ) (Algebra.discr ℚ b) = ((Algebra.discr ℚ b : ℚ) : ℂ) := rfl
  rw [hma, Complex.norm_ratCast] at hnorm
  rw [hnorm]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact hdet

end Work.BW

end

/- SOURCE: Submission.Work.BW.half_log_discr_le -/
section


namespace Work.BW

open NumberField

/-- The logarithm of the absolute value of `φ x` under a complex embedding of a number field is
at most the logarithmic height of `x`. -/
theorem log_norm_ringHom_le_logHeight₁ {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (x : K) : Real.log ‖φ x‖ ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hsingle : Real.log ‖φ x‖ ≤
      (InfinitePlace.mk φ).mult * ((InfinitePlace.mk φ) x).posLog := by
    have h1 : (1:ℝ) ≤ ((InfinitePlace.mk φ).mult : ℝ) := InfinitePlace.one_le_mult
    have h2 : Real.log ‖φ x‖ ≤ ((InfinitePlace.mk φ) x).posLog := le_max_right _ _
    have h3 : (0:ℝ) ≤ ((InfinitePlace.mk φ) x).posLog := Real.posLog_nonneg
    nlinarith [h1, h2, h3]
  refine le_trans hsingle (le_trans ?_
    (le_add_of_nonneg_right (finsum_nonneg fun v => Real.posLog_nonneg)))
  exact Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * (v x).posLog)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ _)

/-- The logarithmic height of a monomial `∏ j, β j ^ e j` is at most
`∑ j, e j * h(β j)`. -/
theorem logHeight_monomial_le' {F : Type*} [Field F] [NumberField F] {r : ℕ}
    (β : Fin r → F) (e : Fin r → ℕ) :
    Height.logHeight₁ (∏ j, β j ^ e j) ≤ ∑ j, (e j : ℝ) * Height.logHeight₁ (β j) := by
  refine le_trans (Height.logHeight₁_prod_le Finset.univ fun j => β j ^ e j) ?_
  exact le_of_eq (Finset.sum_congr rfl fun j _ => Height.logHeight₁_pow (β j) (e j))

/-- Scaling the elements of a family by rational scalars (through the algebra structure) scales
the discriminant by the square of the product of the scalars. -/
theorem discr_diag_algebraMap {F : Type*} [Field F] [Algebra ℚ F] {d : ℕ}
    (b : Fin d → F) (c : Fin d → ℚ) :
    Algebra.discr ℚ (fun k => algebraMap ℚ F (c k) * b k) =
      (∏ k, c k) ^ 2 * Algebra.discr ℚ b := by
  have h := Algebra.discr_of_matrix_mulVec (A := ℚ) b (Matrix.diagonal c)
  have hfun : Matrix.mulVec ((Matrix.diagonal c).map (algebraMap ℚ F)) b =
      fun k => algebraMap ℚ F (c k) * b k := by
    funext k
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hi)]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hfun, Matrix.det_diagonal] at h
  exact h

/-- **Crude discriminant bound.**  If `β : Fin r → F` (`r ≥ 2`) generates the number field `F` over
`ℚ` and `σ : Fin r → ℝ` satisfies `h(βⱼ) ≤ [F:ℚ] · σⱼ` (with `h = Height.logHeight₁` and
`σⱼ > 0`), then

`½ log|disc F| ≤ log([F:ℚ]!) + 2·[F:ℚ]³·(σ₁ + ⋯ + σᵣ)`.

This is a deliberately crude (but fully elementary) version of the Baker–Wüstholz/`discriminant_bound`
estimate: constants do not matter, only that the height dependence is linear.

Proof sketch.  Let `d = [F:ℚ]`, `S = ∑ⱼ h(βⱼ) ≤ d·∑σⱼ`.
1. (`BW/exists_monomial_basis`) pick a `ℚ`-basis `b : Fin d → F` of monomials `∏ⱼ βⱼ^(eᵢⱼ)` of total
   degree `≤ d-1`; hence `h(bᵢ) ≤ (d-1)·maxⱼ h(βⱼ) ≤ d·S`.
2. (`NumberField.exists_nat_le_mulHeight₁`) pick `nⱼ ≠ 0` with `nⱼ βⱼ` integral and
   `log nⱼ ≤ log(mulHeight₁ βⱼ) = h(βⱼ)`.
3. The monomials `bᵢ' = ∏ⱼ (nⱼ βⱼ)^(eᵢⱼ) = (∏ⱼ nⱼ^(eᵢⱼ))·bᵢ` are algebraic integers, and `bᵢ'` is
   again a `ℚ`-basis (diagonal nonzero rescaling), so
   (`BW/discr_le_discr_of_isIntegral_basis`) `|disc F| ≤ |discr ℚ b'|`; and by
   `Algebra.discr_of_matrix_vecMul` (change of basis by the diagonal matrix `diag(∏ⱼ nⱼ^(eᵢⱼ))`)
   `discr ℚ b' = (∏ᵢ ∏ⱼ nⱼ^(eᵢⱼ))² · discr ℚ b`, so
   `log|disc F| ≤ 2·d·(d-1)·maxⱼ log nⱼ + log|discr ℚ b|`.
4. (`BW/discr_le_of_embeddings_bound`) `|discr ℚ b| ≤ (d! · M^d)²` where `M = max_{i,σ} ‖σ(bᵢ)‖`;
   taking `M = exp(d·S)` (using `log‖σ(bᵢ)‖ ≤ h(bᵢ) ≤ S ≤ d·S`) gives
   `log|discr ℚ b| ≤ 2 log(d!) + 2·d²·S`.
5. Add up: `log|disc F| ≤ 2 log(d!) + 4·d²·S`, i.e.
   `½ log|disc F| ≤ log(d!) + 2·d²·S ≤ log(d!) + 2·d³·∑σⱼ`. -/
theorem half_log_discr_le {F : Type*} [Field F] [NumberField F] {r : ℕ} (hr : 2 ≤ r)
    (β : Fin r → F) (hgen : IntermediateField.adjoin ℚ (Set.range β) = ⊤)
    (σ : Fin r → ℝ) (hσ : ∀ j, 0 < σ j)
    (hH : ∀ j, Height.logHeight₁ (β j) ≤ (Module.finrank ℚ F : ℝ) * σ j) :
    (1 / 2) * Real.log |((NumberField.discr F : ℤ) : ℝ)| ≤
      Real.log (((Module.finrank ℚ F).factorial : ℝ)) +
        2 * (Module.finrank ℚ F : ℝ) ^ 3 * (Finset.univ.sum fun j => σ j) := by
  classical
  set d : ℕ := Module.finrank ℚ F with hd
  have hdpos : 0 < d := by rw [hd]; exact Module.finrank_pos
  set S : ℝ := ∑ j, Height.logHeight₁ (β j) with hSdef
  set T : ℝ := ∑ j, σ j with hTdef
  have hS_le : S ≤ (d : ℝ) * T := by
    rw [hSdef, hTdef, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hH j
  obtain ⟨m, e, hm, he, hli⟩ := exists_monomial_basis β hgen
  -- Step 1: heights of the monomials of the basis
  have hmh : ∀ k, Height.logHeight₁ (m k) ≤ (d : ℝ) * S := by
    intro k
    rw [hm k]
    refine le_trans (logHeight_monomial_le' β (e k)) ?_
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_lt (he k j)))
      (Height.zero_le_logHeight₁ _)
  -- Step 2: denominators clearing the generators
  have hden : ∀ j, ∃ n : ℕ, n ≠ 0 ∧ (n : ℝ) ≤ Height.mulHeight₁ (β j) ∧
      IsIntegral ℤ ((n : F) * β j) := fun j => NumberField.exists_nat_le_mulHeight₁ (β j)
  choose n hn using hden
  have hn0 : ∀ j, n j ≠ 0 := fun j => (hn j).1
  have hnle : ∀ j, (n j : ℝ) ≤ Height.mulHeight₁ (β j) := fun j => (hn j).2.1
  have hnint : ∀ j, IsIntegral ℤ ((n j : F) * β j) := fun j => (hn j).2.2
  have hlog_n : ∀ j, Real.log (n j) ≤ Height.logHeight₁ (β j) := by
    intro j
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (hn0 j)) (hnle j)
  -- Step 3: the rescaled integral monomial basis
  set nn : Fin r → F := fun j => (n j : F) * β j with hnn
  set c : Fin d → ℚ := fun k => ((∏ j, (n j) ^ (e k j) : ℕ) : ℚ) with hc
  set cr : Fin d → ℝ := fun k => ((∏ j, (n j) ^ (e k j) : ℕ) : ℝ) with hcr
  set bp : Fin d → F := fun k => c k • m k with hbp
  have hc_apply : ∀ k, c k = ((∏ j, (n j) ^ (e k j) : ℕ) : ℚ) := by
    intro k; rw [hc]
  have hcr_apply : ∀ k, cr k = ((∏ j, (n j) ^ (e k j) : ℕ) : ℝ) := by
    intro k; rw [hcr]
  have hnn_apply : ∀ j, nn j = (n j : F) * β j := by
    intro j; rw [hnn]
  have hbp_apply : ∀ k, bp k = c k • m k := by
    intro k; rw [hbp]
  have hcR : ∀ k, ((c k : ℚ) : ℝ) = cr k := by
    intro k
    rw [hc_apply k, hcr_apply k]
    push_cast
    rfl
  have hNne : ∀ k, (∏ j, (n j) ^ (e k j) : ℕ) ≠ 0 := by
    intro k
    rw [Finset.prod_ne_zero_iff]
    exact fun j _ => pow_ne_zero _ (hn0 j)
  have hcr0 : ∀ k, cr k ≠ 0 := by
    intro k
    rw [hcr_apply k]
    exact Nat.cast_ne_zero.mpr (hNne k)
  have hc0 : ∀ k, c k ≠ 0 := by
    intro k
    rw [hc_apply k]
    exact Nat.cast_ne_zero.mpr (hNne k)
  have hli_bp : LinearIndependent ℚ bp := by
    have h := LinearIndependent.units_smul hli (fun k => Units.mk0 (c k) (hc0 k))
    have h2 : (fun k => c k • m k) = ((fun k => Units.mk0 (c k) (hc0 k)) • m) := by
      funext k
      simp
    rw [hbp, h2]
    exact h
  have hbpeq : ∀ k, bp k = algebraMap ℚ F (c k) * m k := by
    intro k
    rw [hbp_apply k, Algebra.smul_def]
  have hbp_mono : ∀ k, bp k = ∏ j, nn j ^ (e k j) := by
    intro k
    rw [hbpeq k, hm k, hc_apply k]
    push_cast
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [hnn_apply j, mul_pow]
  have hint' : ∀ k, IsIntegral ℤ (bp k) := by
    intro k
    rw [hbp_mono k]
    exact IsIntegral.prod (s := Finset.univ) (fun j => nn j ^ (e k j))
      (fun j _ => (hnint j).pow _)
  -- the basis and the discriminant comparison
  have hcard : Fintype.card (Fin d) = Module.finrank ℚ F := Fintype.card_fin d
  let b : Module.Basis (Fin d) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank' m hli hcard
  have hb_coe : (b : Fin d → F) = m :=
    coe_basisOfLinearIndependentOfCardEqFinrank' m hli hcard
  let b2 : Module.Basis (Fin d) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank' bp hli_bp hcard
  have hb2_coe : (b2 : Fin d → F) = bp :=
    coe_basisOfLinearIndependentOfCardEqFinrank' bp hli_bp hcard
  have hne_disc_b : Algebra.discr ℚ m ≠ 0 := by
    rw [← hb_coe]
    exact Algebra.discr_not_zero_of_basis ℚ b
  have hdisc_le : |((NumberField.discr F : ℤ) : ℝ)| ≤ |((Algebra.discr ℚ bp : ℚ) : ℝ)| := by
    have h := discr_le_discr_of_isIntegral_basis b2 (fun i => (congrFun hb2_coe i) ▸ hint' i)
    simpa only [hb2_coe] using h
  -- the discriminant of the rescaled family
  have hdiscr_eq : Algebra.discr ℚ bp =
      (∏ k, c k) ^ 2 * Algebra.discr ℚ m := by
    have h := discr_diag_algebraMap (d := d) m c
    have hfun : (fun k => algebraMap ℚ F (c k) * m k) = bp := by
      funext k
      exact (hbpeq k).symm
    rw [hfun] at h
    exact h
  -- log of the product of the scalars
  have hlog_Nk : ∀ k, Real.log (cr k) ≤ (d : ℝ) * S := by
    intro k
    have hz : ∀ j ∈ (Finset.univ : Finset (Fin r)), ((n j ^ e k j : ℕ) : ℝ) ≠ 0 := by
      intro j _
      exact_mod_cast pow_ne_zero _ (hn0 j)
    have hlogprodk : Real.log (cr k) = ∑ j, Real.log ((n j : ℝ) ^ (e k j)) := by
      rw [hcr_apply k, Nat.cast_prod, Real.log_prod hz]
      simp only [Nat.cast_pow]
    rw [hlogprodk]
    calc ∑ j, Real.log ((n j : ℝ) ^ (e k j))
        = ∑ j, (e k j : ℝ) * Real.log (n j) :=
          Finset.sum_congr rfl fun j _ => Real.log_pow _ _
      _ ≤ ∑ j, (e k j : ℝ) * Height.logHeight₁ (β j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hlog_n j) (Nat.cast_nonneg _)
      _ ≤ ∑ j, (d : ℝ) * Height.logHeight₁ (β j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_lt (he k j)))
              (Height.zero_le_logHeight₁ _)
      _ = (d : ℝ) * S := by rw [hSdef, Finset.mul_sum]
  have hcrprod0 : (∏ k, cr k) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun k _ => hcr0 k
  have hlog_prodN : Real.log (∏ k, cr k) ≤ (d : ℝ) * ((d : ℝ) * S) := by
    rw [Real.log_prod (fun k _ => hcr0 k)]
    calc ∑ k, Real.log (cr k) ≤ ∑ _k : Fin d, (d : ℝ) * S :=
          Finset.sum_le_sum fun k _ => hlog_Nk k
      _ = (d : ℝ) * ((d : ℝ) * S) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 4: the embedding bound
  have hM : ∀ (k : Fin d) (τ : F →ₐ[ℚ] ℂ), ‖τ (m k)‖ ≤ Real.exp ((d : ℝ) * S) := by
    intro k τ
    refine le_trans (Real.le_exp_log _) (Real.exp_le_exp.mpr ?_)
    exact le_trans (log_norm_ringHom_le_logHeight₁ (τ : F →+* ℂ) (m k)) (hmh k)
  have hdiscr_bnd : |((Algebra.discr ℚ m : ℚ) : ℝ)| ≤
      (((d).factorial : ℝ) * (Real.exp ((d : ℝ) * S)) ^ d) ^ 2 :=
    discr_le_of_embeddings_bound m (Real.exp ((d : ℝ) * S)) (Real.exp_pos _).le hM
  have hlog_disc_b : Real.log |((Algebra.discr ℚ m : ℚ) : ℝ)| ≤
      2 * Real.log ((d.factorial : ℝ)) + 2 * (d : ℝ) * ((d : ℝ) * S) := by
    have habs : 0 < |((Algebra.discr ℚ m : ℚ) : ℝ)| :=
      abs_pos.mpr (Rat.cast_ne_zero.mpr hne_disc_b)
    have h := Real.log_le_log habs hdiscr_bnd
    have h1 : Real.log ((((d).factorial : ℝ) * (Real.exp ((d : ℝ) * S)) ^ d) ^ 2) =
        2 * Real.log ((d.factorial : ℝ)) + 2 * (d : ℝ) * ((d : ℝ) * S) := by
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
      ring
    rw [h1] at h
    exact h
  -- Combine
  have hFpos : 0 < |((NumberField.discr F : ℤ) : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hcrprod : (∏ k, ((c k : ℚ) : ℝ)) = ∏ k, cr k :=
    Finset.prod_congr rfl fun k _ => hcR k
  have hdiscm0 : ((Algebra.discr ℚ m : ℚ) : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr hne_disc_b
  have hmain : Real.log |((NumberField.discr F : ℤ) : ℝ)| ≤
      2 * Real.log ((d.factorial : ℝ)) + 4 * (d : ℝ) ^ 2 * S := by
    have h4 : Real.log |((NumberField.discr F : ℤ) : ℝ)| ≤
        Real.log |((Algebra.discr ℚ bp : ℚ) : ℝ)| := Real.log_le_log hFpos hdisc_le
    have h3 : |((Algebra.discr ℚ bp : ℚ) : ℝ)| =
        (∏ k, cr k) ^ 2 * |((Algebra.discr ℚ m : ℚ) : ℝ)| := by
      rw [hdiscr_eq]
      push_cast
      rw [hcrprod, abs_mul, abs_of_nonneg (by positivity)]
    have h5 : Real.log ((∏ k, cr k) ^ 2 * |((Algebra.discr ℚ m : ℚ) : ℝ)|) =
        2 * Real.log (∏ k, cr k) + Real.log |((Algebra.discr ℚ m : ℚ) : ℝ)| := by
      rw [Real.log_mul (pow_ne_zero _ hcrprod0) (ne_of_gt (abs_pos.mpr hdiscm0)),
        Real.log_pow]
      ring
    have h6 : Real.log |((Algebra.discr ℚ bp : ℚ) : ℝ)| =
        2 * Real.log (∏ k, cr k) + Real.log |((Algebra.discr ℚ m : ℚ) : ℝ)| := by
      rw [h3, h5]
    rw [h6] at h4
    have h7 : 2 * Real.log (∏ k, cr k) ≤ 2 * ((d : ℝ) * ((d : ℝ) * S)) :=
      mul_le_mul_of_nonneg_left hlog_prodN (by norm_num)
    linarith [h4, h7, hlog_disc_b]
  have hfinal : (1 / 2) * Real.log |((NumberField.discr F : ℤ) : ℝ)| ≤
      Real.log ((d.factorial : ℝ)) + 2 * (d : ℝ) ^ 3 * T := by
    have h1 : (1 / 2) * Real.log |((NumberField.discr F : ℤ) : ℝ)| ≤
        Real.log ((d.factorial : ℝ)) + 2 * (d : ℝ) ^ 2 * S := by linarith
    have h2 : 2 * (d : ℝ) ^ 2 * S ≤ 2 * (d : ℝ) ^ 3 * T := by
      have h3 := mul_le_mul_of_nonneg_left hS_le (show (0:ℝ) ≤ 2 * (d : ℝ) ^ 2 by positivity)
      nlinarith [h3]
    linarith [h1, h2]
  exact hfinal

end Work.BW

end

/- SOURCE: Submission.Work.BW.prod_pow_mult_comap_fiber -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open NumberField

open scoped Classical

/-- **Infinite places.** The infinite places of `K` lying above a place `w` of `F` (`ℚ ⊆ F ⊆ K`),
weighted by their multiplicity, multiply up to the `[K : F]`-th power of `A ^ mult w`.

Suggested route: `∏ᶠ v ∈ {v | v.comap (algebraMap F K) = w}, A ^ v.mult` is `A ^ (∑ v, v.mult)`
by `finprod_mem_eq_prod_filter` + `Finset.prod_pow_eq_pow_sum` (use `open Classical`/`classical`),
the fibre is finite since `InfinitePlace K` is a `Fintype`, and the exponent identity
`∑_{v above w} v.mult = Module.finrank F K * w.mult` is Mathlib-adjacent: combine
`InfinitePlace.card_filter_mk_eq` (`#{φ | mk φ = v} = v.mult`) and `NumberField.Embeddings.card`
with `Fintype.card` of the restriction map, or use
`InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank` together with
`InfinitePlace.isUnramified_iff`/`not_isUnramified_iff` (`mult v = 1` iff `IsReal`).
NOTE: this statement deliberately has NO dependency on `Submission.Work.BW.logHeight_intermediate`
(do not import that module: its file imports this one's sibling). -/
theorem prod_pow_mult_comap_fiber {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (w : InfinitePlace F) (A : ℝ) :
    ∏ᶠ v ∈ {v : InfinitePlace K | v.comap (algebraMap F K) = w}, A ^ v.mult =
      (A ^ w.mult) ^ Module.finrank F K := by
  classical
  -- The fibre of `comap` at `w` is exactly the set of places of `K` lying above `w`.
  have hS : {v : InfinitePlace K | v.comap (algebraMap F K) = w} =
      (↑(Finset.univ.filter (fun v : InfinitePlace K => v.comap (algebraMap F K) = w)) :
        Set (InfinitePlace K)) := by
    ext v; simp
  -- Rewrite the fibre as a finite sum over `Finset.univ` and use `∏ a ^ nᵢ = a ^ ∑ nᵢ`.
  have hfilter : (InfinitePlace.placesOver K w).toFinset =
      Finset.univ.filter (fun v : InfinitePlace K => v.comap (algebraMap F K) = w) := by
    ext v
    simp only [Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      have hvLO : v.LiesOver w := hv
      exact InfinitePlace.LiesOver.comap_eq v w
    · intro h
      refine ⟨?_⟩
      have h2 : (v.comap (algebraMap F K)).val = w.val := congrArg Subtype.val h
      rw [← h2]; ext x; rfl
  -- The exponent identity: summing the multiplicities of the places above `w` gives
  -- `mult w · [K : F]`.
  have key : (∑ v ∈ (InfinitePlace.placesOver K w).toFinset, v.mult) =
      w.mult * Module.finrank F K := by
    rw [← InfinitePlace.sum_inertiaDeg_eq_finrank F K w, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have hvLO : v.LiesOver w := (Set.mem_toFinset.mp hv : v ∈ InfinitePlace.placesOver K w)
    rw [InfinitePlace.inertiaDeg_eq_finrank, InfinitePlace.mult_mul_finrank]
  rw [hS, finprod_mem_coe_finset, Finset.prod_pow_eq_pow_sum, ← pow_mul, ← hfilter, key]

end Work.BW

end

/- SOURCE: Submission.Work.BW.finprod_mem_eq_fintype_prod -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The finite product `∏ᶠ i ∈ s, f i` over a set `s` that carries a `Fintype` instance equals the
product over the subtype `s`. (Mathlib has this split into `finprod_mem_eq_toFinset_prod` and
`Finset.prod_set_coe`; this packages it.) -/
theorem finprod_mem_eq_fintype_prod {α M : Type*} [CommMonoid M] (s : Set α) [Fintype s]
    (f : α → M) : ∏ᶠ i ∈ s, f i = ∏ i : s, f i := by
  rw [finprod_mem_eq_toFinset_prod]
  exact (Finset.prod_set_coe (f := f) s).symm

end Work.BW

end

/- SOURCE: Submission.Work.BW.finprod_liesOver_pow_fiber -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option linter.style.haveILetI false

namespace Work.BW

open NumberField

/-- **Fiber of finite places.** The finite places of `K` lying above a finite place `w` of an
intermediate field `F ⊆ K` correspond, via `v ↦ v.maximalIdeal.asIdeal`, exactly to the prime
ideals of `𝓞 K` lying over `w.maximalIdeal`, i.e. to `(w.maximalIdeal.asIdeal).primesOver (𝓞 K)`. -/
theorem liesOver_fiber_bijOn {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (w : FinitePlace F) :
    Set.BijOn (fun v : FinitePlace K => v.maximalIdeal.asIdeal)
      {v : FinitePlace K | v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal}
      ((w.maximalIdeal.asIdeal).primesOver (𝓞 K)) := by
  classical
  have hp_ne_bot : w.maximalIdeal.asIdeal ≠ ⊥ := w.maximalIdeal.ne_bot
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exact ⟨v.maximalIdeal.isPrime, hv⟩
  · intro v₁ _ v₂ _ h
    rw [← FinitePlace.mk_maximalIdeal v₁, ← FinitePlace.mk_maximalIdeal v₂,
      FinitePlace.mk_eq_iff]
    exact IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr h
  · intro Q hQ
    have hQp : Q.IsPrime := Ideal.primesOver.isPrime _ ⟨Q, hQ⟩
    have hQl : Q.LiesOver w.maximalIdeal.asIdeal := Ideal.primesOver.liesOver _ ⟨Q, hQ⟩
    have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp_ne_bot hQ
    refine ⟨FinitePlace.mk (⟨Q, hQp, hQne⟩ : IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      ?_, ?_⟩
    · show (FinitePlace.mk (⟨Q, hQp, hQne⟩ :
        IsDedekindDomain.HeightOneSpectrum (𝓞 K))).maximalIdeal.asIdeal.LiesOver
          w.maximalIdeal.asIdeal
      rw [FinitePlace.maximalIdeal_mk]
      exact hQl
    · show (FinitePlace.mk (⟨Q, hQp, hQne⟩ :
        IsDedekindDomain.HeightOneSpectrum (𝓞 K))).maximalIdeal.asIdeal = Q
      rw [FinitePlace.maximalIdeal_mk]

/-- **Finite places.** The finite places of `K` lying above a finite place `w` of `F`
(`ℚ ⊆ F ⊆ K`), weighted by their local degree `e_v * f_v`, multiply up to the `[K : F]`-th power
of `A`.

Suggested route: `{v : FinitePlace K | v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal}`
is the image of `(w.maximalIdeal.asIdeal).primesOver (𝓞 K)` under `FinitePlace.mk` (bijection via
`FinitePlace.mk_eq_iff`, `FinitePlace.maximalIdeal_mk`), so
`∏ᶠ v ∈ {…}, A ^ (…) = ∏ P : (w.maximalIdeal.asIdeal).primesOver (𝓞 K), A ^ (e P * f P)`
(`finprod_mem_eq_of_bijOn`, `finprod_mem_eq_toFinset_prod`, then it is a `Fintype` sum:
`Set.Finite.fintype` from `IsDedekindDomain.primesOver_finite` / the instance in
`Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean`, available once `p.IsMaximal` is provided
by `Ideal.IsPrime.isMaximal p.isPrime p.ne_bot`). Then
`Finset.prod_pow_eq_pow_sum` turns it into `A ^ ∑ P, e P * f P`, and
`Ideal.sum_ramification_inertia_eq_finrank` (Mathlib, `RingTheory/RamificationInertia/Basic.lean`)
gives `∑ P, P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) = Module.finrank (𝓞 F) (𝓞 K)`, while
`IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K` identifies that with `Module.finrank F K`.
NOTE: this statement deliberately has NO dependency on `Submission.Work.BW.logHeight_intermediate`
(do not import that module: its file imports this one's sibling). -/
theorem finprod_liesOver_pow_fiber {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (w : FinitePlace F) (A : ℝ) :
    ∏ᶠ v ∈ {v : FinitePlace K | v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal},
        A ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
          v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) =
      A ^ Module.finrank F K := by
  classical
  set p := w.maximalIdeal.asIdeal with hp_def
  letI : p.IsMaximal := Ideal.IsPrime.isMaximal w.maximalIdeal.isPrime w.maximalIdeal.ne_bot
  -- the fiber of finite places above `w` is the set of primes of `𝓞 K` above `p`
  have hbij : Set.BijOn (fun v : FinitePlace K => v.maximalIdeal.asIdeal)
      {v : FinitePlace K | v.maximalIdeal.asIdeal.LiesOver p} (p.primesOver (𝓞 K)) := by
    rw [hp_def]
    exact liesOver_fiber_bijOn F w
  -- the weighted sum over the fiber is `[K : F]`
  have hsum : (∑ Q : p.primesOver (𝓞 K),
      Q.1.ramificationIdx (𝓞 F) * Q.1.inertiaDeg (𝓞 F)) = Module.finrank F K := by
    rw [Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)]
    exact (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K).symm
  rw [finprod_mem_eq_of_bijOn (f := fun v : FinitePlace K => A ^
        (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
          v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)))
      (g := fun Q : Ideal (𝓞 K) => A ^ (Q.ramificationIdx (𝓞 F) * Q.inertiaDeg (𝓞 F)))
      (fun v : FinitePlace K => v.maximalIdeal.asIdeal) hbij (fun _ _ => rfl)]
  rw [finprod_mem_eq_fintype_prod, Finset.prod_pow_eq_pow_sum, hsum]

end Work.BW

end

/- SOURCE: Submission.Work.BW.logHeight_intermediate -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Guidance from the project lead (the requester):

LEAD NOTES (Baker–Wüstholz drive). Route design: BW = Baker–Wüstholz, Crelle 442 (1993); section and lemma numbers are BW's. Shared definitions are in Submission.Work.BW.Defs (namespace Work.BW).
Sibling nodes are dispatched in parallel, each as module Submission.Work.BW.<name> with its statement already in place: liouville_logForm, lehmer_bound, minkowski_basis, kummer_indep, logHeight_intermediate, discriminant_bound, siegel_numberField, small_relation, kummer_reduction, aux_poly, analytic_core, bw_independent, logindep_reduction. multiplicity_prop and group_reduction come later.
If your proof needs a sibling's result, IMPORT its module and use its statement. Do NOT reprove it, and do not restate it under another name. Its sorry disappears when it lands.
The constants are tight (see the notes below): do not weaken any numeric constant in your statement. If you believe the statement is false, give a concrete counterexample.

# logHeight_intermediate — heights under field extension; 1–2k lines, low-medium risk

**Claim.** For `F ⊆ K` and `x : ι → F`, `h_K(x) = [K:F]·h_F(x)` (relative projective heights).

**Why it is needed.** `siegel_numberField` must be applied over `F = ℚ(α'₁,…,α'_r)`, not
over `K`:
* `K` may be much larger than `ℚ(α)`;
* `discr K` is uncontrolled;
* BW apply Lemma 1 to `K'`.

The resulting `p` must then be measured in `K`, which is what `aux_poly` states.

**Proof.** Split into infinite and finite places.
* **Infinite places.** The places of `K` above `w` have multiplicities summing to
  `[K:F]·mult(w)`. Mathlib has `InfinitePlace.comap` and `InfinitePlace.sum_mult_eq`.
* **Finite places.** `∑_{P|𝔭} e_P f_P = [K:F]`. Mathlib has `Ideal.sum_ramification_inertia`.
  The local absolute values `|x|_P = |x|_𝔭^{e_P f_P}` in Mathlib's normalisation.
-/

set_option linter.style.haveILetI false

namespace Work.BW

open NumberField IsDedekindDomain

open Classical

variable {K : Type*} [Field K] [NumberField K]

/-! ## Local comparison of places -/

/-- **Local comparison, finite places.** If a finite place `v` of `K` lies above the finite
place `w` of `F ⊆ K`, then on `F` the absolute values are related by
`|a|_v = |a|_w ^ (e_v * f_v)`. -/
lemma finitePlace_apply_of_liesOver (F : IntermediateField ℚ K) (v : FinitePlace K)
    (w : FinitePlace F) (h : v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal) (a : F) :
    v (algebraMap F K a) =
      w a ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
        v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  haveI := h
  have hh := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (K := F) (L := K)
    (v := w.maximalIdeal) (w := v.maximalIdeal) a
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply] at hh
  rw [FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_eq] at hh
  exact hh

/-- **Local comparison, infinite places.** If `v` is an infinite place of `K` restricting to
`w` on `F ⊆ K`, then `v` and `w` agree on `F`. -/
lemma infinitePlace_apply_of_comap_eq (F : IntermediateField ℚ K) {v : InfinitePlace K}
    {w : InfinitePlace F} (h : v.comap (algebraMap F K) = w) (a : F) :
    v (algebraMap F K a) = w a := by
  rw [← h, InfinitePlace.comap_apply]

/-! ## Restricting finite places -/

/-- The finite place of `F` below a finite place of `K`, for `ℚ ⊆ F ⊆ K`. -/
noncomputable def finitePlaceRestrict (F : IntermediateField ℚ K) (v : FinitePlace K) :
    FinitePlace F :=
  FinitePlace.mk (IsDedekindDomain.HeightOneSpectrum.under (𝓞 F) v.maximalIdeal)

lemma maximalIdeal_finitePlaceRestrict (F : IntermediateField ℚ K) (v : FinitePlace K) :
    (finitePlaceRestrict F v).maximalIdeal =
      IsDedekindDomain.HeightOneSpectrum.under (𝓞 F) v.maximalIdeal := by
  rw [finitePlaceRestrict, FinitePlace.maximalIdeal_mk]

lemma liesOver_finitePlaceRestrict (F : IntermediateField ℚ K) (v : FinitePlace K) :
    v.maximalIdeal.asIdeal.LiesOver (finitePlaceRestrict F v).maximalIdeal.asIdeal := by
  rw [maximalIdeal_finitePlaceRestrict]
  exact Ideal.over_under v.maximalIdeal.asIdeal

lemma finitePlaceRestrict_eq_iff (F : IntermediateField ℚ K) (v : FinitePlace K)
    (w : FinitePlace F) :
    finitePlaceRestrict F v = w ↔
      v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := by
  have h : finitePlaceRestrict F v = w ↔
      IsDedekindDomain.HeightOneSpectrum.under (𝓞 F) v.maximalIdeal = w.maximalIdeal := by
    constructor
    · rintro rfl; simp [maximalIdeal_finitePlaceRestrict]
    · intro hh; rw [finitePlaceRestrict, hh, FinitePlace.mk_maximalIdeal]
  rw [h]
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · rw [Ideal.liesOver_iff, ← hh, HeightOneSpectrum.under_asIdeal]
  · rw [Ideal.liesOver_iff, ← HeightOneSpectrum.under_asIdeal] at hh
    exact HeightOneSpectrum.ext_iff.mpr hh.symm

/-! ## Finiteness of the relevant fibres -/

/-- The finite places of `K` above a given finite place of `F` are finite in number. -/
lemma finite_setOf_liesOver_finitePlace (F : IntermediateField ℚ K) (w : FinitePlace F) :
    {v : FinitePlace K | v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal}.Finite := by
  haveI : (w.maximalIdeal.asIdeal).IsMaximal :=
    Ideal.IsPrime.isMaximal w.maximalIdeal.isPrime w.maximalIdeal.ne_bot
  have h : ((w.maximalIdeal.asIdeal).primesOver (𝓞 K)).Finite :=
    IsDedekindDomain.primesOver_finite (w.maximalIdeal.asIdeal) (𝓞 K)
  have hpre : {v : FinitePlace K |
      v.maximalIdeal.asIdeal ∈ (w.maximalIdeal.asIdeal).primesOver (𝓞 K)}.Finite :=
    Set.Finite.preimage (fun a _ b _ hab =>
      FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext_iff.mpr hab)) h
  refine hpre.subset fun v hv => ?_
  exact ⟨v.maximalIdeal.isPrime, hv⟩

/-- The support of `w ↦ ⨆ i, w (x i)` on the finite places of a number field is finite. -/
lemma finite_mulSupport_iSup_finitePlace {ι : Type*} [Finite ι] (F : IntermediateField ℚ K)
    {x : ι → F} (hx : x ≠ 0) :
    (Function.mulSupport fun w : FinitePlace F => ⨆ i, w (x i)).Finite := by
  classical
  have hne : ∃ i, x i ≠ 0 := by
    by_contra h
    apply hx
    funext i
    exact not_not.mp (not_exists.mp h i)
  haveI : Nonempty ι := ⟨hne.choose⟩
  have hsub : Function.mulSupport (fun w : FinitePlace F => ⨆ i, w (x i)) ⊆
      ⋃ i ∈ {i : ι | x i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (x i) := by
    intro w hw
    simp only [Function.mem_mulSupport] at hw
    obtain ⟨i, hi, hwi⟩ : ∃ i, x i ≠ 0 ∧ w (x i) ≠ 1 := by
      by_contra h
      apply hw
      obtain ⟨i₀, hi₀⟩ := hne
      have hw1 : w (x i₀) = 1 := by
        by_contra hw'
        exact (not_exists.mp h i₀) ⟨hi₀, hw'⟩
      refine le_antisymm (ciSup_le fun j => ?_) ?_
      · by_cases hj : x j = 0
        · rw [hj, map_zero]; norm_num
        · by_contra hwj
          exact (not_exists.mp h j) ⟨hj, (not_le.mp hwj).ne'⟩
      · rw [← hw1]
        exact le_ciSup (f := fun j => w (x j)) (Set.finite_range _).bddAbove i₀
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, by simpa using hwi⟩⟩
  exact (Set.Finite.biUnion (Set.toFinite _) fun i hi =>
    FinitePlace.hasFiniteMulSupport hi).subset hsub

/-! ## Assembly -/

/-- A product over a set containing the support is the product over everything. -/
lemma finprod_mem_eq_finprod_of_mulSupport_subset {α : Type*} {M : Type*} [CommMonoid M]
    {f : α → M} {s : Set α} (h : Function.mulSupport f ⊆ s) :
    ∏ᶠ a ∈ s, f a = ∏ᶠ a, f a := by
  rw [← finprod_mem_mulSupport f, ← finprod_mem_inter_mulSupport f s,
    Set.inter_eq_right.mpr h]

/-- The `iSup` of the values of `v` over the tuple `x` in terms of the restriction `w`. -/
lemma finitePlace_iSup_eq {ι : Type*} [Nonempty ι] (F : IntermediateField ℚ K)
    (v : FinitePlace K) (w : FinitePlace F)
    (h : v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal) (x : ι → F) :
    (⨆ i, v (x i : K)) =
      (⨆ i, w (x i)) ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
        v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  rw [Real.iSup_pow (f := fun i => w (x i)) (fun i => w.1.nonneg (x i))]
  exact iSup_congr fun i => finitePlace_apply_of_liesOver F v w h (x i)

/-- **The archimedean factor.** -/
lemma arch_factor {ι : Type*} [Finite ι] (F : IntermediateField ℚ K) (x : ι → F)
    (hx : x ≠ 0) :
    (∏ v : InfinitePlace K, (⨆ i, v (x i : K)) ^ v.mult) =
      (∏ w : InfinitePlace F, (⨆ i, w (x i)) ^ w.mult) ^ (Module.finrank F K : ℝ) := by
  classical
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx
  haveI : Nonempty ι := ⟨i₀⟩
  have hmain : (∏ v : InfinitePlace K, (⨆ i, v (x i : K)) ^ v.mult) =
      (∏ w : InfinitePlace F, (⨆ i, w (x i)) ^ w.mult) ^ Module.finrank F K := by
    have hdisj : (Set.univ : Set (InfinitePlace F)).PairwiseDisjoint
        fun w => {v : InfinitePlace K | v.comap (algebraMap F K) = w} := by
      intro w _ w' _ hww'
      change Disjoint {v : InfinitePlace K | v.comap (algebraMap F K) = w}
        {v : InfinitePlace K | v.comap (algebraMap F K) = w'}
      rw [Set.disjoint_iff]
      rintro v ⟨hv, hv'⟩
      exact hww' (hv.symm.trans hv')
    have hunion : (⋃ w ∈ (Set.univ : Set (InfinitePlace F)),
        {v : InfinitePlace K | v.comap (algebraMap F K) = w}) = Set.univ := by
      ext v
      exact ⟨fun _ => trivial, fun _ => Set.mem_iUnion.mpr ⟨v.comap (algebraMap F K),
        Set.mem_iUnion.mpr ⟨trivial, rfl⟩⟩⟩
    have hper : ∀ w ∈ (Set.univ : Set (InfinitePlace F)),
        (∏ᶠ v ∈ {v : InfinitePlace K | v.comap (algebraMap F K) = w},
          (⨆ i, v (x i : K)) ^ v.mult) =
          ((⨆ i, w (x i)) ^ w.mult) ^ Module.finrank F K := by
      intro w _
      refine (finprod_mem_congr rfl fun v hv => ?_).trans
        (prod_pow_mult_comap_fiber F w _)
      congr 1
      exact iSup_congr fun i => infinitePlace_apply_of_comap_eq F hv (x i)
    rw [← finprod_eq_prod_of_fintype, ← finprod_mem_univ, ← hunion,
      finprod_mem_biUnion hdisj Set.finite_univ (fun w _ => Set.toFinite _),
      finprod_mem_congr rfl hper, finprod_mem_univ, finprod_eq_prod_of_fintype,
      Finset.prod_pow]
  rw [hmain, Real.rpow_natCast]

/-- **The non-archimedean factor.** -/
lemma nonarch_factor {ι : Type*} [Finite ι] (F : IntermediateField ℚ K) (x : ι → F)
    (hx : x ≠ 0) :
    (∏ᶠ v : FinitePlace K, ⨆ i, v (x i : K)) =
      (∏ᶠ w : FinitePlace F, ⨆ i, w (x i)) ^ (Module.finrank F K : ℝ) := by
  classical
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx
  haveI : Nonempty ι := ⟨i₀⟩
  have hBfin : (Function.mulSupport fun w : FinitePlace F => ⨆ i, w (x i)).Finite :=
    finite_mulSupport_iSup_finitePlace F hx
  have hGsub : Function.mulSupport (fun v : FinitePlace K => ⨆ i, v (x i : K)) ⊆
      ⋃ w ∈ (hBfin.toFinset : Set (FinitePlace F)),
        {v : FinitePlace K | v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal} := by
    intro v hv
    have hv1 : (⨆ i, v (x i : K)) ≠ 1 := hv
    have hne1 : (⨆ i, (finitePlaceRestrict F v) (x i)) ≠ 1 := by
      intro h
      apply hv1
      rw [finitePlace_iSup_eq F v (finitePlaceRestrict F v)
        (liesOver_finitePlaceRestrict F v) x, h, one_pow]
    exact Set.mem_iUnion.mpr ⟨finitePlaceRestrict F v, Set.mem_iUnion.mpr
      ⟨(Set.Finite.mem_toFinset hBfin).mpr hne1, liesOver_finitePlaceRestrict F v⟩⟩
  have hper : ∀ w ∈ (hBfin.toFinset : Set (FinitePlace F)),
      (∏ᶠ v ∈ {v : FinitePlace K | v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal},
        (⨆ i, v (x i : K))) = ((⨆ i, w (x i)) ^ Module.finrank F K) := by
    intro w _
    refine (finprod_mem_congr rfl fun v hv => ?_).trans (finprod_liesOver_pow_fiber F w _)
    exact finitePlace_iSup_eq F v w hv x
  have hB'sub : Function.mulSupport
      (fun w : FinitePlace F => (⨆ i, w (x i)) ^ Module.finrank F K) ⊆
      (hBfin.toFinset : Set (FinitePlace F)) := by
    intro w hw
    simp only [Function.mem_mulSupport] at hw
    rw [Finset.mem_coe, Set.Finite.mem_toFinset hBfin]
    by_contra hw1
    rw [Function.mem_mulSupport] at hw1
    exact hw (by rw [not_not.mp hw1, one_pow])
  have hstep : (∏ᶠ v : FinitePlace K, ⨆ i, v (x i : K)) =
      ∏ᶠ w : FinitePlace F, (⨆ i, w (x i)) ^ Module.finrank F K := by
    have hdisj : (hBfin.toFinset : Set (FinitePlace F)).PairwiseDisjoint
        (fun w => {v : FinitePlace K |
          v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal}) := by
      intro w _ w' _ hww'
      change Disjoint {v : FinitePlace K |
          v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal}
        {v : FinitePlace K | v.maximalIdeal.asIdeal.LiesOver w'.maximalIdeal.asIdeal}
      rw [Set.disjoint_iff]
      rintro v ⟨hv, hv'⟩
      exact hww' (by
        have h1 : w.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal.under (𝓞 F) := hv.over
        have h2 : w'.maximalIdeal.asIdeal = v.maximalIdeal.asIdeal.under (𝓞 F) := hv'.over
        exact FinitePlace.maximalIdeal_injective
          (HeightOneSpectrum.ext_iff.mpr (h1.trans h2.symm)))
    have hbiUnion := finprod_mem_biUnion (f := fun v : FinitePlace K => ⨆ i, v (x i : K))
      (I := (hBfin.toFinset : Set (FinitePlace F)))
      (t := fun w => {v : FinitePlace K |
        v.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal})
      hdisj (hBfin.subset fun x hx => (Set.Finite.mem_toFinset hBfin).mp hx)
      (fun w _ => finite_setOf_liesOver_finitePlace F w)
    rw [← finprod_mem_eq_finprod_of_mulSupport_subset hGsub, hbiUnion,
      finprod_mem_congr rfl hper, finprod_mem_eq_finprod_of_mulSupport_subset hB'sub]
  rw [hstep, Real.rpow_natCast, ← finprod_pow hBfin]

/-! ## The main theorem -/

/-- Relative projective heights scale by the degree under field extension:
`h_K(x) = [K:F] · h_F(x)` for `x ∈ Fⁿ`, `F ⊆ K` an intermediate field. -/
theorem logHeight_intermediate {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) {ι : Type*} [Finite ι] (x : ι → F) :
    Height.logHeight (fun i => (x i : K)) = (Module.finrank F K : ℝ) * Height.logHeight x := by
  classical
  suffices hmul : Height.mulHeight (fun i => (x i : K)) =
      Height.mulHeight x ^ (Module.finrank F K : ℝ) by
    rw [Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight, hmul,
      Real.log_rpow (Height.mulHeight_pos x)]
  rcases eq_or_ne x 0 with hx | hx
  · subst hx
    simp
  · have hy : (fun i => (x i : K)) ≠ 0 := by
      intro h
      apply hx
      funext i
      have hi : algebraMap F K (x i) = 0 := congrFun h i
      rwa [FaithfulSMul.algebraMap_eq_zero_iff] at hi
    have hA : 0 ≤ ∏ w : InfinitePlace F, (⨆ i, w (x i)) ^ w.mult :=
      Finset.prod_nonneg fun w _ =>
        pow_nonneg (Real.iSup_nonneg fun i => w.1.nonneg (x i)) _
    have hB : 0 ≤ ∏ᶠ w : FinitePlace F, ⨆ i, w (x i) :=
      finprod_nonneg fun w => Real.iSup_nonneg fun i => w.1.nonneg (x i)
    rw [NumberField.mulHeight_eq hy, NumberField.mulHeight_eq hx, arch_factor F x hx,
      nonarch_factor F x hx, ← Real.mul_rpow hA hB]

end Work.BW

end

/- SOURCE: Submission.Work.BW.logHeight_one_intermediate -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- The affine logarithmic height of an element of an intermediate field, measured in the
ambient number field, scales by the relative degree: `h_K(x) = [K : F] · h_F(x)`. -/
theorem logHeight_one_intermediate {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (x : F) :
    Height.logHeight₁ (x : K) = (Module.finrank F K : ℝ) * Height.logHeight₁ x := by
  rw [Height.logHeight₁_eq_logHeight (K := K) (x := (x : K)),
      Height.logHeight₁_eq_logHeight (K := F) (x := x)]
  have h := logHeight_intermediate (K := K) F (x := (![x, 1] : Fin 2 → F))
  have hfun : (fun i => (((![x, 1] : Fin 2 → F) i : F) : K)) = ![((x : F) : K), 1] := by
    funext i
    fin_cases i <;> simp
  rw [hfun] at h
  rw [h]

end Work.BW

end

/- SOURCE: Submission.Work.BW.ulcm_le_four_pow -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# `ulcm k = lcm(1,…,k)` is at most `4 ^ k`

The least common multiple of `1, 2, …, k` satisfies `lcm(1,…,k) ≤ 4^k`.
The proof is the classical one: one shows the two divisibilities
* `lcm(1,…,2m) ∣ centralBinom m · lcm(1,…,m)`
* `lcm(1,…,2m+1) ∣ (2m+1 choose m) · lcm(1,…,m+1)`,
which follow from the usual lower bound on the `p`-adic valuation of a binomial
coefficient, and then runs a strong induction using `choose (2m) m ≤ 4^m` and
`choose (2m+1) m ≤ 2^{2m} = 4^m`.
-/

namespace Work.BW

open Finset

/-- `ulcm n` is `Nat.lcmUpto n` (`lcm` of `{1,…,n}`). -/
lemma ulcm_eq_lcmUpto (n : ℕ) : ulcm n = Nat.lcmUpto n := by
  rw [ulcm, Nat.lcmUpto, Finset.lcm_eq_lcm_image]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨y, hy, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

lemma ulcm_ne_zero (n : ℕ) : ulcm n ≠ 0 := by
  rw [ulcm_eq_lcmUpto]; exact Nat.lcmUpto_ne_zero n

lemma ulcm_pos (n : ℕ) : 0 < ulcm n := Nat.pos_of_ne_zero (ulcm_ne_zero n)

/-- The `p`-adic valuation of `ulcm n` is `⌊log_p n⌋` for a prime `p`. -/
lemma ulcm_factorization (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (ulcm n).factorization p = Nat.log p n := by
  rw [ulcm_eq_lcmUpto]; exact Nat.factorization_lcmUpto n hp

/-- The `p`-adic valuation of `choose (2m) m` is at least `⌊log_p (2m)⌋ - ⌊log_p m⌋`. -/
lemma factorization_choose_two_mul_ge {p : ℕ} (hp : p.Prime) (m : ℕ) :
    Nat.log p (2 * m) ≤ (Nat.choose (2 * m) m).factorization p + Nat.log p m := by
  by_cases hm : m = 0
  · subst hm; simp
  have hp1 : 1 < p := hp.one_lt
  set c := Nat.log p m with hc
  have hm_lt : m < p ^ (c + 1) := by rw [hc]; exact Nat.lt_pow_succ_log_self hp1 m
  have hpow : p ^ (c + 2) = p ^ (c + 1) * p := by
    have : c + 2 = (c + 1) + 1 := by omega
    rw [this, pow_succ]
  have h2mlt : 2 * m < p ^ (c + 2) := by
    rw [hpow]
    have : 2 * p ^ (c + 1) ≤ p ^ (c + 1) * p := by
      calc 2 * p ^ (c + 1) = p ^ (c + 1) * 2 := by rw [mul_comm]
        _ ≤ p ^ (c + 1) * p := Nat.mul_le_mul_left _ hp.two_le
    omega
  have hlog_le : Nat.log p (2 * m) ≤ c + 1 := by
    have := Nat.log_lt_of_lt_pow (b := p) (x := c + 2) (y := 2 * m) (by omega) h2mlt
    omega
  rcases lt_or_eq_of_le hlog_le with h | h
  · omega
  · have hge : 0 < (Nat.choose (2 * m) m).factorization p := by
      have hb : Nat.log p (2 * m) < c + 2 := by omega
      rw [Nat.factorization_choose hp (by omega) hb, Finset.card_pos]
      refine ⟨c + 1, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hm2 : m % p ^ (c + 1) = m := Nat.mod_eq_of_lt hm_lt
      have hsub : 2 * m - m = m := by omega
      rw [hsub, hm2]
      have hp_le : p ^ (c + 1) ≤ 2 * m := by
        have := Nat.pow_log_le_self p (by omega : 2 * m ≠ 0)
        rw [h] at this; exact this
      omega
    omega

/-- The `p`-adic valuation of `choose (2m+1) m` is at least
`⌊log_p (2m+1)⌋ - ⌊log_p (m+1)⌋`. -/
lemma factorization_choose_two_mul_add_one_ge {p : ℕ} (hp : p.Prime) (m : ℕ) :
    Nat.log p (2 * m + 1) ≤
      (Nat.choose (2 * m + 1) m).factorization p + Nat.log p (m + 1) := by
  have hp1 : 1 < p := hp.one_lt
  set c := Nat.log p (m + 1) with hc
  have hm_lt : m + 1 < p ^ (c + 1) := by rw [hc]; exact Nat.lt_pow_succ_log_self hp1 (m + 1)
  have hpow : p ^ (c + 2) = p ^ (c + 1) * p := by
    have : c + 2 = (c + 1) + 1 := by omega
    rw [this, pow_succ]
  have h2mlt : 2 * m + 1 < p ^ (c + 2) := by
    rw [hpow]
    have : 2 * p ^ (c + 1) ≤ p ^ (c + 1) * p := by
      calc 2 * p ^ (c + 1) = p ^ (c + 1) * 2 := by rw [mul_comm]
        _ ≤ p ^ (c + 1) * p := Nat.mul_le_mul_left _ hp.two_le
    omega
  have hlog_le : Nat.log p (2 * m + 1) ≤ c + 1 := by
    have := Nat.log_lt_of_lt_pow (b := p) (x := c + 2) (y := 2 * m + 1) (by omega) h2mlt
    omega
  rcases lt_or_eq_of_le hlog_le with h | h
  · omega
  · have hge : 0 < (Nat.choose (2 * m + 1) m).factorization p := by
      have hb : Nat.log p (2 * m + 1) < c + 2 := by omega
      rw [Nat.factorization_choose hp (by omega) hb, Finset.card_pos]
      refine ⟨c + 1, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hm2 : m % p ^ (c + 1) = m := Nat.mod_eq_of_lt (by omega)
      have hm2' : (m + 1) % p ^ (c + 1) = m + 1 := Nat.mod_eq_of_lt hm_lt
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub, hm2, hm2']
      have hp_le : p ^ (c + 1) ≤ 2 * m + 1 := by
        have := Nat.pow_log_le_self p (by omega : 2 * m + 1 ≠ 0)
        rw [h] at this; exact this
      omega
    omega

/-- `lcm(1,…,2m)` divides `centralBinom m · lcm(1,…,m)`. -/
lemma ulcm_two_mul_dvd (m : ℕ) : ulcm (2 * m) ∣ Nat.choose (2 * m) m * ulcm m := by
  rw [← Nat.factorization_prime_le_iff_dvd (ulcm_ne_zero (2 * m))
    (Nat.mul_ne_zero (Nat.choose_ne_zero (by omega)) (ulcm_ne_zero m))]
  intro p hp
  rw [ulcm_factorization (2 * m) hp,
    Nat.factorization_mul (Nat.choose_ne_zero (by omega)) (ulcm_ne_zero m),
    Finsupp.add_apply, ulcm_factorization m hp]
  exact factorization_choose_two_mul_ge hp m

/-- `lcm(1,…,2m+1)` divides `(2m+1 choose m) · lcm(1,…,m+1)`. -/
lemma ulcm_two_mul_add_one_dvd (m : ℕ) :
    ulcm (2 * m + 1) ∣ Nat.choose (2 * m + 1) m * ulcm (m + 1) := by
  rw [← Nat.factorization_prime_le_iff_dvd (ulcm_ne_zero (2 * m + 1))
    (Nat.mul_ne_zero (Nat.choose_ne_zero (by omega)) (ulcm_ne_zero (m + 1)))]
  intro p hp
  rw [ulcm_factorization (2 * m + 1) hp,
    Nat.factorization_mul (Nat.choose_ne_zero (by omega)) (ulcm_ne_zero (m + 1)),
    Finsupp.add_apply, ulcm_factorization (m + 1) hp]
  exact factorization_choose_two_mul_add_one_ge hp m

/-- `(2m).choose m ≤ 4 ^ m`. -/
lemma choose_two_mul_le_four_pow (m : ℕ) : Nat.choose (2 * m) m ≤ 4 ^ m := by
  have h : Nat.choose (2 * m) m ≤ 2 ^ (2 * m) := Nat.choose_le_two_pow _ _
  calc Nat.choose (2 * m) m ≤ 2 ^ (2 * m) := h
    _ = 4 ^ m := by rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, pow_mul]

/-- `(2m+1).choose m ≤ 4 ^ m`. -/
lemma choose_two_mul_add_one_le_four_pow (m : ℕ) : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have h : Nat.choose (2 * m + 1) m ≤ 2 ^ (2 * m) := Nat.choose_succ_le_two_pow (2 * m) m
  calc Nat.choose (2 * m + 1) m ≤ 2 ^ (2 * m) := h
    _ = 4 ^ m := by rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, pow_mul]

/-- `4 ^ m * 4 ^ n = 4 ^ (m + n)`. -/
lemma four_pow_mul (m n : ℕ) : 4 ^ m * 4 ^ n = 4 ^ (m + n) := by rw [pow_add]

theorem ulcm_le_four_pow (k : ℕ) : (ulcm k : ℝ) ≤ 4 ^ k := by
  have key : ulcm k ≤ 4 ^ k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases Nat.even_or_odd k with hk | hk
      · obtain ⟨m, hm⟩ := hk
        rw [hm, ← two_mul m] at ih ⊢
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp [ulcm]
        · have hmk : m < 2 * m := by omega
          have hpos : 0 < Nat.choose (2 * m) m * ulcm m :=
            Nat.mul_pos (Nat.choose_pos (by omega)) (ulcm_pos m)
          calc ulcm (2 * m)
              ≤ Nat.choose (2 * m) m * ulcm m := Nat.le_of_dvd hpos (ulcm_two_mul_dvd m)
            _ ≤ 4 ^ m * ulcm m := by
                gcongr; exact choose_two_mul_le_four_pow m
            _ ≤ 4 ^ m * 4 ^ m := by gcongr; exact ih m hmk
            _ = 4 ^ (2 * m) := by rw [four_pow_mul]; congr 1; omega
      · obtain ⟨m, rfl⟩ := hk
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp [ulcm]
        · have hmk : m + 1 < 2 * m + 1 := by omega
          have hpos : 0 < Nat.choose (2 * m + 1) m * ulcm (m + 1) :=
            Nat.mul_pos (Nat.choose_pos (by omega)) (ulcm_pos (m + 1))
          calc ulcm (2 * m + 1)
              ≤ Nat.choose (2 * m + 1) m * ulcm (m + 1) :=
                Nat.le_of_dvd hpos (ulcm_two_mul_add_one_dvd m)
            _ ≤ 4 ^ m * ulcm (m + 1) := by
                gcongr; exact choose_two_mul_add_one_le_four_pow m
            _ ≤ 4 ^ m * 4 ^ (m + 1) := by gcongr; exact ih (m + 1) hmk
            _ = 4 ^ (2 * m + 1) := by rw [four_pow_mul]; congr 1; omega
  exact_mod_cast key

end Work.BW

end

/- SOURCE: Submission.Work.BW.tijdeman_int -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Tijdeman's integrality lemma

For integers `x`, `k l m ≥ 0` the number
`u(k)^m · Θ(x;k,l,m)`, with `u(k) = lcm(1,…,k)` and
`Θ(x;k,l,m) = (1/m!)(d/dx)^m Δ(x;k)^l`, `Δ(x;k) = binom(x+k,k)`, is an integer.
This is the `q = 1`, `x ∈ ℤ` case of the integrality statement in Baker–Wüstholz §12
(see Tijdeman).

We prove it by reducing to the `l = 1` case with the Hasse–Leibniz rule, and then
establishing the `l = 1` statement
`k! ∣ u(k)^j · ∑_{t ∈ powersetCard (k-j) (range k)} ∏_{i∈t}(x+i+1)`
by a `p`-adic counting argument.
-/

namespace Work.BW

open Polynomial Finset

/-! ## `p`-adic valuation helpers -/

/-- `padicValRat p (z : ℚ)` is the `p`-adic valuation of `(z.natAbs).factorization p`. -/
lemma padicValRat_int_eq_factorization {p : ℕ} (hp : p.Prime) (z : ℤ) :
    padicValRat p (z : ℚ) = (((z.natAbs).factorization p : ℕ) : ℤ) := by
  have h : padicValRat p (z : ℚ) = ((padicValNat p z.natAbs : ℕ) : ℤ) := by
    rw [padicValRat.of_int]
    rfl
  rw [h, ← Nat.factorization_def _ hp]

/-- `p^s ∣ z.natAbs` iff the integer `p^s` divides `z`. -/
lemma pow_dvd_natAbs_iff {p s : ℕ} {z : ℤ} :
    p ^ s ∣ z.natAbs ↔ ((p ^ s : ℕ) : ℤ) ∣ z := by
  constructor
  · intro h
    have h' : ((p ^ s : ℕ) : ℤ) ∣ ((z.natAbs : ℕ) : ℤ) := by exact_mod_cast h
    rwa [Int.dvd_natAbs] at h'
  · intro h
    have h' : ((p ^ s : ℕ) : ℤ) ∣ ((z.natAbs : ℕ) : ℤ) := by
      rw [Int.dvd_natAbs]; exact h
    exact_mod_cast h'

/-- For `0 < n ≤ S`, `(n.factorization p : ℤ)` counts the `s ∈ {1,…,S}` with `p^s ∣ n`. -/
lemma factorization_eq_sum_ite {p : ℕ} (hp : p.Prime) {n S : ℕ} (hn : 0 < n) (hS : n ≤ S) :
    ((n.factorization p : ℕ) : ℤ)
      = ∑ s ∈ Finset.Icc 1 S, (if p ^ s ∣ n then (1 : ℤ) else 0) := by
  have h1 : ((n.factorization p : ℕ) : ℤ)
      = ∑ s ∈ Finset.Ico 1 n, (if p ^ s ∣ n then (1 : ℤ) else 0) := by
    rw [Nat.factorization_eq_card_pow_dvd _ hp, Finset.card_filter]
    push_cast
    rfl
  rw [h1]
  refine Finset.sum_subset ?_ ?_
  · intro y hy
    simp only [Finset.mem_Ico] at hy
    simp only [Finset.mem_Icc]
    omega
  · intro y hyS hy1
    simp only [Finset.mem_Icc] at hyS
    simp only [Finset.mem_Ico, not_and] at hy1
    have hyx : n ≤ y := by
      have := hy1 hyS.1
      omega
    rw [if_neg]
    intro hdiv
    have hle : p ^ y ≤ n := Nat.le_of_dvd hn hdiv
    have hlt : y < p ^ y := Nat.lt_pow_self (a := p) (n := y) hp.one_lt
    omega

/-- `padicValRat p` is additive over finite products of nonzero rationals. -/
lemma padicValRat_prod_finset {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  have key : ∀ s : Finset ι, (∀ i ∈ s, f i ≠ 0) →
      padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      simp
    · intro a s' ha ih hf
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (hf a (Finset.mem_insert_self a s'))
          (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
  exact key s hf

/-- The ultrametric lower bound for finite sums: if every term has valuation at least `B`, so does
the sum (when the sum is nonzero). -/
lemma le_padicValRat_sum_finset {ι : Type*} {p : ℕ} [Fact p.Prime] {s : Finset ι} {f : ι → ℚ}
    {B : ℤ} (h : ∀ i ∈ s, B ≤ padicValRat p (f i)) (hne : (∑ i ∈ s, f i) ≠ 0) :
    B ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  have key : ∀ s : Finset ι, (∀ i ∈ s, B ≤ padicValRat p (f i)) →
      (∑ i ∈ s, f i) ≠ 0 → B ≤ padicValRat p (∑ i ∈ s, f i) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _ hne
      exact absurd rfl hne
    · intro a s' ha ih hsum hne
      rw [Finset.sum_insert ha] at hne ⊢
      by_cases hs : (∑ i ∈ s', f i) = 0
      · rw [hs, add_zero]
        exact hsum a (Finset.mem_insert_self a s')
      · have hB : B ≤ padicValRat p (∑ i ∈ s', f i) :=
          ih (fun i hi => hsum i (Finset.mem_insert_of_mem hi)) hs
        exact le_trans (le_min (hsum a (Finset.mem_insert_self a s')) hB)
          (padicValRat.min_le_padicValRat_add hne)
  exact key s h hne

/-- Among `k` consecutive integers at least `k/m` are divisible by `m`. -/
lemma card_multiples_shift (k m : ℕ) (hm : 0 < m) (c : ℤ) :
    k / m ≤ ((Finset.range k).filter (fun i : ℕ => (m : ℤ) ∣ c + (i : ℤ))).card := by
  classical
  set r : ℤ := (-c) % (m : ℤ) with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  have hrm : r < (m : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
  have hdvd : (m : ℤ) ∣ c + r := by
    have h : (-c) = (m : ℤ) * ((-c) / (m : ℤ)) + r := by
      rw [hr]
      exact (Int.mul_ediv_add_emod (-c) (m : ℤ)).symm
    have h2 : c + r = -((m : ℤ) * ((-c) / (m : ℤ))) := by linarith
    rw [h2]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  set rN : ℕ := r.toNat with hrN
  have hrNcast : (rN : ℤ) = r := Int.toNat_of_nonneg hr0
  have hrNlt : rN < m := by omega
  set φ : ℕ → ℕ := fun j => j * m + rN with hφ
  have hφinj : Function.Injective φ := by
    intro a b hab
    simp only [hφ] at hab
    exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel hab)
  have hsub : (Finset.range (k / m)).image φ
      ⊆ (Finset.range k).filter (fun i : ℕ => (m : ℤ) ∣ c + (i : ℤ)) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have hj1 : j + 1 ≤ k / m := by omega
      have h2 : (j + 1) * m ≤ k :=
        le_trans (Nat.mul_le_mul_right m hj1) (Nat.div_mul_le_self k m)
      have h3 : j * m + m ≤ k := by
        have : (j + 1) * m = j * m + m := by ring
        omega
      simp only [hφ]
      omega
    · have hcast : ((φ j : ℕ) : ℤ) = (j : ℤ) * (m : ℤ) + r := by
        simp only [hφ]
        push_cast [hrNcast]
        ring
      rw [hcast]
      have h2 : c + ((j : ℤ) * (m : ℤ) + r) = (c + r) + (j : ℤ) * (m : ℤ) := by ring
      rw [h2]
      exact dvd_add hdvd (dvd_mul_left _ _)
  calc k / m = ((Finset.range (k / m)).image φ).card := by
        rw [Finset.card_image_of_injective _ hφinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

/-! ## The subset-sum of `k` consecutive integers -/

/-- `Hj x k j = ∑_{t ⊆ {0,…,k-1}, #t = k-j} ∏_{i∈t} (x+i+1) = e_{k-j}(x+1,…,x+k)`. -/
noncomputable def Hj (x : ℤ) (k j : ℕ) : ℤ :=
  ∑ t ∈ (Finset.range k).powersetCard (k - j), ∏ i ∈ t, (x + (i : ℤ) + 1)

/-- The `p`-adic level-sum lower bound for a product over a subset of a family of nonzero
integers, from lower bounds on the number of elements divisible by each `p^s`. -/
lemma level_sum_le {ι : Type*} [DecidableEq ι] (u : Finset ι) (b : ι → ℤ)
    (hb : ∀ i ∈ u, b i ≠ 0) {p : ℕ} (hp : p.Prime) (C : ℕ → ℕ) (e j : ℕ)
    (hcount : ∀ s ∈ Finset.Icc 1 e, C s ≤ (u.filter (fun i => ((p ^ s : ℕ) : ℤ) ∣ b i)).card)
    (t : Finset ι) (ht : t ⊆ u) (htc : t.card + j = u.card) :
    (∑ s ∈ Finset.Icc 1 e, max ((C s : ℤ) - (j : ℤ)) 0)
      ≤ ∑ i ∈ t, padicValRat p ((b i : ℤ) : ℚ) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hcount' : ∀ s ∈ Finset.Icc 1 e,
      C s ≤ (u.filter (fun i => p ^ s ∣ (b i).natAbs)).card := by
    intro s hs
    refine le_trans (hcount s hs) (le_of_eq ?_)
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [pow_dvd_natAbs_iff]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [← pow_dvd_natAbs_iff]⟩
  set S : ℕ := e + u.sup (fun i => (b i).natAbs) + 1 with hS
  have hleS : ∀ i ∈ u, (b i).natAbs ≤ S := by
    intro i hi
    have := Finset.le_sup (f := fun i => (b i).natAbs) hi
    omega
  have heS : e ≤ S := by omega
  have hgc : ∀ s, (∑ i ∈ t, (if p ^ s ∣ (b i).natAbs then (1 : ℤ) else 0))
      = ((t.filter (fun i => p ^ s ∣ (b i).natAbs)).card : ℤ) := by
    intro s
    have hcast : (∑ i ∈ t, (if p ^ s ∣ (b i).natAbs then (1 : ℤ) else 0))
        = ((∑ i ∈ t, (if p ^ s ∣ (b i).natAbs then (1 : ℕ) else 0) : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hcast, ← Finset.card_filter]
  have hlev : ∀ i ∈ t, (∑ s ∈ Finset.Icc 1 S, (if p ^ s ∣ (b i).natAbs then (1 : ℤ) else 0))
      = padicValRat p ((b i : ℤ) : ℚ) := by
    intro i hi
    rw [padicValRat_int_eq_factorization hp,
      factorization_eq_sum_ite hp (by simpa [Int.natAbs_ne_zero] using hb i (ht hi))
        (hleS i (ht hi))]
  have hper : ∀ s ∈ Finset.Icc 1 e, max ((C s : ℤ) - (j : ℤ)) 0
      ≤ ∑ i ∈ t, (if p ^ s ∣ (b i).natAbs then (1 : ℤ) else 0) := by
    intro s hs
    have h1 : C s ≤ (t.filter (fun i => p ^ s ∣ (b i).natAbs)).card + j := by
      have h2 := hcount' s hs
      have h3 : (u.filter (fun i => p ^ s ∣ (b i).natAbs)).card
          ≤ (t.filter (fun i => p ^ s ∣ (b i).natAbs)).card + (u \ t).card := by
        have hdisj : Disjoint (t.filter (fun i => p ^ s ∣ (b i).natAbs))
            ((u \ t).filter (fun i => p ^ s ∣ (b i).natAbs)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2
          exact (Finset.mem_sdiff.mp hx2.1).2 hx1.1
        have hun : u.filter (fun i => p ^ s ∣ (b i).natAbs)
            = (t.filter (fun i => p ^ s ∣ (b i).natAbs))
              ∪ ((u \ t).filter (fun i => p ^ s ∣ (b i).natAbs)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · intro hx
            by_cases hxt : x ∈ t
            · exact Or.inl ⟨hxt, hx.2⟩
            · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨hx.1, hxt⟩, hx.2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨ht h1, h2⟩
            · exact ⟨(Finset.mem_sdiff.mp h1).1, h2⟩
        rw [hun, Finset.card_union_of_disjoint hdisj]
        exact Nat.add_le_add_left (Finset.card_filter_le _ _) _
      have h4 : (u \ t).card = j := by
        rw [Finset.card_sdiff_of_subset ht]
        omega
      omega
    rw [hgc s]
    have h5 : ((C s : ℤ) - (j : ℤ))
        ≤ ((t.filter (fun i => p ^ s ∣ (b i).natAbs)).card : ℤ) := by omega
    exact max_le h5 (by positivity)
  have hstep1 : (∑ s ∈ Finset.Icc 1 e, max ((C s : ℤ) - (j : ℤ)) 0)
      ≤ ∑ s ∈ Finset.Icc 1 e,
          ∑ i ∈ t, (if p ^ s ∣ (b i).natAbs then (1 : ℤ) else 0) :=
    Finset.sum_le_sum hper
  have hstep2 : (∑ s ∈ Finset.Icc 1 e,
        ∑ i ∈ t, (if p ^ s ∣ (b i).natAbs then (1 : ℤ) else 0))
      ≤ ∑ s ∈ Finset.Icc 1 S,
          ∑ i ∈ t, (if p ^ s ∣ (b i).natAbs then (1 : ℤ) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right heS)
      (fun s _ _ => by rw [hgc s]; positivity)
  have hstep3 : (∑ s ∈ Finset.Icc 1 S,
        ∑ i ∈ t, (if p ^ s ∣ (b i).natAbs then (1 : ℤ) else 0))
      = ∑ i ∈ t, padicValRat p ((b i : ℤ) : ℚ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact hlev i hi
  linarith [hstep1, hstep2, hstep3]

/-! ## The value formula for `hasseDeriv` of `deltaPoly` -/

lemma taylor_deltaPoly (k : ℕ) (x : ℤ) :
    Polynomial.taylor (x : ℚ) (deltaPoly k)
      = ((k.factorial : ℚ)⁻¹) • ∏ i ∈ Finset.range k,
          (Polynomial.X + Polynomial.C ((x : ℚ) + ((i : ℚ) + 1))) := by
  unfold deltaPoly
  rw [Polynomial.taylor_apply]
  simp only [Polynomial.smul_eq_C_mul]
  rw [Polynomial.C_mul_comp, Polynomial.prod_comp]
  refine congrArg (fun z : Polynomial ℚ => Polynomial.C ((k.factorial : ℚ)⁻¹) * z) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← Polynomial.C_add]

theorem aeval_hasseDeriv_deltaPoly (k j : ℕ) (hjk : j ≤ k) (x : ℤ) :
    Polynomial.aeval (x : ℚ) (Polynomial.hasseDeriv j (deltaPoly k))
      = ((Hj x k j : ℤ) : ℚ) / ((k.factorial : ℚ)) := by
  have hcoeff : (Polynomial.taylor (x : ℚ) (deltaPoly k)).coeff j
      = ((k.factorial : ℚ)⁻¹) * ((Hj x k j : ℤ) : ℚ) := by
    rw [taylor_deltaPoly, Polynomial.coeff_smul,
      Finset.prod_X_add_C_coeff _ _ (by simpa using hjk), Finset.card_range]
    unfold Hj
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [Polynomial.coe_aeval_eq_eval, ← Polynomial.taylor_coeff (x : ℚ) (deltaPoly k) j,
    hcoeff, div_eq_inv_mul]

/-! ## The `l = 1` integrality core -/

theorem tijdeman_core (k j : ℕ) (hjk : j ≤ k) (x : ℤ) :
    (k.factorial : ℤ) ∣ (ulcm k : ℤ)^j * Hj x k j := by
  classical
  rcases k with _ | k
  · have hj0 : j = 0 := by omega
    subst hj0
    simp [Hj]
  · by_cases hH : Hj x (k+1) j = 0
    · rw [hH, mul_zero]; exact dvd_zero _
    · rw [← Int.natAbs_dvd_natAbs]
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hn : ulcm (k+1) ^ j * (Hj x (k+1) j).natAbs ≠ 0 :=
        Nat.mul_ne_zero (pow_ne_zero _ (ulcm_ne_zero (k+1))) (Int.natAbs_ne_zero.mpr hH)
      refine (Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero (k+1)) hn).mp ?_
      intro p hp
      haveI : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_mul (pow_ne_zero _ (ulcm_ne_zero (k+1)))
          (Int.natAbs_ne_zero.mpr hH),
        Nat.factorization_pow]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ulcm_factorization (k+1) hp]
      have hmain : (((k+1).factorial).factorization p : ℤ)
          ≤ (j : ℤ) * (Nat.log p (k+1) : ℤ)
            + (((Hj x (k+1) j).natAbs).factorization p : ℤ) := by
        have hset : Finset.Ico 1 (Nat.log p (k+1) + 1) = Finset.Icc 1 (Nat.log p (k+1)) := by
          ext y
          simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
        have hfac : (((k+1).factorial).factorization p : ℤ)
            = ∑ s ∈ Finset.Icc 1 (Nat.log p (k+1)), (((k+1) / p ^ s : ℕ) : ℤ) := by
          have h := Nat.factorization_factorial hp (n := k+1)
            (b := Nat.log p (k+1) + 1) (by omega)
          rw [h, hset]
          push_cast
          rfl
        have hU : (∑ s ∈ Finset.Icc 1 (Nat.log p (k+1)),
              max ((((k+1) / p ^ s : ℕ) : ℤ) - (j : ℤ)) 0)
            ≤ (((Hj x (k+1) j).natAbs).factorization p : ℤ) := by
          rw [← padicValRat_int_eq_factorization hp (Hj x (k+1) j)]
          by_cases hzero : ∃ i ∈ Finset.range (k+1), x + (i : ℤ) + 1 = 0
          · obtain ⟨i0, hi0, hi0z⟩ := hzero
            have hi0' : i0 < k+1 := Finset.mem_range.mp hi0
            have hj1 : 1 ≤ j := by
              by_contra hcon
              have hj0 : j = 0 := by omega
              exact hH (by
                rw [hj0, Hj, Nat.sub_zero]
                have hps : (Finset.range (k+1)).powersetCard (k+1)
                    = {Finset.range (k+1)} := by
                  have h := Finset.powersetCard_self (Finset.range (k+1))
                  rwa [Finset.card_range] at h
                rw [hps, Finset.sum_singleton]
                exact Finset.prod_eq_zero hi0 hi0z)
            set u : Finset ℕ := (Finset.range (k+1)).erase i0 with hu
            have hbu : ∀ i ∈ u, x + (i : ℤ) + 1 ≠ 0 := by
              intro i hi
              have hi' := (Finset.mem_erase.mp hi).1
              intro h
              exact hi' (by omega)
            have hHj : Hj x (k+1) j
                = ∑ t ∈ u.powersetCard (k+1 - j), ∏ i ∈ t, (x + (i : ℤ) + 1) := by
              rw [Hj]
              refine (Finset.sum_subset ?_ ?_).symm
              · intro t ht
                exact Finset.powersetCard_mono (Finset.erase_subset _ _) ht
              · intro t ht htu
                have ht2 : t ⊆ Finset.range (k+1) := (Finset.mem_powersetCard.mp ht).1
                have hex : ∃ i ∈ t, i = i0 := by
                  by_contra hcon
                  push_neg at hcon
                  exact htu (Finset.mem_powersetCard.mpr
                    ⟨fun i hi => Finset.mem_erase.mpr ⟨hcon i hi, ht2 hi⟩,
                      (Finset.mem_powersetCard.mp ht).2⟩)
                obtain ⟨i, hit, rfl⟩ := hex
                exact Finset.prod_eq_zero hit hi0z
            have hcount : ∀ s ∈ Finset.Icc 1 (Nat.log p (k+1)), (k+1) / p ^ s - 1
                ≤ (u.filter (fun i : ℕ => ((p ^ s : ℕ) : ℤ) ∣ x + (i : ℤ) + 1)).card := by
              intro s hs
              have hcs := card_multiples_shift (k+1) (p ^ s) (Nat.pow_pos (n := s) hp.pos) (x + 1)
              have hfilt : (Finset.range (k+1)).filter
                    (fun i : ℕ => ((p ^ s : ℕ) : ℤ) ∣ (x + 1) + (i : ℤ))
                  = (Finset.range (k+1)).filter
                    (fun i : ℕ => ((p ^ s : ℕ) : ℤ) ∣ x + (i : ℤ) + 1) := by
                refine Finset.filter_congr ?_
                intro i _
                constructor <;> intro h <;> (convert h using 1; ring)
              rw [hfilt] at hcs
              have hsplit : ((Finset.range (k+1)).filter
                    (fun i : ℕ => ((p ^ s : ℕ) : ℤ) ∣ x + (i : ℤ) + 1)).card
                  = (u.filter
                      (fun i : ℕ => ((p ^ s : ℕ) : ℤ) ∣ x + (i : ℤ) + 1)).card + 1 := by
                have heq : (Finset.range (k+1)).filter
                      (fun i : ℕ => ((p ^ s : ℕ) : ℤ) ∣ x + (i : ℤ) + 1)
                    = insert i0 (u.filter
                        (fun i : ℕ => ((p ^ s : ℕ) : ℤ) ∣ x + (i : ℤ) + 1)) := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_insert, hu, Finset.mem_erase,
                    Finset.mem_range]
                  constructor
                  · intro h
                    by_cases hi : i = i0
                    · exact Or.inl hi
                    · exact Or.inr ⟨⟨hi, h.1⟩, h.2⟩
                  · rintro (rfl | ⟨⟨hi, hi2⟩, h3⟩)
                    · exact ⟨hi0', by rw [hi0z]; exact dvd_zero _⟩
                    · exact ⟨hi2, h3⟩
                rw [heq, Finset.card_insert_of_notMem (by
                  rw [Finset.mem_filter]
                  rintro ⟨h1, -⟩
                  rw [hu] at h1
                  exact (Finset.mem_erase.mp h1).1 rfl)]
              omega
            have hsum_eq : ((Hj x (k+1) j : ℤ) : ℚ)
                = ∑ t ∈ u.powersetCard (k+1 - j),
                    ∏ i ∈ t, (((x + (i : ℤ) + 1 : ℤ)) : ℚ) := by
              rw [hHj]
              push_cast
              rfl
            rw [hsum_eq]
            refine le_padicValRat_sum_finset (s := u.powersetCard (k+1 - j)) ?_ ?_
            · intro t ht
              rw [padicValRat_prod_finset _ _
                (fun i hi => by
                  simp only [Int.cast_ne_zero]
                  exact hbu i ((Finset.mem_powersetCard.mp ht).1 hi))]
              refine le_trans (le_of_eq ?_)
                (level_sum_le u (fun i => x + (i : ℤ) + 1) hbu hp
                  (fun s => (k+1) / p ^ s - 1) (Nat.log p (k+1)) (j - 1) hcount t
                  (Finset.mem_powersetCard.mp ht).1 ?_)
              · refine Finset.sum_congr rfl fun s hs => ?_
                have hs1 : 1 ≤ (k+1) / p ^ s := by
                  have hpk : p ^ s ≤ k+1 := le_trans
                    (pow_le_pow_right' hp.one_lt.le (Finset.mem_Icc.mp hs).2)
                    (Nat.pow_log_le_self p (Nat.succ_ne_zero k))
                  calc 1 = p ^ s / p ^ s := (Nat.div_self (show 0 < p ^ s from Nat.pow_pos (n := s) hp.pos)).symm
                    _ ≤ (k+1) / p ^ s := Nat.div_le_div_right hpk
                have h1 : (((k+1) / p ^ s - 1 : ℕ) : ℤ) = (((k+1) / p ^ s : ℕ) : ℤ) - 1 := by
                  rw [Nat.cast_sub hs1, Nat.cast_one]
                have h2 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by
                  rw [Nat.cast_sub hj1, Nat.cast_one]
                have hab : (((k+1) / p ^ s - 1 : ℕ) : ℤ) - ((j - 1 : ℕ) : ℤ)
                    = (((k+1) / p ^ s : ℕ) : ℤ) - (j : ℤ) := by rw [h1, h2]; ring
                rw [hab]
              · rw [(Finset.mem_powersetCard.mp ht).2, hu, Finset.card_erase_of_mem hi0,
                  Finset.card_range]
                omega
            · have hq : ((Hj x (k+1) j : ℤ) : ℚ) ≠ 0 := by simpa using hH
              rwa [hsum_eq] at hq
          · push_neg at hzero
            have hsum_eq : ((Hj x (k+1) j : ℤ) : ℚ)
                = ∑ t ∈ (Finset.range (k+1)).powersetCard (k+1 - j),
                    ∏ i ∈ t, (((x + (i : ℤ) + 1 : ℤ)) : ℚ) := by
              rw [Hj]; push_cast; rfl
            rw [hsum_eq]
            refine le_padicValRat_sum_finset
              (s := (Finset.range (k+1)).powersetCard (k+1 - j)) ?_ ?_
            · intro t ht
              rw [padicValRat_prod_finset _ _
                (fun i hi => by
                  exact_mod_cast hzero i ((Finset.mem_powersetCard.mp ht).1 hi))]
              exact level_sum_le (Finset.range (k+1)) (fun i => x + (i : ℤ) + 1)
                (fun i hi => hzero i hi) hp (fun s => (k+1) / p ^ s) (Nat.log p (k+1)) j
                (fun s _ => by
                  have hcs := card_multiples_shift (k+1) (p ^ s) (Nat.pow_pos (n := s) hp.pos) (x + 1)
                  have hfilt : (Finset.range (k+1)).filter
                        (fun i : ℕ => ((p ^ s : ℕ) : ℤ) ∣ (x + 1) + (i : ℤ))
                      = (Finset.range (k+1)).filter
                        (fun i : ℕ => ((p ^ s : ℕ) : ℤ) ∣ x + (i : ℤ) + 1) := by
                    refine Finset.filter_congr ?_
                    intro i _
                    constructor <;> intro h <;> (convert h using 1; ring)
                  rwa [hfilt] at hcs)
                t (Finset.mem_powersetCard.mp ht).1
                (by rw [(Finset.mem_powersetCard.mp ht).2, Finset.card_range]; omega)
            · have hq : ((Hj x (k+1) j : ℤ) : ℚ) ≠ 0 := by simpa using hH
              rwa [hsum_eq] at hq
        have hle : (∑ s ∈ Finset.Icc 1 (Nat.log p (k+1)),
              ((((k+1) / p ^ s : ℕ) : ℤ) - (j : ℤ)))
            ≤ ∑ s ∈ Finset.Icc 1 (Nat.log p (k+1)),
                max ((((k+1) / p ^ s : ℕ) : ℤ) - (j : ℤ)) 0 :=
          Finset.sum_le_sum fun s _ => le_max_left _ _
        have hsum : (∑ s ∈ Finset.Icc 1 (Nat.log p (k+1)),
              ((((k+1) / p ^ s : ℕ) : ℤ) - (j : ℤ)))
            = (∑ s ∈ Finset.Icc 1 (Nat.log p (k+1)), (((k+1) / p ^ s : ℕ) : ℤ))
              - (Nat.log p (k+1) : ℤ) * (j : ℤ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            show Nat.log p (k+1) + 1 - 1 = Nat.log p (k+1) from by omega]
        linarith [hfac, hU, hle, hsum]
      omega

/-! ## Assembly -/

theorem tijdeman_one (k j : ℕ) (x : ℤ) :
    ∃ N : ℤ, (ulcm k : ℚ)^j *
      Polynomial.aeval (x : ℚ) (Polynomial.hasseDeriv j (deltaPoly k)) = (N : ℚ) := by
  by_cases hjk : j ≤ k
  · obtain ⟨N, hN⟩ := tijdeman_core k j hjk x
    refine ⟨N, ?_⟩
    rw [aeval_hasseDeriv_deltaPoly k j hjk x]
    have hq : (ulcm k : ℚ)^j * ((Hj x k j : ℤ) : ℚ) = (N : ℚ) * (k.factorial : ℚ) := by
      have h := congrArg (fun z : ℤ => (z : ℚ)) hN
      push_cast at h
      rw [h]; ring
    have hC : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [← mul_div_assoc, div_eq_iff hC]
    exact hq
  · refine ⟨0, ?_⟩
    have hdeg : (deltaPoly k).natDegree < j := by
      have hle : (deltaPoly k).natDegree ≤ k := by
        unfold deltaPoly
        refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        have h1 : (∑ i ∈ Finset.range k,
              (Polynomial.X + Polynomial.C ((i : ℚ) + 1)).natDegree)
            = ∑ _i ∈ Finset.range k, 1 := by
          refine Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_add_C _
        rw [h1]
        simp
      omega
    rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ hdeg, map_zero, mul_zero]
    norm_num

theorem tijdeman_aux (k : ℕ) : ∀ l m : ℕ, ∀ x : ℤ, ∃ N : ℤ,
    (ulcm k : ℚ)^m * Polynomial.aeval (x : ℚ)
      (Polynomial.hasseDeriv m ((deltaPoly k) ^ l)) = (N : ℚ) := by
  intro l
  induction l with
  | zero =>
    intro m x
    rw [pow_zero]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine ⟨1, ?_⟩
      rw [pow_zero, Polynomial.hasseDeriv_zero']
      norm_num
    · refine ⟨0, ?_⟩
      rw [Polynomial.hasseDeriv_apply_one (k := m) hm, map_zero, mul_zero]
      norm_num
  | succ l ih =>
    intro m x
    rw [pow_succ]
    choose N1 hN1 using fun (ij : ℕ × ℕ) => ih ij.1 x
    choose N2 hN2 using fun (ij : ℕ × ℕ) => tijdeman_one k ij.2 x
    refine ⟨∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, N1 ij * N2 ij, ?_⟩
    have key : (ulcm k : ℚ)^m * (Polynomial.aeval (x : ℚ))
          (Polynomial.hasseDeriv m ((deltaPoly k)^l * deltaPoly k))
        = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, ((N1 ij * N2 ij : ℤ) : ℚ) := by
      rw [Polynomial.hasseDeriv_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum : ij.1 + ij.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [map_mul]
      calc (ulcm k : ℚ)^m * ((Polynomial.aeval (x : ℚ))
              (Polynomial.hasseDeriv ij.1 ((deltaPoly k)^l)) *
            (Polynomial.aeval (x : ℚ)) (Polynomial.hasseDeriv ij.2 (deltaPoly k)))
          = ((ulcm k : ℚ)^ij.1 * (Polynomial.aeval (x : ℚ))
                (Polynomial.hasseDeriv ij.1 ((deltaPoly k)^l))) *
            ((ulcm k : ℚ)^ij.2 * (Polynomial.aeval (x : ℚ))
                (Polynomial.hasseDeriv ij.2 (deltaPoly k))) := by
              rw [← hsum, pow_add]; ring
        _ = (N1 ij : ℚ) * (N2 ij : ℚ) := by rw [hN1 ij, hN2 ij]
        _ = ((N1 ij * N2 ij : ℤ) : ℚ) := by push_cast; ring
    rw [key, ← Int.cast_sum]

theorem tijdeman_int (x : ℤ) (k l m : ℕ) :
    ∃ N : ℤ, (ulcm k : ℚ) ^ m * thetaRat x k l m = (N : ℚ) :=
  tijdeman_aux k l m x

end Work.BW

end

/- SOURCE: Submission.Work.BW.norm_Theta_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The growth bound for `Θ(z;k,l,m)` (Baker–Wüstholz, Crelle 442 (1993), §12)

`Θ(z;k,l,m) = (1/m!) (d/dz)^m Δ(z;k)^l`, where `Δ(z;k) = (z+1)⋯(z+k)/k!`.

The two classical inputs are

* `‖Δ(z;k)‖ ≤ (e (1 + |z|/k))^k`, i.e. `|Δ|` grows at most like `(e(1+|z|/k))^k`; and
* Cauchy's estimate at radius `1`, which bounds the `m`-th Taylor coefficient of a polynomial
  by the supremum of the polynomial on the circle of radius `1` — uniformly in `m`.

Combining them with `‖w‖ ≤ ‖z‖ + 1` for `‖w - z‖ = 1` and `e(1 + (b+1)/k) ≤ 2e(1 + b/k) ≤ e³(1+b/k)`
gives the stated `(e³(1 + |z|/k))^{kl}` bound.
-/

namespace Work.BW

open Complex

/-- The `m`-th analytic derivative of the polynomial function of `P` is the formal `m`-th
derivative of `P`, evaluated at the point. -/
private lemma bwLocal279_iteratedDeriv_poly_eval (P : Polynomial ℂ) (m : ℕ) :
    iteratedDeriv m (fun w => P.eval w) = fun w => (Polynomial.derivative^[m] P).eval w := by
  induction m with
  | zero => ext w; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    ext w
    simp

/-- **Cauchy's estimate at radius `1`.** Every Taylor coefficient of `P` at `z` is bounded by
`C`, provided `‖P‖ ≤ C` on the circle `‖w - z‖ = 1`. In particular the bound is uniform in `m`. -/
private lemma bwLocal279_norm_taylor_coeff_le (P : Polynomial ℂ) (m : ℕ) (z : ℂ) (C : ℝ)
    (hC : ∀ w ∈ Metric.sphere z 1, ‖P.eval w‖ ≤ C) :
    ‖(Polynomial.taylor z P).coeff m‖ ≤ C := by
  have hf : DiffContOnCl ℂ (fun w => P.eval w) (Metric.ball z 1) := P.differentiable.diffContOnCl
  have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (F := ℂ) m
    (by norm_num : (0:ℝ) < 1) hf hC
  have h3 : (Polynomial.derivative^[m] P).eval z
      = ((m.factorial : ℂ)) * (Polynomial.taylor z P).coeff m := by
    have h : (m.factorial • Polynomial.hasseDeriv m) P = Polynomial.derivative^[m] P :=
      congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) m) P
    rw [← h, LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul, ← Polynomial.taylor_coeff]
  have hm : (0:ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hkey : (m.factorial : ℝ) * ‖(Polynomial.taylor z P).coeff m‖ ≤ (m.factorial : ℝ) * C := by
    have h := hcau
    rw [show iteratedDeriv m (fun w => P.eval w) z = (Polynomial.derivative^[m] P).eval z from
      congr_fun (bwLocal279_iteratedDeriv_poly_eval P m) z] at h
    rw [h3, norm_mul, Complex.norm_natCast, one_pow, div_one] at h
    exact h
  exact le_of_mul_le_mul_left hkey hm

/-- `Δ(z;k) = (k!)⁻¹ ∏_{i<k} (z + i + 1)`, the explicit form of the polynomial `Δ(·;k)`. -/
private lemma bwLocal279_Delta_eq (z : ℂ) (k : ℕ) :
    Delta z k = ((k.factorial : ℂ))⁻¹ * ∏ i ∈ Finset.range k, (z + ((i : ℂ) + 1)) := by
  rw [Delta, deltaPoly, Polynomial.qsmul_eq_C_mul, map_mul, Polynomial.aeval_C]
  congr 1
  · push_cast; ring
  · rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
    push_cast
    ring

/-- `‖Δ(z;k)‖ ≤ (e(1 + |z|/k))^k`. -/
private lemma bwLocal279_norm_Delta_le_aux (z : ℂ) (k : ℕ) :
    ‖Delta z k‖ ≤ (Real.exp 1 * (1 + ‖z‖ / (k : ℝ)))^k := by
  have hprod : ‖∏ i ∈ Finset.range k, (z + ((i : ℂ) + 1))‖ ≤ (‖z‖ + k)^k := by
    calc ‖∏ i ∈ Finset.range k, (z + ((i : ℂ) + 1))‖
        ≤ ∏ i ∈ Finset.range k, ‖z + ((i : ℂ) + 1)‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ i ∈ Finset.range k, (‖z‖ + k) := by
          refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i hi => ?_)
          have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by
            have : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
            exact_mod_cast this
          have hnorm : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by
            rw [show (i : ℂ) + 1 = ((i + 1 : ℕ) : ℂ) by push_cast; ring]
            rw [Complex.norm_natCast]; push_cast; ring
          calc ‖z + ((i : ℂ) + 1)‖ ≤ ‖z‖ + ‖((i : ℂ) + 1)‖ := norm_add_le _ _
            _ = ‖z‖ + ((i : ℝ) + 1) := by rw [hnorm]
            _ ≤ ‖z‖ + (k : ℝ) := by linarith
      _ = (‖z‖ + k)^k := by rw [Finset.prod_const, Finset.card_range]
  have hbound : ‖Delta z k‖ ≤ ((k.factorial : ℝ))⁻¹ * (‖z‖ + k)^k := by
    rw [bwLocal279_Delta_eq, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  rcases eq_or_ne k 0 with hk | hk
  · subst hk
    simp [Delta, deltaPoly]
  · have hkpos : (0:ℝ) < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hfact : ((k:ℝ))^k ≤ Real.exp (k:ℝ) * ((k.factorial:ℝ)) := by
      have h := Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k) k
      rwa [div_le_iff₀ (by positivity : (0:ℝ) < ((k.factorial:ℝ)))] at h
    have h3 : ((k.factorial:ℝ))⁻¹ ≤ Real.exp (k:ℝ) / ((k:ℝ)^k) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hfact]
    have hstep : ((k.factorial:ℝ))⁻¹ * (‖z‖ + k)^k
        ≤ (Real.exp (k:ℝ) / ((k:ℝ)^k)) * (‖z‖ + k)^k :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have hfinal : (Real.exp (k:ℝ) / ((k:ℝ)^k)) * (‖z‖ + k)^k
        = (Real.exp 1 * (1 + ‖z‖ / (k:ℝ)))^k := by
      have hexp : Real.exp (k:ℝ) = (Real.exp 1)^k := by
        rw [← Real.exp_nat_mul]; norm_num
      have hdiv : (‖z‖ + (k:ℝ)) / (k:ℝ) = 1 + ‖z‖ / (k:ℝ) := by
        rw [add_div, div_self (ne_of_gt hkpos)]; ring
      rw [hexp, div_mul_eq_mul_div, ← mul_pow, ← div_pow, mul_div_assoc, hdiv, mul_pow]
    calc ‖Delta z k‖ ≤ ((k.factorial : ℝ))⁻¹ * (‖z‖ + k)^k := hbound
      _ ≤ (Real.exp (k:ℝ) / ((k:ℝ)^k)) * (‖z‖ + k)^k := hstep
      _ = (Real.exp 1 * (1 + ‖z‖ / (k:ℝ)))^k := hfinal

/-- `1/k ≤ 1` for every natural number `k` (with `1/0 = 0`). -/
private lemma bwLocal279_one_div_natCast_le_one (k : ℕ) : (1:ℝ)/(k:ℝ) ≤ 1 := by
  rcases eq_or_ne k 0 with hk | hk
  · subst hk; simp
  · have hkpos : (0:ℝ) < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    rw [div_le_iff₀ hkpos, one_mul]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hk

/-- On the circle `‖w - z‖ = 1`, the `l`-th power of `Δ` is bounded by `(e³(1+|z|/k))^{kl}`. -/
private lemma bwLocal279_norm_Delta_pow_le_aux (z w : ℂ) (k l : ℕ) (hw : ‖w - z‖ = 1) :
    ‖Delta w k ^ l‖ ≤ (Real.exp 3 * (1 + ‖z‖ / (k : ℝ))) ^ (k * l) := by
  have hwz : ‖w‖ ≤ ‖z‖ + 1 := by
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ = ‖z‖ + 1 := by rw [hw]; ring
  have hbase : Real.exp 1 * (1 + ‖w‖ / (k:ℝ)) ≤ Real.exp 3 * (1 + ‖z‖ / (k:ℝ)) := by
    have hd1 : ‖w‖/(k:ℝ) ≤ (‖z‖ + 1)/(k:ℝ) :=
      div_le_div_of_nonneg_right hwz (by positivity)
    have hd2 : (‖z‖ + 1)/(k:ℝ) = ‖z‖/(k:ℝ) + 1/(k:ℝ) := by rw [add_div]
    have h1k : (1:ℝ)/(k:ℝ) ≤ 1 := bwLocal279_one_div_natCast_le_one k
    have hz : (0:ℝ) ≤ ‖z‖/(k:ℝ) := by positivity
    have h2 : (1:ℝ) + ‖w‖/(k:ℝ) ≤ 2 * (1 + ‖z‖/(k:ℝ)) := by
      nlinarith [hd1, hd2, h1k, hz]
    have hE : Real.exp 2 * Real.exp 1 = Real.exp 3 := by
      rw [← Real.exp_add]; norm_num
    have he2 : (2:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    have h2e : 2 * Real.exp 1 ≤ Real.exp 3 :=
      (mul_le_mul_of_nonneg_right he2 (Real.exp_pos 1).le).trans_eq hE
    calc Real.exp 1 * (1 + ‖w‖/(k:ℝ))
        ≤ Real.exp 1 * (2 * (1 + ‖z‖/(k:ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
      _ = (2 * Real.exp 1) * (1 + ‖z‖/(k:ℝ)) := by ring
      _ ≤ Real.exp 3 * (1 + ‖z‖/(k:ℝ)) :=
          mul_le_mul_of_nonneg_right h2e (by positivity)
  calc ‖Delta w k ^ l‖ = ‖Delta w k‖^l := norm_pow _ _
    _ ≤ ((Real.exp 1 * (1 + ‖w‖ / (k:ℝ)))^k)^l :=
        pow_le_pow_left₀ (norm_nonneg _) (bwLocal279_norm_Delta_le_aux w k) l
    _ = (Real.exp 1 * (1 + ‖w‖ / (k:ℝ)))^(k*l) := by rw [pow_mul]
    _ ≤ (Real.exp 3 * (1 + ‖z‖ / (k:ℝ)))^(k*l) :=
        pow_le_pow_left₀ (by positivity) hbase (k * l)

/-- `Θ(z;k,l,m)` is the `m`-th Taylor coefficient at `z` of `Δ(·;k)^l`. -/
private lemma bwLocal279_Theta_eq_taylor_coeff (z : ℂ) (k l m : ℕ) :
    Theta z k l m
      = (Polynomial.taylor z ((deltaPoly k ^ l).map (algebraMap ℚ ℂ))).coeff m := by
  rw [Theta, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.hasseDeriv_map,
    Polynomial.taylor_coeff]

theorem norm_Theta_le (z : ℂ) (k l m : ℕ) :
    ‖Theta z k l m‖ ≤ (Real.exp 3 * (1 + ‖z‖ / (k : ℝ))) ^ (k * l) := by
  rw [bwLocal279_Theta_eq_taylor_coeff z k l m]
  refine bwLocal279_norm_taylor_coeff_le ((deltaPoly k ^ l).map (algebraMap ℚ ℂ)) m z _ ?_
  intro w hw
  have hw' : ‖w - z‖ = 1 := by
    have := Metric.mem_sphere.mp hw
    rwa [dist_eq_norm] at this
  have h1 : ((deltaPoly k ^ l).map (algebraMap ℚ ℂ)).eval w = Delta w k ^ l := by
    rw [Polynomial.map_pow, Polynomial.eval_pow, Delta, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
  rw [h1]
  exact bwLocal279_norm_Delta_pow_le_aux z w k l hw'

end Work.BW

end

/- SOURCE: Submission.Work.BW.norm_Delta_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open Polynomial

/-- `Δ(z;k) = (z+1)⋯(z+k)/k!` evaluated at a complex point `z`, written as an explicit product.
This is the form `deltaPoly` takes under `Polynomial.aeval`. -/
lemma Delta_eq_prod (z : ℂ) (k : ℕ) :
    Delta z k = ((k.factorial : ℂ))⁻¹ * ∏ i ∈ Finset.range k, (z + ((i : ℂ) + 1)) := by
  rw [Delta, deltaPoly]
  simp only [Polynomial.aeval_def, Polynomial.eval₂_smul]
  rw [show (algebraMap ℚ ℂ) ((k.factorial : ℚ))⁻¹ = ((k.factorial : ℂ))⁻¹ by simp]
  congr 1
  rw [Polynomial.eval₂_finsetProd]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp

/-- `Δ(z;k)` is bounded by `(e (1 + |z|/k))^k`. -/
theorem norm_Delta_le (z : ℂ) (k : ℕ) :
    ‖Delta z k‖ ≤ (Real.exp 1 * (1 + ‖z‖ / (k : ℝ))) ^ k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [Delta, deltaPoly]
  · have hprod : ∏ i ∈ Finset.range k, ‖z + ((i : ℂ) + 1)‖ ≤ (‖z‖ + (k : ℝ))^k := by
      calc ∏ i ∈ Finset.range k, ‖z + ((i : ℂ) + 1)‖
          ≤ ∏ i ∈ Finset.range k, (‖z‖ + (k : ℝ)) := by
            apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
            intro i hi
            have hik : (i : ℝ) + 1 ≤ (k : ℝ) := by
              have : i + 1 ≤ k := by
                have := Finset.mem_range.mp hi
                omega
              exact_mod_cast this
            calc ‖z + ((i : ℂ) + 1)‖ ≤ ‖z‖ + ‖(i : ℂ) + 1‖ := norm_add_le _ _
              _ ≤ ‖z‖ + (‖(i : ℂ)‖ + ‖(1 : ℂ)‖) := by gcongr; exact norm_add_le _ _
              _ = ‖z‖ + ((i : ℝ) + 1) := by simp
              _ ≤ ‖z‖ + (k : ℝ) := by linarith
        _ = (‖z‖ + (k : ℝ))^k := by rw [Finset.prod_const, Finset.card_range]
    have hstep : ((k.factorial : ℝ))⁻¹ * (‖z‖ + (k : ℝ))^k ≤
        (Real.exp 1 * (1 + ‖z‖ / (k : ℝ)))^k := by
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      -- the `k`-th term of the exponential series lower bounds `e^k` by `k^k/k!`
      have key : (k : ℝ)^k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) by positivity) (k + 1)
        have hterm : (k : ℝ)^k / (k.factorial : ℝ) ≤
            ∑ i ∈ Finset.range (k + 1), (k : ℝ)^i / ((i.factorial : ℕ) : ℝ) :=
          Finset.single_le_sum (s := Finset.range (k+1))
            (f := fun i : ℕ => (k : ℝ)^i / ((i.factorial : ℕ) : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
        linarith
      have hsplit : ‖z‖ + (k : ℝ) = (k : ℝ) * (1 + ‖z‖ / (k : ℝ)) := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ (ne_of_gt hkR)]; ring
      calc ((k.factorial : ℝ))⁻¹ * (‖z‖ + (k : ℝ))^k
          = ((k : ℝ)^k / (k.factorial : ℝ)) * (1 + ‖z‖ / (k : ℝ))^k := by
            rw [hsplit, mul_pow]; ring
        _ ≤ Real.exp (k : ℝ) * (1 + ‖z‖ / (k : ℝ))^k :=
            mul_le_mul_of_nonneg_right key (by positivity)
        _ = (Real.exp 1 * (1 + ‖z‖ / (k : ℝ)))^k := by
            rw [mul_pow, ← Real.exp_nat_mul]
            norm_num
    rw [Delta_eq_prod, norm_mul, norm_inv, norm_natCast, norm_prod]
    calc ((k.factorial : ℝ))⁻¹ * ∏ i ∈ Finset.range k, ‖z + ((i : ℂ) + 1)‖
        ≤ ((k.factorial : ℝ))⁻¹ * (‖z‖ + (k : ℝ))^k :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ (Real.exp 1 * (1 + ‖z‖ / (k : ℝ)))^k := hstep

end Work.BW

end

/- SOURCE: Submission.Work.BW.logHeight_monomial_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

open scoped BigOperators

/-- For `0 ≤ c`, the supremum of `c ^ m` over `m = 0, …, D` is `max 1 (c ^ D)`. -/
lemma iSup_pow_fin {c : ℝ} (hc : 0 ≤ c) (D : ℕ) :
    (⨆ m : Fin (D+1), c ^ (m:ℕ)) = max 1 (c^D) := by
  apply le_antisymm
  · apply ciSup_le
    intro m
    rcases le_total 1 c with h | h
    · calc c ^ (m:ℕ) ≤ c ^ D := pow_le_pow_right₀ h (Nat.le_of_lt_succ m.isLt)
        _ ≤ max 1 (c^D) := le_max_right _ _
    · calc c ^ (m:ℕ) ≤ 1 := pow_le_one₀ hc h
        _ ≤ max 1 (c^D) := le_max_left _ _
  · apply max_le
    · exact le_trans (le_of_eq (pow_zero c).symm)
        (le_ciSup (f := fun m : Fin (D+1) => c ^ (m:ℕ)) (Finite.bddAbove_range _) 0)
    · exact le_ciSup (f := fun m : Fin (D+1) => c ^ (m:ℕ)) (Finite.bddAbove_range _)
        ⟨D, Nat.lt_succ_self D⟩

section aux

variable {F : Type*} [Field F]

/-- The supremum of the absolute value `v` over the geometric progression `b ^ m`,
`m = 0, …, D`, equals `max (v (b ^ D)) 1`. -/
lemma iSup_abv_pow (v : AbsoluteValue F ℝ) (b : F) (D : ℕ) :
    (⨆ m : Fin (D+1), v (b ^ ((m:ℕ):ℤ))) = max (v (b^D)) 1 := by
  have h : (fun m : Fin (D+1) => v (b ^ ((m:ℕ):ℤ))) =
      (fun m : Fin (D+1) => (v b)^(m:ℕ)) := by
    funext m; rw [zpow_natCast, map_pow]
  rw [h]
  have hc : (0:ℝ) ≤ v b := v.nonneg b
  rw [iSup_pow_fin hc D, map_pow, max_comm]

/-- The multiplicative height of the tuple `(b ^ m)_{m=0}^D` equals `mulHeight₁ (b ^ D)`. -/
lemma mulHeight_fin_pow [Height.AdmissibleAbsValues F] (b : F) (D : ℕ) :
    Height.mulHeight (fun m : Fin (D+1) => b ^ ((m:ℕ):ℤ)) = Height.mulHeight₁ (b^D) := by
  have hy : (fun m : Fin (D + 1) => b ^ ((m:ℕ):ℤ)) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  have hfun : (fun v : AbsoluteValue F ℝ => ⨆ m : Fin (D+1), v (b^((m:ℕ):ℤ)))
            = (fun v => max (v (b^D)) 1) := by
    funext v; exact iSup_abv_pow v b D
  rw [Height.mulHeight_eq hy, Height.mulHeight₁_eq, hfun]
  congr 1
  apply finprod_congr
  intro v
  exact iSup_abv_pow v.val b D

/-- The logarithmic height of the tuple `(b ^ m)_{m=0}^D` equals `D · h(b)`. -/
lemma logHeight_fin_pow [Height.AdmissibleAbsValues F] (b : F) (D : ℕ) :
    Height.logHeight (fun m : Fin (D+1) => b ^ ((m:ℕ):ℤ))
      = (D:ℝ) * Height.logHeight₁ b := by
  rw [Height.logHeight_eq_log_mulHeight, mulHeight_fin_pow,
    ← Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_pow]

end aux

theorem logHeight_monomial_le {F : Type*} [Field F] [NumberField F] {r : ℕ} (a : Fin r → F)
    (s : ℤ) (D : Fin r → ℕ) :
    Height.logHeight (fun lm : (j : Fin r) → Fin (D j + 1) =>
        ∏ j, a j ^ (s * ((lm j : ℕ) : ℤ)))
      ≤ ∑ j, (|(s : ℝ)| * (D j : ℝ)) * Height.logHeight₁ (a j) := by
  have hy : ∀ j : Fin r, (fun m : Fin (D j + 1) => (a j ^ s) ^ ((m:ℕ):ℤ)) ≠ 0 := by
    intro j h
    have := congrFun h 0
    simp at this
  have hprod : Height.logHeight (fun lm : (j : Fin r) → Fin (D j + 1) =>
        ∏ j, a j ^ (s * ((lm j : ℕ) : ℤ)))
      = Height.logHeight (fun lm : (j : Fin r) → Fin (D j + 1) =>
        ∏ j, (a j ^ s) ^ ((lm j : ℕ) : ℤ)) := by
    congr 1
    funext lm
    apply Finset.prod_congr rfl
    intro j _
    rw [zpow_mul]
  rw [hprod, Height.logHeight_fun_prod_eq hy]
  apply Finset.sum_le_sum
  intro j _
  refine le_of_eq ?_
  rw [logHeight_fin_pow, Height.logHeight₁_zpow]
  have hs : ((s.natAbs : ℝ)) = |(s : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; norm_num
  rw [hs]; ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.gamInt_abs_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Elementary arithmetic step of the `γ`-bound: from `x·H ≤ 2^v σ`, `λ ≤ D/(r d σ)`,
`1 ≤ d·H` (i.e. `H ≥ 1/d`), `0 < d`, `0 < σ`, `0 ≤ D`, conclude `x·λ ≤ 2^v D / r`.
This is BH's row bound `∑ᵢ |L j i| h'(αᵢ) ≤ 2^v σ_j` combined with `λᵢ ≤ Dᵢ ≤ D/(r d σᵢ)`. -/
private lemma bwLocal282_gam_arith {r d : ℝ} {v : ℕ} (x H σ l D : ℝ)
    (hr : 0 < r) (hd : 0 < d) (hH : 1 ≤ d * H) (hσ : 0 < σ) (hD : 0 ≤ D)
    (hl : 0 ≤ l) (h1 : x * H ≤ (2:ℝ)^v * σ) (h2 : l ≤ D / (r * d * σ)) :
    x * l ≤ (2:ℝ)^v * D / r := by
  have hHpos : 0 < H := by nlinarith
  have hx' : x ≤ (2:ℝ)^v * σ / H := by
    rw [le_div_iff₀ hHpos]; exact h1
  have hstep : x * l ≤ ((2:ℝ)^v * σ / H) * (D / (r * d * σ)) :=
    mul_le_mul hx' h2 hl (by positivity)
  have heq : ((2:ℝ)^v * σ / H) * (D / (r * d * σ)) = (2:ℝ)^v * D / (H * r * d) := by
    field_simp
  rw [heq] at hstep
  refine le_trans hstep ?_
  apply div_le_div_of_nonneg_left (by positivity) hr
  nlinarith [hH, hr, mul_le_mul_of_nonneg_left hH (le_of_lt hr)]

/-- `|bᵢ| ≤ e^{h'(L)}` for every coefficient of a primitive vector, from `hL b d = max(log max|bᵢ|, 1/d)`. -/
private lemma bwLocal282_abs_b_le_exp_hL {n : ℕ} (b : Fin n → ℤ) (d : ℕ) (i : Fin n) :
    |(b i : ℝ)| ≤ Real.exp (hL b d) := by
  set s := Finset.univ.sup (fun i => (b i).natAbs) with hs
  have h1 : (b i).natAbs ≤ s := by
    rw [hs]; exact Finset.le_sup (f := fun i => (b i).natAbs) (Finset.mem_univ i)
  have hcast : |(b i : ℝ)| = ((b i).natAbs : ℝ) :=
    ((Nat.cast_natAbs (α := ℝ) (b i)).trans Int.cast_abs).symm
  have hlog : Real.log (s : ℝ) ≤ hL b d := by
    rw [hL, ← hs]; exact le_max_left _ _
  rcases Nat.eq_zero_or_pos s with hs0 | hspos
  · have : (b i).natAbs = 0 := Nat.eq_zero_of_le_zero (hs0 ▸ h1)
    rw [hcast, this, Nat.cast_zero]
    exact Real.exp_nonneg _
  · have hsposR : (0:ℝ) < s := by exact_mod_cast hspos
    rw [hcast]
    calc ((b i).natAbs : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
      _ = Real.exp (Real.log (s:ℝ)) := (Real.exp_log hsposR).symm
      _ ≤ Real.exp (hL b d) := Real.exp_le_exp.mpr hlog

/-- Bound on `γ_m = ∑ᵢ (b_k L_{i,ιm} − b_{ιm} L_{i,k}) · λᵢ` for `λᵢ ≤ Dᵢ = pDj r d σ i`:
`|γ| ≤ 2 e^{h'(L)} 2^v · D`. -/
theorem gamInt_abs_le {K : Type*} [Field K] [NumberField K] {n r : ℕ}
    (φ : K →+* ℂ) (α : Fin n → K) (b : Fin n → ℤ) (k : Fin n) (v : ℕ) (c : ℝ)
    (L : Fin r → Fin n → ℤ) (α' : Fin r → K) (σ : Fin r → ℝ)
    (hBH : BH φ α b v c r L α' σ) (ι : Fin (r - 1) → Fin n) (m : Fin (r - 1))
    (lm : (j : Fin r) → Fin (pDj r (Module.finrank ℚ K) σ j + 1)) :
    |((gamInt b k L (ι m) (fun i => (lm i : ℕ)) : ℤ) : ℝ)|
      ≤ 2 * Real.exp (hL b (Module.finrank ℚ K)) * (2 : ℝ) ^ v
          * pD r (Module.finrank ℚ K) σ := by
  obtain ⟨-, -, -, -, hσpos, -, hσrow, -⟩ := hBH
  set D := pD r (Module.finrank ℚ K) σ with hDdef
  have hdpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have h := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast h
  have hr2 : 2 ≤ r := by have := m.isLt; omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hDnn : 0 ≤ D := by
    rw [hDdef, pD]
    have hlog : 0 ≤ Real.log (2 * (r : ℝ) * (Module.finrank ℚ K : ℝ)) := by
      apply Real.log_nonneg
      have h1 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      have h2 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
        have h := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast h
      nlinarith
    have hprod : 0 ≤ ∏ j, σ j := Finset.prod_nonneg (fun j _ => le_of_lt (hσpos j))
    have h2r : (0:ℝ) ≤ (r:ℝ) := by positivity
    have h32 : (0:ℝ) ≤ 32 * (Module.finrank ℚ K : ℝ) := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg h2r _))
      (pow_nonneg h32 _)) hlog) hprod
  have hHpos : ∀ c : Fin n, 0 < BakerWustholz.modifiedHeight φ (α c) := by
    intro c
    have h1 : 1 / (Module.finrank ℚ K : ℝ) ≤ BakerWustholz.modifiedHeight φ (α c) := by
      simp only [BakerWustholz.modifiedHeight]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : 0 < 1 / (Module.finrank ℚ K : ℝ) := one_div_pos.mpr hdpos
    linarith
  have hHge : ∀ c : Fin n, (1:ℝ) ≤ (Module.finrank ℚ K : ℝ) * BakerWustholz.modifiedHeight φ (α c) := by
    intro c
    have h1 : 1 / (Module.finrank ℚ K : ℝ) ≤ BakerWustholz.modifiedHeight φ (α c) := by
      simp only [BakerWustholz.modifiedHeight]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 := (div_le_iff₀ hdpos).mp h1
    simpa [mul_comm] using h2
  have hrow : ∀ (i : Fin r) (cc : Fin n),
      |(L i cc : ℝ)| * BakerWustholz.modifiedHeight φ (α cc) ≤ (2:ℝ)^v * σ i := by
    intro i cc
    refine le_trans (Finset.single_le_sum
      (f := fun cc => |(L i cc : ℝ)| * BakerWustholz.modifiedHeight φ (α cc))
      (fun cc _ => mul_nonneg (abs_nonneg _) (le_of_lt (hHpos cc))) (Finset.mem_univ cc)) ?_
    simpa using hσrow i
  have hfloor : ∀ i : Fin r, ((lm i : ℕ) : ℝ)
      ≤ D / (r * (Module.finrank ℚ K : ℝ) * σ i) := by
    intro i
    have hle : (lm i : ℕ) ≤ pDj r (Module.finrank ℚ K) σ i := by
      have := (lm i).isLt; omega
    have hcast : ((lm i : ℕ) : ℝ) ≤ ((pDj r (Module.finrank ℚ K) σ i : ℕ) : ℝ) := by
      exact_mod_cast hle
    refine le_trans hcast ?_
    rw [pDj, ← hDdef]
    apply Nat.floor_le
    exact div_nonneg hDnn (mul_nonneg (mul_nonneg (le_of_lt hrpos) (le_of_lt hdpos)) (le_of_lt (hσpos i)))
  have hperC : ∀ (i : Fin r) (cc : Fin n),
      |(L i cc : ℝ)| * ((lm i : ℕ) : ℝ) ≤ (2:ℝ)^v * D / r := by
    intro i cc
    exact bwLocal282_gam_arith (x := |(L i cc : ℝ)|) (H := BakerWustholz.modifiedHeight φ (α cc))
      (σ := σ i) (l := ((lm i : ℕ) : ℝ)) (D := D) hrpos hdpos (hHge cc) (hσpos i) hDnn
      (Nat.cast_nonneg _) (hrow i cc) (hfloor i)
  have htri : |((gamInt b k L (ι m) (fun i => (lm i : ℕ)) : ℤ) : ℝ)|
      ≤ ∑ i : Fin r, (|(b k : ℝ)| * |(L i (ι m) : ℝ)| + |(b (ι m) : ℝ)| * |(L i k : ℝ)|) * ((lm i : ℕ) : ℝ) := by
    rw [show ((gamInt b k L (ι m) (fun i => (lm i : ℕ)) : ℤ) : ℝ)
        = ∑ i : Fin r, ((derVec b k L (ι m) i : ℤ) : ℝ) * ((lm i : ℕ) : ℝ) by
          simp only [gamInt, Int.cast_sum, Int.cast_mul, Int.cast_natCast]]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hA : |((derVec b k L (ι m) i : ℤ) : ℝ)|
        ≤ |(b k : ℝ)| * |(L i (ι m) : ℝ)| + |(b (ι m) : ℝ)| * |(L i k : ℝ)| := by
      have hcast : ((derVec b k L (ι m) i : ℤ) : ℝ)
          = (b k : ℝ) * (L i (ι m) : ℝ) - (b (ι m) : ℝ) * (L i k : ℝ) := by
        simp only [derVec, Int.cast_sub, Int.cast_mul]
      rw [hcast]
      calc |(b k : ℝ) * (L i (ι m) : ℝ) - (b (ι m) : ℝ) * (L i k : ℝ)|
          ≤ |(b k : ℝ) * (L i (ι m) : ℝ)| + |(b (ι m) : ℝ) * (L i k : ℝ)| := abs_sub _ _
        _ = |(b k : ℝ)| * |(L i (ι m) : ℝ)| + |(b (ι m) : ℝ)| * |(L i k : ℝ)| := by rw [abs_mul, abs_mul]
    calc |((derVec b k L (ι m) i : ℤ) : ℝ) * ((lm i : ℕ) : ℝ)|
        = |((derVec b k L (ι m) i : ℤ) : ℝ)| * ((lm i : ℕ) : ℝ) := by
          have hlem : |((lm i : ℕ) : ℝ)| = ((lm i : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg (lm i))
          rw [abs_mul, hlem]
      _ ≤ (|(b k : ℝ)| * |(L i (ι m) : ℝ)| + |(b (ι m) : ℝ)| * |(L i k : ℝ)|) * ((lm i : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
  have hsum : ∑ i : Fin r, (|(b k : ℝ)| * |(L i (ι m) : ℝ)| + |(b (ι m) : ℝ)| * |(L i k : ℝ)|) * ((lm i : ℕ) : ℝ)
      ≤ 2 * Real.exp (hL b (Module.finrank ℚ K)) * (2:ℝ)^v * D := by
    have hbnd : ∀ i : Fin r,
        (|(b k : ℝ)| * |(L i (ι m) : ℝ)| + |(b (ι m) : ℝ)| * |(L i k : ℝ)|) * ((lm i : ℕ) : ℝ)
        ≤ (|(b k : ℝ)| + |(b (ι m) : ℝ)|) * ((2:ℝ)^v * D / r) := by
      intro i
      have h1 := hperC i (ι m)
      have h2 := hperC i k
      calc (|(b k : ℝ)| * |(L i (ι m) : ℝ)| + |(b (ι m) : ℝ)| * |(L i k : ℝ)|) * ((lm i : ℕ) : ℝ)
          = |(b k : ℝ)| * (|(L i (ι m) : ℝ)| * ((lm i : ℕ) : ℝ))
            + |(b (ι m) : ℝ)| * (|(L i k : ℝ)| * ((lm i : ℕ) : ℝ)) := by ring
        _ ≤ |(b k : ℝ)| * ((2:ℝ)^v * D / r) + |(b (ι m) : ℝ)| * ((2:ℝ)^v * D / r) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = (|(b k : ℝ)| + |(b (ι m) : ℝ)|) * ((2:ℝ)^v * D / r) := by ring
    calc ∑ i : Fin r, (|(b k : ℝ)| * |(L i (ι m) : ℝ)| + |(b (ι m) : ℝ)| * |(L i k : ℝ)|) * ((lm i : ℕ) : ℝ)
        ≤ ∑ i : Fin r, (|(b k : ℝ)| + |(b (ι m) : ℝ)|) * ((2:ℝ)^v * D / r) :=
          Finset.sum_le_sum (fun i _ => hbnd i)
      _ = (r : ℝ) * ((|(b k : ℝ)| + |(b (ι m) : ℝ)|) * ((2:ℝ)^v * D / r)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (|(b k : ℝ)| + |(b (ι m) : ℝ)|) * ((2:ℝ)^v * D) := by field_simp
      _ ≤ 2 * Real.exp (hL b (Module.finrank ℚ K)) * (2:ℝ)^v * D := by
          have hb1 := bwLocal282_abs_b_le_exp_hL b (Module.finrank ℚ K) k
          have hb2 := bwLocal282_abs_b_le_exp_hL b (Module.finrank ℚ K) (ι m)
          have hAB : |(b k : ℝ)| + |(b (ι m) : ℝ)| ≤ 2 * Real.exp (hL b (Module.finrank ℚ K)) := by linarith
          have h2vD : 0 ≤ (2:ℝ)^v * D := mul_nonneg (by positivity) hDnn
          calc (|(b k : ℝ)| + |(b (ι m) : ℝ)|) * ((2:ℝ)^v * D)
              ≤ (2 * Real.exp (hL b (Module.finrank ℚ K))) * ((2:ℝ)^v * D) :=
                mul_le_mul_of_nonneg_right hAB h2vD
            _ = 2 * Real.exp (hL b (Module.finrank ℚ K)) * (2:ℝ)^v * D := by ring
  exact le_trans htri hsum

end Work.BW

end

/- SOURCE: Submission.Work.BW.pD0_succ_mul_log_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-! Numeric bound for the `Θ`-term of BW §13:
`(D₀+1)·(3+log(2+16rd)) ≤ 0.2137·T`, `D₀ = pD0 r d σ`, `T = 11.75 r D`, `σ_j ≥ 1/d`.

Write `L = log(2rd)`, `V = r^{r+1}(32d)^{r+1}·∏σ`.  Then `r·D = 2·L·V` exactly (this is the
`D₀`-denominator: `D₀ = ⌊rD/(2L)⌋₊ ≤ V`), while
`3 + log(2+16rd) ≤ L + 5.15` and `V ≥ 2^18 = 262144`.  The two `nlinarith`-checked numeric
ingredients `V ≥ 262144`, `L ≥ 1.386` then give `(V+1)(L+5.15) ≤ 0.2137·11.75·2LV`. -/

/-- Pure arithmetic tail: with `V ≥ 262144` and `L ≥ 1.386`,
`(V+1)(L+5.15) ≤ 0.2137·11.75·(2LV)`. -/
private lemma bwLocal283_key_arith {V L : ℝ} (hV : 262144 ≤ V) (hL : 1.386 ≤ L) :
    (V + 1) * (L + 5.15) ≤ 0.2137 * (11.75 * (2 * L * V)) := by
  nlinarith [hV, hL]

/-- `V = r^{r+1}(32d)^{r+1}∏σ ≥ 2^18` when `r ≥ 2`, `d ≥ 1`, `d σ_j ≥ 1`. -/
private lemma bwLocal283_V_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 ≤ (d : ℝ) * σ j) :
    (262144:ℝ) ≤ (r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hdpos : (0:ℝ) < (d:ℝ) := by linarith
  have hW : (1:ℝ) ≤ (d:ℝ)^r * ∏ j, σ j := by
    have hdr : (d:ℝ)^r = ∏ j : Fin r, (d:ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hdr, ← Finset.prod_mul_distrib]
    have h := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin r => (1:ℝ))
      (g := fun j => (d:ℝ)*σ j) (fun _ _ => by norm_num) (fun j _ => hσ j)
    simpa using h
  have hA : (8:ℝ) ≤ (r:ℝ)^(r+1) := by
    calc (8:ℝ) = (2:ℝ)^3 := by norm_num
      _ ≤ (2:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (r:ℝ)^(r+1) := pow_le_pow_left₀ (by norm_num) hr2 (r+1)
  have hB : (32768:ℝ) ≤ (32:ℝ)^(r+1) := by
    calc (32768:ℝ) = (32:ℝ)^3 := by norm_num
      _ ≤ (32:ℝ)^(r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hD : (1:ℝ) ≤ (d:ℝ) := hd1
  have hVform : (r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j
      = (r:ℝ)^(r+1) * (32:ℝ)^(r+1) * ((d:ℝ)^r * ∏ j, σ j) * (d:ℝ) := by
    rw [mul_pow, pow_succ (d:ℝ) r]
    ring
  have hstep1 : (8:ℝ) * 32768 ≤ (r:ℝ)^(r+1) * (32:ℝ)^(r+1) :=
    mul_le_mul hA hB (by norm_num) (by positivity)
  have hstep2 : ((8:ℝ) * 32768) * 1
      ≤ ((r:ℝ)^(r+1) * (32:ℝ)^(r+1)) * ((d:ℝ)^r * ∏ j, σ j) :=
    mul_le_mul hstep1 hW (by norm_num) (by positivity)
  have hstep3 : (((8:ℝ) * 32768) * 1) * 1
      ≤ (((r:ℝ)^(r+1) * (32:ℝ)^(r+1)) * ((d:ℝ)^r * ∏ j, σ j)) * (d:ℝ) :=
    mul_le_mul hstep2 hD (by norm_num) (by positivity)
  rw [hVform]
  norm_num at hstep3
  exact hstep3

/-- `log(2rd) ≥ 1.386` for `r ≥ 2`, `d ≥ 1`. -/
private lemma bwLocal283_L_ge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    (1.386:ℝ) ≤ Real.log (2 * (r:ℝ) * (d:ℝ)) := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hx4 : (4:ℝ) ≤ 2 * (r:ℝ) * (d:ℝ) := by nlinarith
  calc (1.386:ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log (4:ℝ) := by rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    _ ≤ Real.log (2 * (r:ℝ) * (d:ℝ)) := Real.log_le_log (by norm_num) hx4

/-- `3 + log(2+16rd) ≤ log(2rd) + 5.15` for `r ≥ 2`, `d ≥ 1`. -/
private lemma bwLocal283_log_upper {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) :
    3 + Real.log (2 + 16 * (r:ℝ) * (d:ℝ)) ≤ Real.log (2 * (r:ℝ) * (d:ℝ)) + 5.15 := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hx4 : (4:ℝ) ≤ 2 * (r:ℝ) * (d:ℝ) := by nlinarith
  have hxpos : (0:ℝ) < 2 * (r:ℝ) * (d:ℝ) := by linarith
  have h1 : (2:ℝ) + 16 * (r:ℝ) * (d:ℝ)
      = (2 * (r:ℝ) * (d:ℝ)) * (8 + 2 / (2 * (r:ℝ) * (d:ℝ))) := by
    field_simp
    ring
  have h2 : (8:ℝ) + 2 / (2 * (r:ℝ) * (d:ℝ))
      = 8 * (1 + 1 / (4 * (2 * (r:ℝ) * (d:ℝ)))) := by
    field_simp
    ring
  have hlog : Real.log (2 + 16 * (r:ℝ) * (d:ℝ))
      = Real.log (2 * (r:ℝ) * (d:ℝ))
        + (3 * Real.log 2 + Real.log (1 + 1/(4 * (2*(r:ℝ)*(d:ℝ))))) := by
    rw [h1]
    rw [Real.log_mul hxpos.ne' (by positivity : (8 + 2/(2*(r:ℝ)*(d:ℝ))) ≠ 0)]
    rw [h2]
    rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0)
      (by positivity : (1 + 1/(4*(2*(r:ℝ)*(d:ℝ)))) ≠ 0)]
    rw [show Real.log (8:ℝ) = 3 * Real.log 2 by
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num]
  rw [hlog]
  have h4 : Real.log (1 + 1/(4 * (2*(r:ℝ)*(d:ℝ)))) ≤ 1/(4 * (2*(r:ℝ)*(d:ℝ))) := by
    have := Real.log_le_sub_one_of_pos
      (show (0:ℝ) < 1 + 1/(4 * (2*(r:ℝ)*(d:ℝ))) by positivity)
    linarith
  have h5 : 1/(4 * (2*(r:ℝ)*(d:ℝ))) ≤ 1/16 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h6 := Real.log_two_lt_d9
  linarith

/-- `r·D = 2·log(2rd)·V` with `V = r^{r+1}(32d)^{r+1}∏σ` (the numerator of the `D₀`-floor). -/
private lemma bwLocal283_pD_shift {r d : ℕ} (σ : Fin r → ℝ) :
    (r:ℝ) * pD r d σ
      = 2 * Real.log (2*(r:ℝ)*(d:ℝ))
        * ((r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j) := by
  simp only [pD]
  rw [pow_succ]
  ring

/-- `D₀ = ⌊rD/(2 log(2rd))⌋₊ ≤ V`. -/
private lemma bwLocal283_pD0_le_V {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 ≤ (d : ℝ) * σ j) :
    (pD0 r d σ : ℝ) ≤ (r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j := by
  have hr2 : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hrpos : (0:ℝ) < (r:ℝ) := by linarith
  have hdpos : (0:ℝ) < (d:ℝ) := by linarith
  have hLpos : (0:ℝ) < Real.log (2*(r:ℝ)*(d:ℝ)) := by
    apply Real.log_pos
    nlinarith
  have hσpos : ∀ j, 0 < σ j := fun j =>
    pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (hσ j)) (le_of_lt hdpos)
  have hprodn : 0 < ∏ j, σ j := Finset.prod_pos (fun j _ => hσpos j)
  have hpDpos : 0 < pD r d σ := by
    simp only [pD]
    positivity
  have hx : (0:ℝ) ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2 * (r:ℝ) * (d:ℝ))) := by
    apply div_nonneg (mul_nonneg (le_of_lt hrpos) (le_of_lt hpDpos))
    positivity
  have hfl : (⌊(r:ℝ) * pD r d σ / (2 * Real.log (2 * (r:ℝ) * (d:ℝ)))⌋₊ : ℝ)
      ≤ (r:ℝ) * pD r d σ / (2 * Real.log (2 * (r:ℝ) * (d:ℝ))) := Nat.floor_le hx
  have hrewrite : (r:ℝ) * pD r d σ / (2 * Real.log (2 * (r:ℝ) * (d:ℝ)))
      = (r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j := by
    rw [bwLocal283_pD_shift σ]
    field_simp
  change (⌊(r:ℝ) * pD r d σ / (2 * Real.log (2 * (r:ℝ) * (d:ℝ)))⌋₊ : ℝ)
      ≤ (r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j
  linarith [hfl, hrewrite]

/-- Numeric bound for the `Θ`-term: `(D₀+1)·(3+log(2+16rd)) ≤ 0.2137·T` with
`D₀ = pD0 r d σ`, `T = 11.75 r D`, under `σ_j ≥ 1/d`. -/
theorem pD0_succ_mul_log_le {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d) (σ : Fin r → ℝ)
    (hσ : ∀ j, 1 ≤ (d : ℝ) * σ j) :
    ((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16 * (r : ℝ) * (d : ℝ)))
      ≤ 0.2137 * (11.75 * (r : ℝ) * pD r d σ) := by
  have hV := bwLocal283_V_ge hr hd σ hσ
  have hL := bwLocal283_L_ge hr hd
  have hlog := bwLocal283_log_upper hr hd
  have hpD := bwLocal283_pD_shift (r := r) (d := d) σ
  have hD0 := bwLocal283_pD0_le_V hr hd σ hσ
  have hc : (0:ℝ) ≤ 3 + Real.log (2 + 16 * (r:ℝ) * (d:ℝ)) := by
    have h1 : (0:ℝ) ≤ Real.log (2 + 16 * (r:ℝ) * (d:ℝ)) := by
      apply Real.log_nonneg
      have hr1 : (1:ℝ) ≤ (r:ℝ) := by
        have : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
        linarith
      have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      nlinarith
    linarith
  have step1 : ((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16 * (r:ℝ) * (d:ℝ)))
      ≤ ((r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j + 1)
          * (Real.log (2 * (r:ℝ) * (d:ℝ)) + 5.15) :=
    mul_le_mul (by linarith [hD0]) hlog hc (by linarith [hV])
  calc ((pD0 r d σ : ℝ) + 1) * (3 + Real.log (2 + 16 * (r:ℝ) * (d:ℝ)))
      ≤ ((r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j + 1)
          * (Real.log (2 * (r:ℝ) * (d:ℝ)) + 5.15) := step1
    _ ≤ 0.2137 * (11.75 * (2 * Real.log (2 * (r:ℝ) * (d:ℝ))
          * ((r:ℝ)^(r+1) * (32*(d:ℝ))^(r+1) * ∏ j, σ j))) := bwLocal283_key_arith hV hL
    _ = 0.2137 * (11.75 * (r:ℝ) * pD r d σ) := by
        rw [hpD.symm]
        ring

end Work.BW

end

/- SOURCE: Submission.Work.BW.mul_log_one_add_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- Key calculus inequality: for `x ≥ 0` and `L ≥ 1`,
`log (1 + x) + (1 - L) ≤ x * exp (1 - L)`.
It is the tangent-line bound `log z ≤ z - 1` applied at `z = (1+x)·e^{1-L}`,
combined with `e^{1-L} ≤ 1`. -/
lemma log_one_add_add_sub_le {x L : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L) :
    Real.log (1 + x) + (1 - L) ≤ x * Real.exp (1 - L) := by
  have hy : (1 : ℝ) - L ≤ 0 := by linarith
  have h1x : 0 < 1 + x := by linarith
  have hpos : 0 < Real.exp (1 - L) := Real.exp_pos _
  have h := Real.log_le_sub_one_of_pos (mul_pos h1x hpos)
  rw [Real.log_mul (ne_of_gt h1x) (ne_of_gt hpos), Real.log_exp] at h
  have hexp : Real.exp (1 - L) ≤ 1 := Real.exp_le_one_iff.mpr hy
  calc Real.log (1 + x) + (1 - L) ≤ (1 + x) * Real.exp (1 - L) - 1 := h
    _ = x * Real.exp (1 - L) + (Real.exp (1 - L) - 1) := by ring
    _ ≤ x * Real.exp (1 - L) := by linarith

/-- `t ↦ t(1 + log(1+G/t)) - tL` is bounded by `G e^{1-L}` for `L ≥ 1`. -/
theorem mul_log_one_add_le {G L t : ℝ} (hG : 0 ≤ G) (hL : 1 ≤ L) (ht : 0 ≤ t) :
    t * (1 + Real.log (1 + G / t)) ≤ t * L + G * Real.exp (1 - L) := by
  rcases eq_or_lt_of_le ht with h | ht'
  · subst h
    simp
    exact mul_nonneg hG (Real.exp_pos _).le
  · have hx : 0 ≤ G / t := div_nonneg hG ht
    have hkey := log_one_add_add_sub_le hx hL
    have htpos : 0 < t := ht'
    have hmul : t * (Real.log (1 + G / t) + (1 - L)) ≤ t * (G / t * Real.exp (1 - L)) :=
      mul_le_mul_of_nonneg_left hkey ht
    have hcancel : t * (G / t) = G := mul_div_cancel₀ G (ne_of_gt htpos)
    have hmul' : t * (Real.log (1 + G / t) + (1 - L)) ≤ G * Real.exp (1 - L) := by
      calc t * (Real.log (1 + G / t) + (1 - L)) ≤ t * (G / t * Real.exp (1 - L)) := hmul
        _ = (t * (G / t)) * Real.exp (1 - L) := by ring
        _ = G * Real.exp (1 - L) := by rw [hcancel]
    nlinarith [hmul']

end Work.BW

end

/- SOURCE: Submission.Work.BW.exp_ratio_le -/
section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Work.BW

/-- `2 e^{h+2}(r-1)/4^h ≤ 1.175 h r` for `h ≥ 19`, `r ≥ 2`. -/
theorem exp_ratio_le {h r : ℕ} (hh : 19 ≤ h) (hr : 2 ≤ r) :
    2 * Real.exp ((h : ℝ) + 2) * ((r : ℝ) - 1) / (4 : ℝ) ^ h
      ≤ 1.175 * (h : ℝ) * (r : ℝ) := by
  have hr0 : (0:ℝ) < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hh19 : (19:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh
  have h4pos : (0:ℝ) < (4:ℝ)^h := by positivity
  have hr1nn : (0:ℝ) ≤ (r:ℝ) - 1 := by linarith
  have hexp : Real.exp ((h:ℝ) + 2) ≤ (3:ℝ)^(h+2) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : Real.exp 2 < 9 := by
      rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1, h1]
    have hp : Real.exp (h:ℝ) = (Real.exp 1)^h := by
      rw [show (h:ℝ) = (h:ℝ) * 1 by ring]
      exact Real.exp_nat_mul 1 h
    rw [Real.exp_add, hp]
    calc (Real.exp 1)^h * Real.exp 2 ≤ (3:ℝ)^h * 9 := by gcongr
      _ = (3:ℝ)^(h+2) := by rw [pow_add]; norm_num
  have key : 2 * (3:ℝ)^(h+2) ≤ 18 * (4:ℝ)^h := by
    have h34 : (3:ℝ)^h ≤ (4:ℝ)^h := by gcongr; norm_num
    have e1 : 2 * (3:ℝ)^(h+2) = 18 * (3:ℝ)^h := by rw [pow_add]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left h34 (by norm_num)
  have hstep2 : 2 * (3:ℝ)^(h+2) * ((r:ℝ)) / (4:ℝ)^h ≤ 18 * (r:ℝ) := by
    rw [div_le_iff₀ h4pos]
    have hmul := mul_le_mul_of_nonneg_right key (le_of_lt hr0)
    calc 2 * (3:ℝ)^(h+2) * (r:ℝ) = (2 * (3:ℝ)^(h+2)) * (r:ℝ) := rfl
      _ ≤ (18 * (4:ℝ)^h) * (r:ℝ) := hmul
      _ = 18 * (r:ℝ) * (4:ℝ)^h := by ring
  have hfin : 18 * (r:ℝ) ≤ 1.175 * (h:ℝ) * (r:ℝ) := by
    have hh' : (18:ℝ) ≤ 1.175 * (h:ℝ) := by nlinarith
    exact mul_le_mul_of_nonneg_right hh' (le_of_lt hr0)
  calc 2 * Real.exp ((h:ℝ)+2) * ((r:ℝ)-1) / (4:ℝ)^h
      ≤ 2 * (3:ℝ)^(h+2) * ((r:ℝ)-1) / (4:ℝ)^h := by
        apply div_le_div_of_nonneg_right _ (le_of_lt h4pos)
        exact mul_le_mul_of_nonneg_right (by linarith [hexp]) hr1nn
    _ ≤ 2 * (3:ℝ)^(h+2) * (r:ℝ) / (4:ℝ)^h := by
        apply div_le_div_of_nonneg_right _ (le_of_lt h4pos)
        exact mul_le_mul_of_nonneg_left (by linarith : (r:ℝ)-1 ≤ (r:ℝ)) (by positivity)
    _ ≤ 18 * (r:ℝ) := hstep2
    _ ≤ 1.175 * (h:ℝ) * (r:ℝ) := hfin

end Work.BW

end
