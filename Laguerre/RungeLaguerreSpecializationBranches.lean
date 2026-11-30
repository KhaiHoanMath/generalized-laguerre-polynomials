import Laguerre.RungeLaguerreSpecializationBasic

/-!
# All conjugate branches of a primitive fixed-field equation

For a finite Galois extension and a subgroup `U`, a primitive generator
of the actual fixed field has one distinct conjugate for each coset in
`G/U`. Its monic minimal equation is the product of the corresponding
linear factors. Mapping this identity through a field embedding gives a
complete finite branch factorization, including through the Laurent
embedding of the generic Laguerre splitting field.
-/

noncomputable section

namespace Laguerre

open Polynomial MulAction
open scoped Classical

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
  (U : Subgroup Gal(L / K)) (a : IntermediateField.fixedField U)

/-- The conjugate attached to the actual left coset `gU` is `g(a)`. -/
def fixedFieldConjugate : Gal(L / K) ⧸ U → L :=
  Quotient.lift (fun g : Gal(L / K) ↦ g • (a : L)) (by
    intro g h hgh
    have hmem : g⁻¹ * h ∈ U := QuotientGroup.leftRel_apply.mp hgh
    have hfix : (g⁻¹ * h) • (a : L) = a := a.property ⟨g⁻¹ * h, hmem⟩
    calc
      g • (a : L) = g • ((g⁻¹ * h) • (a : L)) := congrArg (g • ·) hfix.symm
      _ = h • (a : L) := by rw [smul_smul, mul_inv_cancel_left])

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp] theorem fixedFieldConjugate_mk (g : Gal(L / K)) :
    fixedFieldConjugate K L U a (QuotientGroup.mk g) = g (a : L) := rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The coset indexing intertwines the group action and the actual
action on conjugate values. -/
theorem fixedFieldConjugate_smul (g : Gal(L / K)) (q : Gal(L / K) ⧸ U) :
    fixedFieldConjugate K L U a (g • q) = g (fixedFieldConjugate K L U a q) := by
  refine Quotient.inductionOn q ?_
  intro h
  exact mul_smul g h (a : L)

/-- Primitive generation identifies the element stabilizer with the
subgroup defining its actual fixed field. -/
theorem fixedField_primitive_stabilizer
    (hgen : IntermediateField.adjoin K {a} = ⊤) :
    stabilizer Gal(L / K) (a : L) = U := by
  have hgen' : Algebra.adjoin K ({a} : Set (IntermediateField.fixedField U)) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, hgen]
    rfl
  ext g
  constructor
  · intro hg
    have he : g.toAlgHom.comp (IntermediateField.fixedField U).val =
        (IntermediateField.fixedField U).val := by
      apply AlgHom.ext_of_adjoin_eq_top hgen'
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact hg
    have hfix : g ∈ (IntermediateField.fixedField U).fixingSubgroup := by
      intro z
      exact AlgHom.congr_fun he z
    rwa [IntermediateField.fixingSubgroup_fixedField] at hfix
  · intro hg
    exact a.property ⟨g, hg⟩

/-- Cosets give distinct conjugates of a primitive fixed-field
generator. -/
theorem fixedFieldConjugate_injective
    (hgen : IntermediateField.adjoin K {a} = ⊤) :
    Function.Injective (fixedFieldConjugate K L U a) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro g h hgh
  apply Quotient.sound
  apply QuotientGroup.leftRel_apply.mpr
  rw [← fixedField_primitive_stabilizer K L U a hgen]
  change (g⁻¹ * h) • (a : L) = a
  change g • (a : L) = h • (a : L) at hgh
  rw [mul_smul, ← hgh, inv_smul_smul]

omit [FiniteDimensional K L] in
/-- Every coset conjugate is an actual root of the generator's minimal
polynomial in the generic Galois field. -/
theorem fixedFieldConjugate_mem_rootSet (q : Gal(L / K) ⧸ U) :
    fixedFieldConjugate K L U a q ∈ (minpoly K a).rootSet L := by
  refine Quotient.inductionOn q ?_
  intro g
  apply Polynomial.mem_rootSet.mpr
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), ?_⟩
  exact minpoly.aeval_algHom K (g.toAlgHom.comp (IntermediateField.fixedField U).val) a

/-- Coset conjugates as actual roots, before invoking primitivity. -/
def fixedFieldConjugateRoot (q : Gal(L / K) ⧸ U) : (minpoly K a).rootSet L :=
  ⟨fixedFieldConjugate K L U a q, fixedFieldConjugate_mem_rootSet K L U a q⟩

omit [FiniteDimensional K L] in
/-- Normality gives every root as one of the coset conjugates. -/
theorem fixedFieldConjugateRoot_surjective :
    Function.Surjective (fixedFieldConjugateRoot K L U a) := by
  intro x
  have he : minpoly K (x : L) = minpoly K a :=
    (minpoly.eq_of_irreducible_of_monic
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral a))
      (Polynomial.mem_rootSet.mp x.property).2
      (minpoly.monic (Algebra.IsIntegral.isIntegral a))).symm
  have ha : minpoly K (a : L) = minpoly K a :=
    minpoly.algHom_eq (IntermediateField.fixedField U).val Subtype.val_injective a
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := L)).mp
    (he.trans ha.symm)
  exact ⟨QuotientGroup.mk g, Subtype.ext hg⟩

/-- The complete root set is indexed without repetition by the
generic-group cosets. -/
def fixedFieldCosetsEquivRoots (hgen : IntermediateField.adjoin K {a} = ⊤) :
    Gal(L / K) ⧸ U ≃ (minpoly K a).rootSet L :=
  Equiv.ofBijective (fixedFieldConjugateRoot K L U a)
    ⟨fun _ _ h ↦ fixedFieldConjugate_injective K L U a hgen (congrArg Subtype.val h),
      fixedFieldConjugateRoot_surjective K L U a⟩

omit [FiniteDimensional K L] in
private theorem fixedField_minpoly_splits :
    ((minpoly K a).map (algebraMap K L)).Splits := by
  have h := Normal.splits (inferInstance : Normal K L) (a : L)
  have ha : minpoly K (a : L) = minpoly K a :=
    minpoly.algHom_eq (IntermediateField.fixedField U).val Subtype.val_injective a
  rwa [ha] at h

/-- The number of coset branches is exactly the degree of the actual
minimal polynomial. -/
theorem fixedField_coset_card_eq_minpoly_degree
    (hgen : IntermediateField.adjoin K {a} = ⊤) :
    Fintype.card (Gal(L / K) ⧸ U) = (minpoly K a).natDegree := by
  rw [Fintype.card_congr (fixedFieldCosetsEquivRoots K L U a hgen)]
  exact Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K a)
    (fixedField_minpoly_splits K L U a)

/-- This is also the cover degree `[L^U:K]`. -/
theorem fixedField_coset_card_eq_finrank
    (hgen : IntermediateField.adjoin K {a} = ⊤) :
    Fintype.card (Gal(L / K) ⧸ U) = Module.finrank K (IntermediateField.fixedField U) := by
  rw [fixedField_coset_card_eq_minpoly_degree K L U a hgen]
  have hd := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) a)
  rw [hgen] at hd
  have ht : Module.finrank K (⊤ : IntermediateField K (IntermediateField.fixedField U)) =
      Module.finrank K (IntermediateField.fixedField U) :=
    IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  exact (ht.symm.trans hd).symm

/-- The complete monic factorization, with one distinct linear factor
for each actual generic-group coset. -/
theorem fixedField_minpoly_factorization
    (hgen : IntermediateField.adjoin K {a} = ⊤) :
    (minpoly K a).map (algebraMap K L) =
      ∏ q : Gal(L / K) ⧸ U, (X - C (fixedFieldConjugate K L U a q)) := by
  have hp : (minpoly K a).map (algebraMap K L) =
      ∏ x : (minpoly K a).rootSet L, (X - C (x : L)) := by
    have hsep : (minpoly K a).Separable := Algebra.IsSeparable.isSeparable K a
    rw [← Finset.prod_subtype (p := fun x ↦ x ∈ (minpoly K a).rootSet L)
      (((minpoly K a).aroots L).toFinset) (by simp [rootSet_def]) (fun x : L ↦ X - C x)]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hsep.map)]
    exact (fixedField_minpoly_splits K L U a).eq_prod_roots_of_monic
      ((minpoly.monic (Algebra.IsIntegral.isIntegral a)).map _)
  rw [hp]
  exact (Fintype.prod_equiv (fixedFieldCosetsEquivRoots K L U a hgen)
    (fun q ↦ X - C (fixedFieldConjugate K L U a q))
    (fun x : (minpoly K a).rootSet L ↦ X - C (x : L)) (fun _ ↦ rfl)).symm

variable (M : Type*) [Field M] [Algebra K M] (ι : L →ₐ[K] M)

/-- Mapping the actual coset conjugates into another field preserves
their distinctness. -/
theorem fixedField_embedded_conjugates_injective
    (hgen : IntermediateField.adjoin K {a} = ⊤) :
    Function.Injective (fun q : Gal(L / K) ⧸ U ↦ ι (fixedFieldConjugate K L U a q)) :=
  ι.injective.comp (fixedFieldConjugate_injective K L U a hgen)

/-- The complete finite factorization persists through every actual
field embedding, including the generic Laurent-series embedding. -/
theorem fixedField_minpoly_factorization_map
    (hgen : IntermediateField.adjoin K {a} = ⊤) :
    (minpoly K a).map (algebraMap K M) =
      ∏ q : Gal(L / K) ⧸ U, (X - C (ι (fixedFieldConjugate K L U a q))) := by
  have hp := congrArg (Polynomial.map ι.toRingHom)
    (fixedField_minpoly_factorization K L U a hgen)
  have hc : ι.toRingHom.comp (algebraMap K L) = algebraMap K M := by
    apply RingHom.ext
    exact ι.commutes
  rw [Polynomial.map_map, hc] at hp
  simpa only [Polynomial.map_prod,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hp

/-- A monic irreducible equation of the primitive generator has exactly
the same full factorization; the equation is identified with the minimal
polynomial inside the proof. -/
theorem fixedField_primitive_equation_factorization_map
    (hgen : IntermediateField.adjoin K {a} = ⊤) (P : K[X])
    (hm : P.Monic) (hi : Irreducible P) (ha : aeval a P = 0) :
    P.map (algebraMap K M) =
      ∏ q : Gal(L / K) ⧸ U, (X - C (ι (fixedFieldConjugate K L U a q))) := by
  rw [minpoly.eq_of_irreducible_of_monic hi ha hm]
  exact fixedField_minpoly_factorization_map K L U a M ι hgen

/-- Every root in the ambient field is one of the finite conjugate
branches. This is a complete root-coverage statement. -/
theorem fixedField_primitive_equation_root_iff
    (hgen : IntermediateField.adjoin K {a} = ⊤) (P : K[X])
    (hm : P.Monic) (hi : Irreducible P) (ha : aeval a P = 0) (z : M) :
    (P.map (algebraMap K M)).IsRoot z ↔
      ∃ q : Gal(L / K) ⧸ U, ι (fixedFieldConjugate K L U a q) = z := by
  rw [Polynomial.IsRoot.def,
    fixedField_primitive_equation_factorization_map K L U a M ι hgen P hm hi ha]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]
  exact exists_congr fun _ ↦ eq_comm

variable (R : Type*) [CommRing R] [Algebra R K]
  [Algebra R (IntermediateField.fixedField U)]
  [IsScalarTower R K (IntermediateField.fixedField U)]

/-- In particular, the integral primitive equation over `ℤ[T]` has
the full coset factorization after passage to the rational function
field and then the actual Laurent embedding. -/
theorem fixedField_integral_equation_factorization_map
    (hgen : IntermediateField.adjoin K {a} = ⊤) (P : R[X])
    (hm : P.Monic) (hi : Irreducible (P.map (algebraMap R K)))
    (ha : aeval a P = 0) :
    P.map ((algebraMap K M).comp (algebraMap R K)) =
      ∏ q : Gal(L / K) ⧸ U, (X - C (ι (fixedFieldConjugate K L U a q))) := by
  rw [← Polynomial.map_map]
  exact fixedField_primitive_equation_factorization_map K L U a M ι hgen
    (P.map (algebraMap R K)) (hm.map _) hi (by simpa using ha)

end Laguerre
