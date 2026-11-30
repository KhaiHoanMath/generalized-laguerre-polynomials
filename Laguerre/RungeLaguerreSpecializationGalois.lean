import Laguerre.RungeLaguerreSpecializationResidue

/-!
# The Galois action in an actual positive Laguerre fiber

The decomposition group acts on the residue field by reducing its action
on integral elements. At a positive rational parameter this identifies
the decomposition group with the specialized polynomial Galois group,
compatibly with the bijection between their root sets.
-/

noncomputable section

namespace Laguerre

open Polynomial MulAction
open scoped Classical Pointwise

/-- The coefficient field at the rational parameter prime is exactly
`ℚ`: its scalar map to the parameter quotient is surjective. -/
theorem laguerreParameter_algebraMap_surjective (s : ℚ) :
    Function.Surjective (algebraMap ℚ (ℚ[X] ⧸ laguerreParameterPrime s)) := by
  intro x
  refine ⟨quotientSpanXSubCAlgEquiv s x, ?_⟩
  exact (quotientSpanXSubCAlgEquiv s).symm_apply_apply x

variable (L : Type*) [Field L] [Algebra (RatFunc ℚ) L]
  [Algebra ℚ[X] L] [IsScalarTower ℚ[X] (RatFunc ℚ) L]
  [Algebra ℚ L] [IsScalarTower ℚ ℚ[X] L]
  [FiniteDimensional (RatFunc ℚ) L] [IsGalois (RatFunc ℚ) L]

local instance : IsFractionRing (integralClosure ℚ[X] L) L :=
  IsIntegralClosure.isFractionRing_of_finite_extension ℚ[X] (RatFunc ℚ) L _

local instance : IsGaloisGroup Gal(L / RatFunc ℚ) ℚ[X] (integralClosure ℚ[X] L) :=
  IsGaloisGroup.of_isFractionRing Gal(L / RatFunc ℚ) ℚ[X]
    (integralClosure ℚ[X] L) (RatFunc ℚ) L

variable (s : ℚ)
  (Q : (laguerreParameterPrime s).primesOver (integralClosure ℚ[X] L))

local instance : Q.1.IsMaximal :=
  Ideal.IsMaximal.of_liesOver_isMaximal Q.1 (laguerreParameterPrime s)

local instance : Field (ℚ[X] ⧸ laguerreParameterPrime s) :=
  Ideal.Quotient.field (laguerreParameterPrime s)

local instance : Field ((integralClosure ℚ[X] L) ⧸ Q.1) := Ideal.Quotient.field Q.1

local instance : Algebra ℚ (ℚ[X] ⧸ laguerreParameterPrime s) := Ideal.Quotient.algebra ℚ

local instance : Algebra ℚ ((integralClosure ℚ[X] L) ⧸ Q.1) := Ideal.Quotient.algebra ℚ

local instance : CharZero (ℚ[X] ⧸ laguerreParameterPrime s) :=
  Algebra.charZero_of_charZero ℚ _

local instance : CharZero ((integralClosure ℚ[X] L) ⧸ Q.1) :=
  Algebra.charZero_of_charZero ℚ _

/-- The actual residue field above a rational parameter is a normal
extension of `ℚ`, as a residue extension of the generic Galois extension. -/
theorem laguerre_residue_normal : Normal ℚ ((integralClosure ℚ[X] L) ⧸ Q.1) := by
  have : Normal (ℚ[X] ⧸ laguerreParameterPrime s)
      ((integralClosure ℚ[X] L) ⧸ Q.1) :=
    Ideal.Quotient.normal Gal(L / RatFunc ℚ) (laguerreParameterPrime s) Q.1
  apply Normal.of_equiv_equiv
    (F := ℚ[X] ⧸ laguerreParameterPrime s)
    (E := (integralClosure ℚ[X] L) ⧸ Q.1)
    (f := (quotientSpanXSubCAlgEquiv s).toRingEquiv)
    (g := RingEquiv.refl ((integralClosure ℚ[X] L) ⧸ Q.1))
  apply RingHom.ext
  intro x
  obtain ⟨r, rfl⟩ := laguerreParameter_algebraMap_surjective s x
  change algebraMap ℚ ((integralClosure ℚ[X] L) ⧸ Q.1)
      (quotientSpanXSubCAlgEquiv s (algebraMap ℚ (ℚ[X] ⧸ laguerreParameterPrime s) r)) =
    algebraMap (ℚ[X] ⧸ laguerreParameterPrime s) ((integralClosure ℚ[X] L) ⧸ Q.1)
      (algebraMap ℚ (ℚ[X] ⧸ laguerreParameterPrime s) r)
  exact (congrArg (algebraMap ℚ ((integralClosure ℚ[X] L) ⧸ Q.1))
    ((quotientSpanXSubCAlgEquiv s).commutes r)).trans
    (IsScalarTower.algebraMap_apply ℚ (ℚ[X] ⧸ laguerreParameterPrime s)
      ((integralClosure ℚ[X] L) ⧸ Q.1) r)

/-- The same actual residue field is finite dimensional over `ℚ`. -/
theorem laguerre_residue_finite :
    FiniteDimensional ℚ ((integralClosure ℚ[X] L) ⧸ Q.1) := by
  have : Module.Finite ℚ (ℚ[X] ⧸ laguerreParameterPrime s) :=
    Module.Finite.equiv (quotientSpanXSubCAlgEquiv s).symm.toLinearEquiv
  have : Module.Finite (ℚ[X] ⧸ laguerreParameterPrime s)
      ((integralClosure ℚ[X] L) ⧸ Q.1) :=
    Ideal.Quotient.finite_of_isInvariant Gal(L / RatFunc ℚ) (laguerreParameterPrime s) Q.1
  exact Module.Finite.trans (ℚ[X] ⧸ laguerreParameterPrime s)
    ((integralClosure ℚ[X] L) ⧸ Q.1)

/-- In a positive fiber, reduction identifies the actual decomposition
group with the automorphism group of the residue field over `ℚ`. -/
def laguerreDecompositionEquivResidueAut (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    stabilizer Gal(L / RatFunc ℚ) Q.1 ≃*
      Gal(((integralClosure ℚ[X] L) ⧸ Q.1) / ℚ) :=
  (Effective.unramifiedDecompositionEquivQuotientAut ℚ[X]
    (integralClosure ℚ[X] L) Gal(L / RatFunc ℚ) (laguerreParameterPrime s) Q.1
    (generic_laguerre_positive_inertia_eq_bot L s Q.1 hs n)).trans
    (AlgEquiv.extendScalarsHomOfSurjective (laguerreParameter_algebraMap_surjective s)).symm

/-- This group isomorphism is the actual reduction action on integral
elements. -/
@[simp] theorem laguerreDecompositionEquivResidueAut_apply (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)]
    (d : stabilizer Gal(L / RatFunc ℚ) Q.1) (b : integralClosure ℚ[X] L) :
    laguerreDecompositionEquivResidueAut L s Q hs n d (Ideal.Quotient.mk Q.1 b) =
      Ideal.Quotient.mk Q.1 ((d : Gal(L / RatFunc ℚ)) • b) := rfl

local instance : Normal ℚ ((integralClosure ℚ[X] L) ⧸ Q.1) :=
  laguerre_residue_normal L s Q

local instance : FiniteDimensional ℚ ((integralClosure ℚ[X] L) ⧸ Q.1) :=
  laguerre_residue_finite L s Q

local instance : IsGalois ℚ ((integralClosure ℚ[X] L) ⧸ Q.1) := ⟨⟩

local instance (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    Fact (((H n s).map (algebraMap ℚ ((integralClosure ℚ[X] L) ⧸ Q.1))).Splits) :=
  ⟨laguerre_residue_splits L s Q.1 n⟩

/-- The actual root-reduction bijection in a positive rational fiber. -/
def laguerreRootReductionEquiv (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    (genericLaguerrePolynomial ℚ n).rootSet L ≃
      (H n s).rootSet ((integralClosure ℚ[X] L) ⧸ Q.1) :=
  Equiv.ofBijective (laguerreRootReduction L s Q.1 n)
    (laguerreRootReduction_bijective L s Q.1 hs n)

/-- Reduction of roots intertwines the actual decomposition action and
the actual residue-field Galois action. -/
theorem laguerreRootReduction_equivariant (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)]
    (d : stabilizer Gal(L / RatFunc ℚ) Q.1)
    (x : (genericLaguerrePolynomial ℚ n).rootSet L) :
    laguerreRootReduction L s Q.1 n ((d : Gal(L / RatFunc ℚ)) • x) =
      laguerreDecompositionEquivResidueAut L s Q hs n d •
        laguerreRootReduction L s Q.1 n x := by
  apply Subtype.ext
  change Ideal.Quotient.mk Q.1 (integralGenericLaguerreRoot ℚ L n
      ((d : Gal(L / RatFunc ℚ)) • x)) =
    laguerreDecompositionEquivResidueAut L s Q hs n d
      (Ideal.Quotient.mk Q.1 (integralGenericLaguerreRoot ℚ L n x))
  rw [integralGenericLaguerreRoot_smul, laguerreDecompositionEquivResidueAut_apply]

/-- The specialization homomorphism is actual reduction followed by
restriction to the canonical splitting field of `H n s`. -/
def laguerreSpecializationHom (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    stabilizer Gal(L / RatFunc ℚ) Q.1 →* (H n s).Gal :=
  (Gal.restrict (H n s) ((integralClosure ℚ[X] L) ⧸ Q.1)).comp
    (laguerreDecompositionEquivResidueAut L s Q hs n).toMonoidHom

/-- The specialization homomorphism is injective because a generic
automorphism fixing all distinct reduced roots fixes all generic roots. -/
theorem laguerreSpecializationHom_injective (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    Function.Injective (laguerreSpecializationHom L s Q hs n) := by
  rw [injective_iff_map_eq_one]
  intro d hd
  apply Subtype.ext
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top
    (IsSplittingField.adjoin_rootSet L (genericLaguerrePolynomial ℚ n))
  intro x hx
  have hred : laguerreDecompositionEquivResidueAut L s Q hs n d
      (laguerreReducedRoot L Q.1 n ⟨x, hx⟩) =
      laguerreReducedRoot L Q.1 n ⟨x, hx⟩ := by
    have hh := Gal.galActionHom_restrict (H n s) ((integralClosure ℚ[X] L) ⧸ Q.1)
      (laguerreDecompositionEquivResidueAut L s Q hs n d)
      (laguerreRootReduction L s Q.1 n ⟨x, hx⟩)
    have hd' : Gal.restrict (H n s) ((integralClosure ℚ[X] L) ⧸ Q.1)
        (laguerreDecompositionEquivResidueAut L s Q hs n d) = 1 := hd
    rw [hd', map_one] at hh
    exact hh.symm
  have hfix : (d : Gal(L / RatFunc ℚ)) • (⟨x, hx⟩ :
      (genericLaguerrePolynomial ℚ n).rootSet L) = ⟨x, hx⟩ := by
    apply laguerreReducedRoot_injective L s Q.1 hs n
    change Ideal.Quotient.mk Q.1 (integralGenericLaguerreRoot ℚ L n
        ((d : Gal(L / RatFunc ℚ)) • ⟨x, hx⟩)) =
      Ideal.Quotient.mk Q.1 (integralGenericLaguerreRoot ℚ L n ⟨x, hx⟩)
    rw [integralGenericLaguerreRoot_smul,
      ← laguerreDecompositionEquivResidueAut_apply L s Q hs n]
    exact hred
  exact congrArg Subtype.val hfix

/-- Normality of the actual residue extension makes the specialization
homomorphism surjective. -/
theorem laguerreSpecializationHom_surjective (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    Function.Surjective (laguerreSpecializationHom L s Q hs n) :=
  (Gal.restrict_surjective (H n s) ((integralClosure ℚ[X] L) ⧸ Q.1)).comp
    (laguerreDecompositionEquivResidueAut L s Q hs n).surjective

/-- The decomposition group at every positive rational parameter is
the actual Galois group of the specialized Laguerre polynomial. -/
def laguerreDecompositionEquivSpecializedGal (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    stabilizer Gal(L / RatFunc ℚ) Q.1 ≃* (H n s).Gal :=
  MulEquiv.ofBijective (laguerreSpecializationHom L s Q hs n)
    ⟨laguerreSpecializationHom_injective L s Q hs n,
      laguerreSpecializationHom_surjective L s Q hs n⟩

/-- The actual specialized polynomial Galois group embeds into the
generic Galois group as the decomposition subgroup at the chosen prime. -/
def laguerreSpecializedGalEmbedding (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    (H n s).Gal →* Gal(L / RatFunc ℚ) :=
  (stabilizer Gal(L / RatFunc ℚ) Q.1).subtype.comp
    (laguerreDecompositionEquivSpecializedGal L s Q hs n).symm.toMonoidHom

theorem laguerreSpecializedGalEmbedding_injective (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    Function.Injective (laguerreSpecializedGalEmbedding L s Q hs n) :=
  Subtype.val_injective.comp
    (laguerreDecompositionEquivSpecializedGal L s Q hs n).symm.injective

/-- The specialization embedding has exactly the actual decomposition
subgroup as its image. -/
theorem laguerreSpecializedGalEmbedding_range (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    (laguerreSpecializedGalEmbedding L s Q hs n).range =
      stabilizer Gal(L / RatFunc ℚ) Q.1 := by
  ext g
  constructor
  · rintro ⟨σ, rfl⟩
    exact ((laguerreDecompositionEquivSpecializedGal L s Q hs n).symm σ).property
  · intro hg
    refine ⟨laguerreDecompositionEquivSpecializedGal L s Q hs n ⟨g, hg⟩, ?_⟩
    simp [laguerreSpecializedGalEmbedding]

/-- The embedding preserves the actual permutation representations:
its action on generic roots reduces to the specialized polynomial action. -/
theorem laguerreSpecializedGalEmbedding_root_action (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)]
    (g : (H n s).Gal) (x : (genericLaguerrePolynomial ℚ n).rootSet L) :
    Gal.galActionHom (H n s) ((integralClosure ℚ[X] L) ⧸ Q.1) g
        (laguerreRootReduction L s Q.1 n x) =
      laguerreRootReduction L s Q.1 n
        (laguerreSpecializedGalEmbedding L s Q hs n g • x) := by
  let d := (laguerreDecompositionEquivSpecializedGal L s Q hs n).symm g
  have hd : Gal.restrict (H n s) ((integralClosure ℚ[X] L) ⧸ Q.1)
      (laguerreDecompositionEquivResidueAut L s Q hs n d) = g :=
    (laguerreDecompositionEquivSpecializedGal L s Q hs n).apply_symm_apply g
  apply Subtype.ext
  have ha := Gal.galActionHom_restrict (H n s) ((integralClosure ℚ[X] L) ⧸ Q.1)
    (laguerreDecompositionEquivResidueAut L s Q hs n d)
    (laguerreRootReduction L s Q.1 n x)
  rw [hd] at ha
  exact ha.trans
    (congrArg Subtype.val (laguerreRootReduction_equivariant L s Q hs n d x)).symm

/-- The residue field is generated by the specialized roots, so it is
an actual splitting field of `H n s`, not merely a field in which it splits. -/
theorem laguerre_residue_isSplittingField (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    IsSplittingField ℚ ((integralClosure ℚ[X] L) ⧸ Q.1) (H n s) := by
  apply isSplittingField_iff_intermediateField.mpr
  refine ⟨laguerre_residue_splits L s Q.1 n, ?_⟩
  let E := IntermediateField.adjoin ℚ ((H n s).rootSet ((integralClosure ℚ[X] L) ⧸ Q.1))
  have hE : E.fixingSubgroup = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro σ hσ
    obtain ⟨d, rfl⟩ := (laguerreDecompositionEquivResidueAut L s Q hs n).surjective σ
    have hd : laguerreSpecializationHom L s Q hs n d = 1 := by
      apply Gal.galActionHom_injective (H n s) ((integralClosure ℚ[X] L) ⧸ Q.1)
      apply Equiv.ext
      intro x
      apply Subtype.ext
      simp only [map_one, Equiv.Perm.one_apply]
      change (Gal.galActionHom (H n s) ((integralClosure ℚ[X] L) ⧸ Q.1)
          (Gal.restrict (H n s) ((integralClosure ℚ[X] L) ⧸ Q.1)
            (laguerreDecompositionEquivResidueAut L s Q hs n d)) x :
            (integralClosure ℚ[X] L) ⧸ Q.1) = x
      rw [Gal.galActionHom_restrict]
      exact hσ ⟨x, IntermediateField.subset_adjoin ℚ _ x.property⟩
    have hd' : d = 1 := (laguerreSpecializationHom_injective L s Q hs n)
      (by simpa only [map_one] using hd)
    simp only [hd', map_one]
  calc
    E = IntermediateField.fixedField E.fixingSubgroup :=
      (IsGalois.fixedField_fixingSubgroup E).symm
    _ = ⊤ := by rw [hE, IntermediateField.fixedField_bot]

/-- An explicit algebra equivalence from the actual residue field to
the canonical splitting field of the specialized polynomial. -/
def laguerreResidueSplittingFieldEquiv (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)] :
    ((integralClosure ℚ[X] L) ⧸ Q.1) ≃ₐ[ℚ] (H n s).SplittingField := by
  have := laguerre_residue_isSplittingField L s Q hs n
  exact IsSplittingField.algEquiv ((integralClosure ℚ[X] L) ⧸ Q.1) (H n s)

/-- The actual specialized Galois group fixes a coset precisely when
the fixed-field cover has a prime of residue degree one above `T=s`. -/
theorem laguerre_positive_degreeOne_iff_specialized_fixed_coset
    (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)]
    (U : Subgroup Gal(L / RatFunc ℚ)) :
    (∃ P : (laguerreParameterPrime s).primesOver
        (integralClosure ℚ[X] (IntermediateField.fixedField U)),
      P.1.inertiaDeg ℚ[X] = 1) ↔
      ∃ x : Gal(L / RatFunc ℚ) ⧸ U, ∀ g : (H n s).Gal,
        laguerreSpecializedGalEmbedding L s Q hs n g • x = x := by
  rw [generic_laguerre_positive_degreeOne_iff_fixed_coset L s Q.1 hs n U]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun g ↦ hx ((laguerreDecompositionEquivSpecializedGal L s Q hs n).symm g)⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun d ↦ ?_⟩
    change (d : Gal(L / RatFunc ℚ)) • x = x
    simpa only [laguerreSpecializedGalEmbedding, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, Subgroup.subtype_apply,
      MulAction.subgroup_smul_def] using
      hx (laguerreDecompositionEquivSpecializedGal L s Q hs n d)

/-- Equivalently, a degree-one prime of the actual fixed-field cover
exists exactly when the specialized Galois image lies in a conjugate of
the subgroup defining that cover. -/
theorem laguerre_positive_degreeOne_iff_specialized_containment
    (hs : 0 < s) (n : ℕ)
    [IsSplittingField (RatFunc ℚ) L (genericLaguerrePolynomial ℚ n)]
    (U : Subgroup Gal(L / RatFunc ℚ)) :
    (∃ P : (laguerreParameterPrime s).primesOver
        (integralClosure ℚ[X] (IntermediateField.fixedField U)),
      P.1.inertiaDeg ℚ[X] = 1) ↔
      ∃ g : Gal(L / RatFunc ℚ),
        (laguerreSpecializedGalEmbedding L s Q hs n).range ≤
          U.map (MulAut.conj g).toMonoidHom := by
  rw [laguerreSpecializedGalEmbedding_range,
    generic_laguerre_positive_degreeOne_iff_fixed_coset L s Q.1 hs n U]
  exact Effective.fixed_coset_iff _ _

end Laguerre
