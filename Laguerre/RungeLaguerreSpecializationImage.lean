import Laguerre.RungeLaguerreSpecialization
import Laguerre.RungeLaguerreInfinityAction
import Laguerre.GaloisTransport

/-!+# The actual specialized image as an eligible generic subgroup

The root-reduction bijection identifies the action of the specialized
Galois image on generic Hermite labels with the original action on the
complex roots of the specialized Laguerre polynomial. Consequently an
irreducible specialization gives a transitive generic subgroup, and an
exception to alternating containment gives a subgroup missing the
alternating group. No abstract replacement for the specialized Galois
action is introduced.
-/

noncomputable section

namespace Laguerre.RungeInfinity

open Polynomial MulAction
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

local instance (n : ℕ) : IsGalois Base (GenericField n) :=
  IsGalois.of_separable_splitting_field (genericLaguerrePolynomial_separable n)

private abbrev positiveResidue (n : ℕ) (s : ℚ) :=
  (integralClosure ℚ[X] (GenericField n)) ⧸ (laguerrePositiveFiberPrime n s).1

local instance (n : ℕ) (s : ℚ) : (laguerrePositiveFiberPrime n s).1.IsMaximal :=
  Ideal.IsMaximal.of_liesOver_isMaximal (laguerrePositiveFiberPrime n s).1
    (laguerreParameterPrime s)

local instance (n : ℕ) (s : ℚ) : Field (positiveResidue n s) :=
  Ideal.Quotient.field (laguerrePositiveFiberPrime n s).1

local instance (n : ℕ) (s : ℚ) : Algebra ℚ (positiveResidue n s) :=
  Ideal.Quotient.algebra ℚ

local instance (n : ℕ) (s : ℚ) :
    Fact (((H n s).map (algebraMap ℚ (positiveResidue n s))).Splits) :=
  ⟨laguerre_residue_splits (GenericField n) s (laguerrePositiveFiberPrime n s).1 n⟩

variable {n : ℕ} (hn : 0 < n) (s : ℚ) (hs : 0 < s)

/-- The actual infinity labels are identified with the actual complex
roots in the positive rational fiber through reduction. -/
def nodesEquivSpecializedRoots : Nodes n ≃ (H n s).rootSet ℂ :=
  (nodesEquivCanonicalRoots hn).trans
    ((laguerreRootReductionEquiv (GenericField n) s (laguerrePositiveFiberPrime n s) hs n).trans
      ((Gal.rootsEquivRoots (H n s) (positiveResidue n s)).symm.trans
        (Gal.rootsEquivRoots (H n s) ℂ)))

/-- The bijection intertwines the actual specialized root action and
its image in the canonical generic Galois group. -/
theorem nodesEquivSpecializedRoots_equivariant (g : (H n s).Gal) (z : Nodes n) :
    nodesEquivSpecializedRoots hn s hs
        (rootAction hn (laguerreCanonicalSpecializationEmbedding n s hs g) z) =
      Gal.galActionHom (H n s) ℂ g (nodesEquivSpecializedRoots hn s hs z) := by
  have hc : nodesEquivCanonicalRoots hn
      (rootAction hn (laguerreCanonicalSpecializationEmbedding n s hs g) z) =
        laguerreCanonicalSpecializationEmbedding n s hs g • nodesEquivCanonicalRoots hn z := by
    change nodesEquivCanonicalRoots hn ((nodesEquivCanonicalRoots hn).symm _) = _
    exact (nodesEquivCanonicalRoots hn).apply_symm_apply _
  have hr := laguerreSpecializedGalEmbedding_root_action (GenericField n) s
    (laguerrePositiveFiberPrime n s) hs n g (nodesEquivCanonicalRoots hn z)
  change Gal.rootsEquivRoots (H n s) ℂ
      ((Gal.rootsEquivRoots (H n s) (positiveResidue n s)).symm
        (laguerreRootReduction (GenericField n) s (laguerrePositiveFiberPrime n s).1 n
          (nodesEquivCanonicalRoots hn
            (rootAction hn (laguerreCanonicalSpecializationEmbedding n s hs g) z)))) = _
  rw [hc]
  change Gal.rootsEquivRoots (H n s) ℂ
      ((Gal.rootsEquivRoots (H n s) (positiveResidue n s)).symm
        (laguerreRootReduction (GenericField n) s (laguerrePositiveFiberPrime n s).1 n
          (laguerreSpecializedGalEmbedding (GenericField n) s
            (laguerrePositiveFiberPrime n s) hs n g • nodesEquivCanonicalRoots hn z))) = _
  rw [← hr]
  change Gal.rootsEquivRoots (H n s) ℂ
      ((Gal.rootsEquivRoots (H n s) (positiveResidue n s)).symm
        (g • laguerreRootReduction (GenericField n) s
          (laguerrePositiveFiberPrime n s).1 n (nodesEquivCanonicalRoots hn z))) =
    g • Gal.rootsEquivRoots (H n s) ℂ
      ((Gal.rootsEquivRoots (H n s) (positiveResidue n s)).symm
        (laguerreRootReduction (GenericField n) s
          (laguerrePositiveFiberPrime n s).1 n (nodesEquivCanonicalRoots hn z)))
  simp only [Gal.smul_def, Equiv.symm_apply_apply]

/-- Irreducibility of the original specialized polynomial gives
transitivity of its actual image on the generic infinity labels. -/
theorem specialized_image_isPretransitive (hirr : Irreducible (H n s)) :
    IsPretransitive
      ((laguerreCanonicalSpecializationEmbedding n s hs).range.map (rootAction hn))
      (Nodes n) := by
  let : IsPretransitive (H n s).Gal ((H n s).rootSet ℂ) :=
    Gal.galAction_isPretransitive (H n s) ℂ hirr
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_smul_eq (H n s).Gal
    (nodesEquivSpecializedRoots hn s hs x) (nodesEquivSpecializedRoots hn s hs y)
  refine ⟨⟨rootAction hn (laguerreCanonicalSpecializationEmbedding n s hs g),
    ⟨laguerreCanonicalSpecializationEmbedding n s hs g, ⟨g, rfl⟩, rfl⟩⟩, ?_⟩
  apply (nodesEquivSpecializedRoots hn s hs).injective
  exact (nodesEquivSpecializedRoots_equivariant hn s hs g x).trans hg

/-- Alternating containment in the generic-label image is exactly
alternating containment for the original specialized polynomial. -/
theorem specialized_image_containsAlternating_iff :
    alternatingGroup (Nodes n) ≤
        (laguerreCanonicalSpecializationEmbedding n s hs).range.map (rootAction hn) ↔
      ContainsAlternating (H n s) := by
  let ρ := (rootAction hn).comp (laguerreCanonicalSpecializationEmbedding n s hs)
  have hr : ρ.range =
      (laguerreCanonicalSpecializationEmbedding n s hs).range.map (rootAction hn) :=
    MonoidHom.range_comp _ _
  let e := nodesEquivSpecializedRoots hn s hs
  constructor
  · intro h
    change alternatingGroup ((H n s).rootSet ℂ) ≤ (Gal.galActionHom (H n s) ℂ).range
    apply alternating_le_transport e ρ (Gal.galActionHom (H n s) ℂ) (hr ▸ h)
    exact fun g ↦ ⟨g, nodesEquivSpecializedRoots_equivariant hn s hs g⟩
  · intro h
    rw [← hr]
    apply alternating_le_transport e.symm (Gal.galActionHom (H n s) ℂ) ρ h
    intro g
    refine ⟨g, fun x ↦ ?_⟩
    have he := congrArg e.symm
      (nodesEquivSpecializedRoots_equivariant hn s hs g (e.symm x))
    simpa only [e, ρ, MonoidHom.comp_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply] using he.symm

/-- An actual exceptional specialization gives a generic subgroup
missing the alternating group, with no conclusion assumed in the input. -/
theorem specialized_image_not_containsAlternating
    (hmiss : ¬ ContainsAlternating (H n s)) :
    ¬ alternatingGroup (Nodes n) ≤
      (laguerreCanonicalSpecializationEmbedding n s hs).range.map (rootAction hn) :=
  fun h ↦ hmiss ((specialized_image_containsAlternating_iff hn s hs).mp h)

end Laguerre.RungeInfinity
