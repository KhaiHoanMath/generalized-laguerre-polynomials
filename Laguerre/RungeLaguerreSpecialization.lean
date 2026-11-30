import Laguerre.RungeLaguerreSpecializationGalois

/-!
# Canonical arithmetic specialization for the Laguerre family

These endpoints use the canonical splitting field of the generic
polynomial over `ℚ(T)`. A prime above `(T-s)` is chosen using integral
lying-over. For every positive rational `s`, its actual inertia is trivial,
its residue field is a splitting field of `H n s`, and its decomposition
group is the actual specialized polynomial Galois group.

The fixed-field criterion is stated with actual integral closures and
actual residue degrees. The specialized Galois image is constructed and
identified by reduction; no specialization theorem is assumed.
-/

noncomputable section

namespace Laguerre

open Polynomial MulAction
open scoped Classical Pointwise

local instance (n : ℕ) :
    IsGalois (RatFunc ℚ) (genericLaguerrePolynomial ℚ n).SplittingField :=
  IsGalois.of_separable_splitting_field (genericLaguerrePolynomial_separable n)

/-- An actual prime of the generic splitting-field integral closure
above the rational parameter prime, obtained from integral lying-over. -/
def laguerrePositiveFiberPrime (n : ℕ) (s : ℚ) :
    (laguerreParameterPrime s).primesOver
      (integralClosure ℚ[X] (genericLaguerrePolynomial ℚ n).SplittingField) := by
  let : Module.IsTorsionFree ℚ[X] (genericLaguerrePolynomial ℚ n).SplittingField :=
    .trans_faithfulSMul ℚ[X] (RatFunc ℚ) (genericLaguerrePolynomial ℚ n).SplittingField
  let : Module.IsTorsionFree ℚ[X]
      (integralClosure ℚ[X] (genericLaguerrePolynomial ℚ n).SplittingField) :=
    IsIntegralClosure.isTorsionFree ℚ[X] (genericLaguerrePolynomial ℚ n).SplittingField
  exact Classical.choice inferInstance

/-- Every positive rational fiber has trivial actual inertia, a residue
field isomorphic to the specialized splitting field, and decomposition
group isomorphic to the specialized polynomial Galois group. -/
theorem laguerre_positive_canonical_fiber (n : ℕ) (s : ℚ) (hs : 0 < s) :
    ∃ Q : (laguerreParameterPrime s).primesOver
        (integralClosure ℚ[X] (genericLaguerrePolynomial ℚ n).SplittingField),
      Q.1.inertia Gal((genericLaguerrePolynomial ℚ n).SplittingField / RatFunc ℚ) = ⊥ ∧
      Nonempty (((integralClosure ℚ[X] (genericLaguerrePolynomial ℚ n).SplittingField)
        ⧸ Q.1) ≃ₐ[ℚ] (H n s).SplittingField) ∧
      Nonempty (stabilizer Gal((genericLaguerrePolynomial ℚ n).SplittingField / RatFunc ℚ) Q.1 ≃* (H n s).Gal) := by
  let Q := laguerrePositiveFiberPrime n s
  refine ⟨Q, generic_laguerre_positive_inertia_eq_bot
    (genericLaguerrePolynomial ℚ n).SplittingField s Q.1 hs n, ?_, ?_⟩
  · exact ⟨laguerreResidueSplittingFieldEquiv
      (genericLaguerrePolynomial ℚ n).SplittingField s Q hs n⟩
  · exact ⟨laguerreDecompositionEquivSpecializedGal
      (genericLaguerrePolynomial ℚ n).SplittingField s Q hs n⟩

/-- The actual specialized Galois group embedded in the canonical
generic Galois group through the chosen positive fiber. -/
def laguerreCanonicalSpecializationEmbedding (n : ℕ) (s : ℚ) (hs : 0 < s) :
    (H n s).Gal →* Gal((genericLaguerrePolynomial ℚ n).SplittingField / RatFunc ℚ) :=
  laguerreSpecializedGalEmbedding (genericLaguerrePolynomial ℚ n).SplittingField
    s (laguerrePositiveFiberPrime n s) hs n

theorem laguerreCanonicalSpecializationEmbedding_injective
    (n : ℕ) (s : ℚ) (hs : 0 < s) :
    Function.Injective (laguerreCanonicalSpecializationEmbedding n s hs) :=
  laguerreSpecializedGalEmbedding_injective
    (genericLaguerrePolynomial ℚ n).SplittingField s (laguerrePositiveFiberPrime n s) hs n

/-- At a positive rational parameter, the actual fixed-field cover has
a degree-one prime exactly when the specialized Galois image is contained
in a conjugate of the defining generic subgroup. -/
theorem laguerre_canonical_degreeOne_iff_specialized_containment
    (n : ℕ) (s : ℚ) (hs : 0 < s)
    (U : Subgroup Gal((genericLaguerrePolynomial ℚ n).SplittingField / RatFunc ℚ)) :
    (∃ P : (laguerreParameterPrime s).primesOver
        (integralClosure ℚ[X] (IntermediateField.fixedField U)),
      P.1.inertiaDeg ℚ[X] = 1) ↔
      ∃ g : Gal((genericLaguerrePolynomial ℚ n).SplittingField / RatFunc ℚ),
        (laguerreCanonicalSpecializationEmbedding n s hs).range ≤
          U.map (MulAut.conj g).toMonoidHom :=
  laguerre_positive_degreeOne_iff_specialized_containment
    (genericLaguerrePolynomial ℚ n).SplittingField s (laguerrePositiveFiberPrime n s) hs n U

end Laguerre
