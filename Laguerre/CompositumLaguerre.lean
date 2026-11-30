import Laguerre.CompositumGalois
import Laguerre.TheoremOneOne

/-!
# Splitting-field composita for the uniform Laguerre family

Distinct degrees beyond the uniform arithmetic cutoff give an actual
Galois-group isomorphism for the splitting field of the product. All
entanglement is retained: its image is cut out by the square-product
relations among the polynomial discriminants. The degree is the full
alternating contribution multiplied by the size of their square-class span.
-/

noncomputable section
namespace Laguerre

open Polynomial Finset
open scoped Classical

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

variable {ι : Type*} [Fintype ι]

private theorem laguerre_native_alternating (n s : ℕ)
    (hn : theoremOneOneCutoff ≤ n) (hs : 0 < s) :
    alternatingGroup ((H n (s : ℚ)).rootSet (H n (s : ℚ)).SplittingField) ≤
      (MulAction.toPermHom (H n (s : ℚ)).Gal
        ((H n (s : ℚ)).rootSet (H n (s : ℚ)).SplittingField)).range :=
  (Independence.native_alternating_iff (E := ℂ) (H n (s : ℚ))).mpr
    (theorem_one_one_effective_explicit n s hn hs).2

/-- The actual Galois group of the compositum of distinct sufficiently
large Laguerre splitting fields, for arbitrary positive integral parameters.
The parity conditions use all square relations among their discriminants. -/
def laguerreCompositumEquiv (n s : ι → ℕ)
    (hn : ∀ i, max theoremOneOneCutoff 5 ≤ n i)
    (hs : ∀ i, 0 < s i) (hdeg : Function.Injective n) :
    (∏ i, H (n i) (s i : ℚ)).Gal ≃*
      Independence.discriminantParitySubgroup n
        (fun i => (H (n i) (s i : ℚ)).discr) := by
  letI : Algebra ℚ (∏ i, H (n i) (s i : ℚ)).SplittingField :=
    Polynomial.SplittingField.instAlgebra_1 _
  apply Independence.splittingFieldCompositumEquiv
    (E := (∏ i, H (n i) (s i : ℚ)).SplittingField)
    (fun i => H (n i) (s i : ℚ))
    (fun i => monic_H ..)
    (fun i => (uniform_irreducibility_effective (n i) (s i)
      ((le_max_left _ _).trans (hn i)) (hs i)).separable)
    n (fun i => natDegree_H ..)
    (fun i => (le_max_right _ _).trans (hn i)) hdeg
  intro i
  exact laguerre_native_alternating (n i) (s i)
    ((le_max_left _ _).trans (hn i)) (hs i)

/-- The degree of the actual Laguerre splitting-field compositum. The
power of two is determined intrinsically by discriminant square relations;
no independence of those square classes is assumed. -/
theorem laguerre_compositum_degree (n s : ι → ℕ)
    (hn : ∀ i, max theoremOneOneCutoff 5 ≤ n i)
    (hs : ∀ i, 0 < s i) (hdeg : Function.Injective n) :
    Module.finrank ℚ (∏ i, H (n i) (s i : ℚ)).SplittingField =
      2 ^ Independence.squareclassRank (fun i => (H (n i) (s i : ℚ)).discr) *
        ∏ i, ((n i).factorial / 2) := by
  let : Algebra ℚ (∏ i, H (n i) (s i : ℚ)).SplittingField :=
    Polynomial.SplittingField.instAlgebra_1 _
  have h := Independence.splittingField_compositum_degree
    (E := (∏ i, H (n i) (s i : ℚ)).SplittingField)
    (fun i => H (n i) (s i : ℚ))
    (fun i => monic_H ..)
    (fun i => (uniform_irreducibility_effective (n i) (s i)
      ((le_max_left _ _).trans (hn i)) (hs i)).separable)
    n (fun i => natDegree_H ..)
    (fun i => (le_max_right _ _).trans (hn i)) hdeg
    (fun i => laguerre_native_alternating (n i) (s i)
      ((le_max_left _ _).trans (hn i)) (hs i))
  exact h

end Laguerre
