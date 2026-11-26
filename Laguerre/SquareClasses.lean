import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Quadratic characters and the relation space of a compositum

The automorphism character on a chosen square root is multiplicative
in the square class. A product of the classes is a square in the base
field exactly when the associated product of characters is trivial.
-/

namespace Laguerre.Independence

theorem square_iff_fixed {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (d : K) (t : E) (ht : t^2 = algebraMap K E d) :
    IsSquare d ↔ ∀ σ : E ≃ₐ[K] E, σ t = t := by
  rw [← IsGalois.mem_range_algebraMap_iff_fixed]
  constructor
  · rintro ⟨a, rfl⟩
    rw [map_mul, ← pow_two] at ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
    · exact ⟨a,h.symm⟩
    · exact ⟨-a, by rw [map_neg, h]⟩
  · rintro ⟨a, rfl⟩
    refine ⟨a, (algebraMap K E).injective ?_⟩
    rw [map_mul, ← pow_two, ht]

/-- Each relation in the discriminant square classes is exactly one product
of sign characters trivial on the compositum Galois group. Here `r i` is
the chosen square root of the `i`th class and `χ σ i` its character. -/
theorem squareclass_relations {ι K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (d : ι → K) (r : ι → E)
    (χ : (E ≃ₐ[K] E) → ι → E) (hr : ∀ i, r i ≠ 0)
    (hsq : ∀ i, (r i)^2 = algebraMap K E (d i))
    (hχ : ∀ (σ : E ≃ₐ[K] E) i, σ (r i) = χ σ i * r i) (S : Finset ι) :
    IsSquare (∏ i ∈ S, d i) ↔ ∀ σ : E ≃ₐ[K] E, ∏ i ∈ S, χ σ i = 1 := by
  have ht : (∏ i ∈ S, r i)^2 = algebraMap K E (∏ i ∈ S, d i) := by
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => hsq i)
  rw [square_iff_fixed _ _ ht]
  have hn : (∏ i ∈ S, r i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hr i)
  apply forall_congr'
  intro σ
  rw [map_prod, show (∏ i ∈ S, σ (r i)) = (∏ i ∈ S, χ σ i)*(∏ i ∈ S, r i) by
    simp only [hχ, Finset.prod_mul_distrib]]
  exact mul_eq_right₀ hn

/-- The action on the Vandermonde square root of a discriminant is the
ordinary sign of the induced permutation of the roots. -/
theorem galois_vandermonde {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (r : Fin n → E) (σ : E ≃ₐ[K] E) (p : Equiv.Perm (Fin n)) (hp : ∀ i, σ (r i) = r (p i)) :
    σ (Matrix.vandermonde r).det = (Equiv.Perm.sign p : ℤ)*(Matrix.vandermonde r).det := by
  let φ : E →+* E := σ.toAlgHom.toRingHom
  have hm : φ.mapMatrix (Matrix.vandermonde r) = (Matrix.vandermonde r).submatrix p id := by
    ext i j
    change σ (r i ^ (j : ℕ)) = r (p i) ^ (j : ℕ)
    rw [map_pow, hp]
  change φ (Matrix.vandermonde r).det = _
  rw [RingHom.map_det, hm, Matrix.det_permute]

/-- A square relation among the discriminants of several root lists
holds precisely when the corresponding product of permutation signs is
trivial on their common Galois extension. -/
theorem discriminant_sign_relations {ι K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (n : ι → ℕ) (r : ∀ i, Fin (n i) → E)
    (hsep : ∀ i, Function.Injective (r i)) (p : (E ≃ₐ[K] E) → ∀ i, Equiv.Perm (Fin (n i)))
    (hp : ∀ (σ : E ≃ₐ[K] E) i j, σ (r i j) = r i (p σ i j))
    (d : ι → K) (hd : ∀ i, (Matrix.vandermonde (r i)).det^2 = algebraMap K E (d i))
    (S : Finset ι) : IsSquare (∏ i ∈ S, d i) ↔
      ∀ σ : E ≃ₐ[K] E, (∏ i ∈ S, ((Equiv.Perm.sign (p σ i) : ℤ) : E)) = 1 :=
  squareclass_relations d (fun i => (Matrix.vandermonde (r i)).det)
    (fun σ i => ((Equiv.Perm.sign (p σ i) : ℤ) : E))
    (fun i => Matrix.det_vandermonde_ne_zero_iff.mpr (hsep i)) hd
    (fun σ i => galois_vandermonde _ _ _ (hp σ i)) S

end Laguerre.Independence
