import Laguerre.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.ZMod.Basic

/-!
# Specialization of factor traces at a degenerate fiber

Multiplicities matter when a factor reduces modulo a prime. We therefore
form subset sums of a multiset, even when several roots coalesce.
-/

namespace Laguerre

open Polynomial Multiset

/-- The polynomial whose roots are the sums over all submultisets of a
given list of roots, retaining the multiplicities of the selections. -/
noncomputable def subsetTracePoly {K : Type*} [CommRing K] (roots : Multiset K) : K[X] :=
  (roots.powerset.map fun A => X - C A.sum).prod

theorem isRoot_subsetTracePoly {K : Type*} [Field K] {A S : Multiset K} (hA : A ≤ S) :
    (subsetTracePoly S).IsRoot A.sum := by
  apply dvd_iff_isRoot.mp
  exact Multiset.dvd_prod <| Multiset.mem_map.mpr ⟨A, mem_powerset.mpr hA, rfl⟩

/-- Removing copies of the factor `X` from a divisor preserves its trace
and leaves a divisor of the residual polynomial. -/
theorem nextCoeff_residual_divisor {K : Type*} [Field K] (k : ℕ) {R f : K[X]}
    (hf : f.Monic) (hd : f ∣ X^k * R) :
    ∃ g : K[X], g.Monic ∧ g ∣ R ∧ g.nextCoeff = f.nextCoeff := by
  induction k generalizing f with
  | zero => exact ⟨f, hf, by simpa using hd, rfl⟩
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hd
    obtain ⟨q, hq⟩ := hd
    by_cases hx : X ∣ f
    · obtain ⟨v, rfl⟩ := hx
      have hv := (monic_X : (X : K[X]).Monic).of_mul_monic_left hf
      rw [mul_assoc, mul_right_inj' (X_ne_zero : (X : K[X]) ≠ 0)] at hq
      obtain ⟨g, hm, hd, ht⟩ := ih hv ⟨q, hq⟩
      refine ⟨g, hm, hd, ?_⟩
      rw [Monic.nextCoeff_mul monic_X hv]
      simpa [nextCoeff] using ht
    · have hqX : X ∣ q := (prime_X.dvd_mul.mp (hq ▸ dvd_mul_right _ _)).resolve_left hx
      obtain ⟨q', rfl⟩ := hqX
      rw [mul_left_comm f X, mul_right_inj' (X_ne_zero : (X : K[X]) ≠ 0)] at hq
      exact ih hf ⟨q', hq⟩

/-- Modular subset-trace conclusion over any field where the residual
polynomial splits. Its roots can have arbitrary multiplicities. -/
theorem residual_subset_trace {K : Type*} [Field K] (k : ℕ) {R f : K[X]}
    (hR : R.Monic) (hs : R.Splits) (hf : f.Monic) (hd : f ∣ X^k * R) :
    (subsetTracePoly R.roots).IsRoot (-f.nextCoeff) := by
  obtain ⟨g, hm, hg, ht⟩ := nextCoeff_residual_divisor k hf hd
  have hgs := hs.of_dvd hR.ne_zero hg
  have hsum := hgs.nextCoeff_eq_neg_sum_roots_of_monic hm
  rw [← ht, hsum, neg_neg]
  exact isRoot_subsetTracePoly (roots.le_of_dvd hR.ne_zero hg)

/-- Monicity retains the next coefficient under reduction, including
reduction modulo primes dividing other coefficients. -/
theorem nextCoeff_map_of_monic {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (φ : A →+* B) {f : A[X]} (hf : f.Monic) :
    (f.map φ).nextCoeff = φ f.nextCoeff := by
  simp only [nextCoeff, hf.natDegree_map φ]
  split <;> simp [coeff_map]

/-- Evaluation in the parameter commutes with reduction, even when the
ring homomorphism is not injective. -/
theorem family_reduction_congr {A B : Type*} [CommRing A] [CommRing B]
    (P : A[X][X]) (φ : A →+* B) {t u : A} (htu : φ t = φ u) :
    (P.map (evalRingHom t)).map φ = (P.map (evalRingHom u)).map φ := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  apply ringHom_ext
  · intro a; simp
  · simpa using htu

/-- The specialization step of Proposition 2.11, with arbitrary base
ring and residue field. Taking absolute values or signs of parameter
differences is unnecessary in this formulation. -/
theorem trace_at_special_fiber {A K : Type*} [CommRing A] [Field K]
    (P : A[X][X]) (c : A[X]) (φ : A →+* K) {t u : A} (htu : φ t = φ u)
    (k : ℕ) {f R : A[X]} (hf : f.Monic) (hR : R.Monic)
    (hfactor : f ∣ P.map (evalRingHom t)) (hfiber : P.map (evalRingHom u) = X^k * R)
    (hsplit : (R.map φ).Splits) :
    let d : ℕ := f.natDegree
    let z := -f.nextCoeff - d*c.eval t
    (subsetTracePoly (R.map φ).roots).IsRoot (φ (z + d*c.eval u)) := by
  have hc : φ (c.eval t) = φ (c.eval u) := by
    rw [← eval₂_at_apply, ← eval₂_at_apply, htu]
  have hdiv := map_dvd φ hfactor
  rw [family_reduction_congr P φ htu, hfiber] at hdiv
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X] at hdiv
  have h := residual_subset_trace k (hR.map φ) hsplit (hf.map φ) hdiv
  rw [nextCoeff_map_of_monic φ hf] at h
  dsimp
  simpa [map_add, map_sub, map_neg, map_mul, hc] using h

end Laguerre
