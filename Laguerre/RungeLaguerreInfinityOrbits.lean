import Laguerre.RungeLaguerreInfinityPrime
import Laguerre.RungeArithmeticFixedField
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Multiple arithmetic infinity primes in the actual fixed field

The canonical generic Galois group is identified with the full symmetric
group through the constructed infinity root labels. Transport of coset
orbits and the prime/place stabilizer identity then gives multiple primes
above `S⁻¹=0` in the integral closure in every transitive fixed field whose
subgroup does not contain the alternating group.
-/

noncomputable section
namespace Laguerre.RungeInfinity
open Polynomial MulAction
open scoped Classical Pointwise

theorem rootAction_surjective {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (rootAction (by omega : 0 < n)) := by
  let hpos : 0 < n := by omega
  have hsep : (genericLaguerrePolynomial ℚ n).Separable :=
    (Effective.generic_irreducible (K := ℚ) hpos).separable
  let : IsGalois Base (GenericField n) := IsGalois.of_separable_splitting_field hsep
  have hfull := generic_galois_image_eq_top ℚ (GenericField n) hn
    (Polynomial.SplittingField.splits (genericLaguerrePolynomial ℚ n))
  intro σ
  let e := nodesEquivCanonicalRoots hpos
  obtain ⟨g, hg⟩ : e.permCongrHom σ ∈
      (MulAction.toPermHom (Gal(GenericField n / Base)) (CanonicalRoots n)).range := by
    rw [hfull]
    trivial
  refine ⟨g, ?_⟩
  change e.symm.permCongrHom
    (MulAction.toPermHom (Gal(GenericField n / Base)) (CanonicalRoots n) g) = σ
  rw [hg, ← Equiv.permCongrHom_symm]
  exact e.permCongrHom.symm_apply_apply σ

/-- The full symmetric action is an isomorphism of the actual generic
Galois group, expressed in the actual Hermite labels. -/
def rootActionEquiv {n : ℕ} (hn : 2 ≤ n) :
    Gal(GenericField n / Base) ≃* Equiv.Perm (Nodes n) :=
  MulEquiv.ofBijective (rootAction (by omega : 0 < n))
    ⟨rootAction_injective _, rootAction_surjective hn⟩

section OrbitTransport

variable {G G' : Type*} [Group G] [Group G']

private def cosetEquiv (e : G ≃* G') (H : Subgroup G) :
    G ⧸ H ≃ G' ⧸ H.map e.toMonoidHom :=
  Quotient.congr e.toEquiv (fun a b => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change a⁻¹ * b ∈ H ↔ (e a)⁻¹ * e b ∈ H.map e.toMonoidHom
    rw [← map_inv, ← map_mul]
    exact (Subgroup.mem_map_iff_mem e.injective).symm)

private theorem cosetEquiv_smul (e : G ≃* G') (H : Subgroup G) (g : G) (x : G ⧸ H) :
    cosetEquiv e H (g • x) = e g • cosetEquiv e H x := by
  induction x using Quotient.inductionOn' with
  | h a =>
    change (QuotientGroup.mk (e (g * a)) : G' ⧸ H.map e.toMonoidHom) =
      QuotientGroup.mk (e g * e a)
    rw [map_mul]

/-- Transport of the decomposition-orbit set under a genuine group isomorphism. -/
def cosetOrbitEquiv (e : G ≃* G') (D H : Subgroup G) :
    orbitRel.Quotient D (G ⧸ H) ≃
      orbitRel.Quotient (D.map e.toMonoidHom) (G' ⧸ H.map e.toMonoidHom) :=
  Quotient.congr (cosetEquiv e H) (fun x y => by
    change (∃ g : D, g • y = x) ↔
      ∃ g : D.map e.toMonoidHom, g • cosetEquiv e H y = cosetEquiv e H x
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨⟨e g.val, ⟨g.val, g.property, rfl⟩⟩, ?_⟩
      change e g.val • cosetEquiv e H y = cosetEquiv e H x
      rw [← cosetEquiv_smul]
      exact congrArg (cosetEquiv e H) hg
    · rintro ⟨g, hg⟩
      obtain ⟨a, ha, hea⟩ := g.property
      change e a = g.val at hea
      refine ⟨⟨a, ha⟩, (cosetEquiv e H).injective ?_⟩
      change cosetEquiv e H (a • y) = cosetEquiv e H x
      rw [cosetEquiv_smul, hea]
      exact hg)

end OrbitTransport

/-- The full arithmetic infinity conclusion: multiple actual primes of
the integral closure in the intermediate fixed field, with no assumed
decomposition group or ramification cycle type. -/
theorem multiple_infinity_primes {n : ℕ} (hn : 5 ≤ n)
    (H : Subgroup (Gal(GenericField n / Base)))
    [MulAction.IsPretransitive (H.map (rootAction (by omega : 0 < n))) (Nodes n)]
    (hmiss : ¬ alternatingGroup (Nodes n) ≤ H.map (rootAction (by omega : 0 < n))) :
    1 < Nat.card (inverseParameterPrime.primesOver
      (integralClosure InfinityRing (IntermediateField.fixedField H))) := by
  let hpos : 0 < n := by omega
  have hsep : (genericLaguerrePolynomial ℚ n).Separable :=
    (Effective.generic_irreducible (K := ℚ) hpos).separable
  let : IsGalois Base (GenericField n) := IsGalois.of_separable_splitting_field hsep
  rw [Effective.card_primesOver_fixedField_eq_orbits InfinityRing Base (GenericField n)
    H inverseParameterPrime (infinityPrime hpos)]
  rw [Nat.card_congr (cosetOrbitEquiv (rootActionEquiv (by omega : 2 ≤ n))
    (MulAction.stabilizer (Gal(GenericField n / Base)) (infinityPrime hpos)) H)]
  rw [primeStabilizer_eq_decomposition]
  exact multiple_arithmetic_orbits hn (H.map (rootAction hpos)) hmiss

/-- Every arithmetic infinity prime has local degree strictly below the
degree of the cover. This is the strict dimension inequality for Runge jets. -/
theorem infinity_local_degree_lt {n : ℕ} (hn : 5 ≤ n)
    (H : Subgroup (Gal(GenericField n / Base)))
    [MulAction.IsPretransitive (H.map (rootAction (by omega : 0 < n))) (Nodes n)]
    (hmiss : ¬ alternatingGroup (Nodes n) ≤ H.map (rootAction (by omega : 0 < n)))
    (P : inverseParameterPrime.primesOver
      (integralClosure InfinityRing (IntermediateField.fixedField H))) :
    P.val.ramificationIdx InfinityRing * P.val.inertiaDeg InfinityRing <
      Module.finrank Base (IntermediateField.fixedField H) := by
  let M := IntermediateField.fixedField H
  let B := integralClosure InfinityRing M
  let : Module.Finite InfinityRing B := IsIntegralClosure.finite InfinityRing Base M B
  let : Module.Free InfinityRing B := IsIntegralClosure.module_free InfinityRing Base M B
  let : Fintype (inverseParameterPrime.primesOver B) :=
    (Algebra.QuasiFinite.finite_primesOver inverseParameterPrime).fintype
  have hcard : 1 < Fintype.card (inverseParameterPrime.primesOver B) := by
    rw [← Nat.card_eq_fintype_card]
    exact multiple_infinity_primes hn H hmiss
  obtain ⟨Q, hQ⟩ := Fintype.exists_ne_of_one_lt_card hcard P
  let f : inverseParameterPrime.primesOver B → ℕ :=
    fun q => q.val.ramificationIdx InfinityRing * q.val.inertiaDeg InfinityRing
  have hQpos : 0 < f Q :=
    Nat.mul_pos (Q.val.ramificationIdx_pos InfinityRing) (Q.val.inertiaDeg_pos InfinityRing)
  have hrest : 0 < ∑ q ∈ Finset.univ.erase P, f q :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨Q, Finset.mem_erase.mpr
      ⟨hQ, Finset.mem_univ Q⟩, hQpos⟩
  have hlt : f P < ∑ q, f q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P)]
    omega
  have hsum := Ideal.sum_ramification_inertia_eq_finrank inverseParameterPrime B
  rw [IsIntegralClosure.rank InfinityRing Base M B] at hsum
  exact hlt.trans_eq hsum

end Laguerre.RungeInfinity
