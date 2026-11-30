import Laguerre.RungeArithmeticPrimes
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Degree-one primes and unramified specialization

For a finite Galois action on a ring over `ℚ`, assume the inertia group at
the chosen prime is trivial. A prime in an intermediate fixed ring has
residue degree one exactly when the relevant decomposition group lies in
the subgroup defining that ring. Allowing all primes in the fiber gives
containment in a conjugate, equivalently a fixed point on the coset space.

All the prime ideals, residue degrees, inertia groups and decomposition
groups here are Mathlib's ring-theoretic constructions. The key arithmetic
step combines the decomposition-group order formula with multiplicativity
of residue degrees in a tower. Characteristic zero of the residue fields
follows from the specified `ℚ`-algebra structure.

These results prove the prime-ideal form of the specialization criterion.
They do not provide an effective Runge bound or identify the prime fibers
with a particular projective-curve model.
-/

namespace Laguerre.Effective

open MulAction
open scoped Pointwise

section Inertia

variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B]

/-- Trivial inertia is preserved by conjugating the prime. -/
theorem inertia_eq_bot_smul (Q : Ideal B) (hI : Q.inertia G = ⊥) (g : G) :
    (g • Q).inertia G = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro s hs
  have hc : g⁻¹ * s * g ∈ Q.inertia G := by
    intro x
    apply (Ideal.smul_mem_pointwise_smul_iff (a := g)).mp
    simpa only [Submodule.mem_toAddSubgroup, smul_sub, mul_smul, smul_inv_smul] using
      hs (g • x)
  have hc' : g⁻¹ * s * g = 1 := by simpa only [hI, Subgroup.mem_bot] using hc
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right, mul_inv_cancel, one_mul,
    mul_one] using congrArg (fun x : G ↦ g * x * g⁻¹) hc'

private theorem inertia_subgroup_eq_bot (Q : Ideal B) (hI : Q.inertia G = ⊥)
    (H : Subgroup G) : Q.inertia H = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro h hh
  apply Subtype.ext
  change (h : G) = 1
  have hh' : (h : G) ∈ Q.inertia G := hh
  simpa only [hI, Subgroup.mem_bot] using hh'

end Inertia

section QuotientAutomorphisms

variable (A B G : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
  [Algebra.IsInvariant A B G]
  (p : Ideal A) (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]

/-- With trivial inertia, the decomposition group is the actual
automorphism group of the residue-ring extension. At maximal ideals these
quotients are the residue fields. -/
noncomputable def unramifiedDecompositionEquivQuotientAut (hI : Q.inertia G = ⊥) :
    stabilizer G Q ≃* Gal((B ⧸ Q)/(A ⧸ p)) :=
  MulEquiv.ofBijective (Ideal.Quotient.stabilizerHom Q p G) ⟨by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [Ideal.Quotient.ker_stabilizerHom]
    exact inertia_subgroup_eq_bot Q hI (stabilizer G Q),
    Ideal.Quotient.stabilizerHom_surjective G p Q⟩

/-- This isomorphism acts by reducing the original automorphism modulo the
prime; it therefore preserves the actual specialization action. -/
@[simp] theorem unramifiedDecompositionEquivQuotientAut_apply
    (hI : Q.inertia G = ⊥) (d : stabilizer G Q) (b : B) :
    unramifiedDecompositionEquivQuotientAut A B G p Q hI d (Ideal.Quotient.mk Q b) =
      Ideal.Quotient.mk Q ((d : G) • b) := rfl

end QuotientAutomorphisms

section ResidueDegree

variable (A B C G : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℚ A] [Algebra A B] [Algebra A C] [Algebra C B]
  [IsScalarTower A C B] [Group G] [Finite G] [MulSemiringAction G B]
  [IsGaloisGroup G A B] (H : Subgroup G) [IsGaloisGroup H C B]
  (p : Ideal A) (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]

include p in
/-- At a prime with trivial inertia, residue degree one in an intermediate
invariant ring is equivalent to containment of the decomposition group. -/
theorem inertiaDeg_under_eq_one_iff_stabilizer_le (hI : Q.inertia G = ⊥) :
    (Q.under C).inertiaDeg A = 1 ↔ stabilizer G Q ≤ H := by
  have : p.IsPrime := Ideal.isPrime_of_liesOver Q p
  have : CharZero p.ResidueField := charZero_of_injective_ringHom
    (((algebraMap A p.ResidueField).comp (algebraMap ℚ A)).injective)
  have : CharZero (Q.under C).ResidueField := charZero_of_injective_ringHom
    ((((algebraMap C (Q.under C).ResidueField).comp (algebraMap A C)).comp
      (algebraMap ℚ A)).injective)
  have hDG : Nat.card (stabilizer G Q) = Q.inertiaDeg A := by
    simpa only [hI, Subgroup.card_bot, one_mul] using
      Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := G) p Q
  have hDH : Nat.card (stabilizer H Q) = Q.inertiaDeg C := by
    simpa only [inertia_subgroup_eq_bot Q hI H, Subgroup.card_bot, one_mul] using!
      Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := H) (Q.under C) Q
  have hmul : Nat.card (stabilizer G Q) =
      (Q.under C).inertiaDeg A * Nat.card (stabilizer H Q) := by
    rw [hDG, hDH]
    exact Ideal.inertiaDeg_tower (R := A) (Q.under C) Q
  let f : stabilizer H Q → stabilizer G Q := fun h ↦ ⟨(h.1 : G), h.2⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : stabilizer G Q ↦ (z : G)) hxy
  have hsurj : Function.Surjective f ↔ stabilizer G Q ≤ H := by
    constructor
    · intro hf g hg
      obtain ⟨h, hh⟩ := hf ⟨g, hg⟩
      have he : (h.1 : G) = g := congrArg Subtype.val hh
      exact he ▸ h.1.2
    · intro h g
      exact ⟨⟨⟨g.1, h g.2⟩, g.2⟩, rfl⟩
  have hcard : Nat.card (stabilizer H Q) = Nat.card (stabilizer G Q) ↔
      stabilizer G Q ≤ H := by
    constructor
    · intro hc
      exact hsurj.mp ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, hc⟩).2
    · intro h
      exact Nat.card_eq_of_bijective f ⟨hinj, hsurj.mpr h⟩
  constructor
  · intro hf
    apply hcard.mp
    simpa only [hf, one_mul] using hmul.symm
  · intro h
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := stabilizer H Q))
    calc
      (Q.under C).inertiaDeg A * Nat.card (stabilizer H Q) =
          Nat.card (stabilizer G Q) := hmul.symm
      _ = 1 * Nat.card (stabilizer H Q) := by rw [one_mul, hcard.mpr h]

end ResidueDegree

section ConjugateSubgroups

variable {G X : Type*} [Group G] [MulAction G X]

private theorem stabilizer_inv_smul_le_iff (H : Subgroup G) (x : X) (g : G) :
    stabilizer G (g⁻¹ • x) ≤ H ↔
      stabilizer G x ≤ H.map (MulAut.conj g).toMonoidHom := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_le_iff_le_comap,
    Subgroup.comap_equiv_eq_map_symm']
  have he : (MulAut.conj g⁻¹).symm = MulAut.conj g := by
    ext h
    simp only [MulAut.conj_symm_apply, inv_inv, MulAut.conj_apply]
  rw [he]

end ConjugateSubgroups

section FixedSubalgebra

variable (A B G : Type*) [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra A B]
  [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
  (H : Subgroup G) (p : Ideal A) (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]

/-- For trivial inertia, an actual prime of residue degree one in the
fixed subalgebra exists precisely when the decomposition group is contained
in a conjugate of the defining subgroup. -/
theorem exists_degreeOne_prime_fixedAlgebra_iff (hI : Q.inertia G = ⊥) :
    (∃ P : p.primesOver (FixedPoints.subalgebra A B H), P.1.inertiaDeg A = 1) ↔
      ∃ g : G, stabilizer G Q ≤ H.map (MulAut.conj g).toMonoidHom := by
  let C := FixedPoints.subalgebra A B H
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨g, hg⟩ := contractedConjugatePrime_surjective A B C G H p Q P
    have hf : ((g⁻¹ • Q).under C).inertiaDeg A = 1 := by
      change (contractedConjugatePrime A B C G p Q g).1.inertiaDeg A = 1
      rw [hg]
      exact hP
    refine ⟨g, (stabilizer_inv_smul_le_iff H Q g).mp ?_⟩
    exact (inertiaDeg_under_eq_one_iff_stabilizer_le A B C G H p (g⁻¹ • Q)
      (inertia_eq_bot_smul Q hI g⁻¹)).mp hf
  · rintro ⟨g, hg⟩
    refine ⟨contractedConjugatePrime A B C G p Q g, ?_⟩
    change ((g⁻¹ • Q).under C).inertiaDeg A = 1
    exact (inertiaDeg_under_eq_one_iff_stabilizer_le A B C G H p (g⁻¹ • Q)
      (inertia_eq_bot_smul Q hI g⁻¹)).mpr
        ((stabilizer_inv_smul_le_iff H Q g).mpr hg)

/-- The arithmetic fixed-coset criterion: in the unramified fiber, residue
degree one in the fixed ring is equivalent to a fixed point of the
decomposition group on the coset space. -/
theorem exists_degreeOne_prime_iff_fixed_coset (hI : Q.inertia G = ⊥) :
    (∃ P : p.primesOver (FixedPoints.subalgebra A B H), P.1.inertiaDeg A = 1) ↔
      ∃ x : G ⧸ H, ∀ d : stabilizer G Q, d • x = x := by
  rw [exists_degreeOne_prime_fixedAlgebra_iff A B G H p Q hI]
  exact (fixed_coset_iff (stabilizer G Q) H).symm

end FixedSubalgebra

section IntegralClosure

variable (A K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]

/-- The arithmetic orbit correspondence for the integral closure in an
actual finite Galois field extension. Its group action and invariant-ring
property are constructed from that extension. -/
noncomputable def integralClosurePrimesEquivDecompositionOrbits
    (H : Subgroup Gal(L/K)) (p : Ideal A) (Q : Ideal (integralClosure A L))
    [Q.IsPrime] [Q.LiesOver p] :
    p.primesOver (FixedPoints.subalgebra A (integralClosure A L) H) ≃
      orbitRel.Quotient (stabilizer Gal(L/K) Q) (Gal(L/K) ⧸ H) := by
  letI : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)
  letI : IsGaloisGroup Gal(L/K) A (integralClosure A L) :=
    IsGaloisGroup.of_isFractionRing Gal(L/K) A (integralClosure A L) K L
  exact fixedAlgebraPrimesEquivDecompositionOrbits A (integralClosure A L) Gal(L/K) H p Q

/-- The degree-one specialization criterion in the actual integral
closure of a characteristic-zero Galois extension. -/
theorem integralClosure_exists_degreeOne_prime_iff_fixed_coset [Algebra ℚ A]
    (H : Subgroup Gal(L/K)) (p : Ideal A) (Q : Ideal (integralClosure A L))
    [Q.IsPrime] [Q.LiesOver p] (hI : Q.inertia Gal(L/K) = ⊥) :
    (∃ P : p.primesOver (FixedPoints.subalgebra A (integralClosure A L) H),
      P.1.inertiaDeg A = 1) ↔
    ∃ x : Gal(L/K) ⧸ H, ∀ d : stabilizer Gal(L/K) Q, d • x = x := by
  have : IsFractionRing (integralClosure A L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)
  have : IsGaloisGroup Gal(L/K) A (integralClosure A L) :=
    IsGaloisGroup.of_isFractionRing Gal(L/K) A (integralClosure A L) K L
  exact exists_degreeOne_prime_iff_fixed_coset A (integralClosure A L) Gal(L/K) H p Q hI

end IntegralClosure

end Laguerre.Effective
