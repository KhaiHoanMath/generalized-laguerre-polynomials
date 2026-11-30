import Laguerre.Effective
import Mathlib.RingTheory.Invariant.Basic

/-!
# Prime ideals in intermediate invariant rings

Let a finite group `G` act on a commutative ring `B`, with invariant ring `A`.
Fix a prime `Q` of `B` over a prime `p` of `A`, and let `D` be its stabilizer.
For a subgroup `H`, contraction of `g⁻¹ • Q` to the actual fixed subalgebra
`Bᴴ` identifies its primes over `p` with `D ∖ G / H`, and hence with the
`D`-orbits on `G / H`.

The proof uses lying over and transitivity of the action on primes in an
invariant extension. In particular, the correspondence is proved for prime
ideals; it is not a hypothesis about a separately specified set of places.
The cardinality corollaries transfer the finite-group criteria in
`Laguerre.Effective` to these arithmetic prime fibers.

For the Runge application one must additionally identify these fibers with
the closed points above infinity on the intermediate projective curves,
prove the specialization criterion, and supply effective integral-point
bounds. Those geometric and effective statements are not asserted here.
-/

namespace Laguerre.Effective

open MulAction
open scoped Pointwise

section IntermediateInvariantRing

variable (A B C G : Type*) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
  [FaithfulSMul C B] [Group G] [Finite G] [MulSemiringAction G B]
  [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  (H : Subgroup G) [SMulCommClass H C B] [Algebra.IsInvariant C B H]
  (p : Ideal A) (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]

/-- The prime of the intermediate ring obtained by contracting a conjugate
of the chosen prime. The inverse gives the convention `D ∖ G / H`. -/
def contractedConjugatePrime (g : G) : p.primesOver C :=
  ⟨(g⁻¹ • Q).under C, inferInstance, inferInstance⟩

include H in
omit [SMulCommClass H C B] in
/-- Every prime of the intermediate invariant ring above `p` is a
contraction of a conjugate of `Q`. -/
theorem contractedConjugatePrime_surjective :
    Function.Surjective (contractedConjugatePrime A B C G p Q) := by
  classical
  have : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral C B H
  intro R
  let R' : R.1.primesOver B := Classical.choice inferInstance
  have : R'.1.LiesOver p := Ideal.LiesOver.trans R'.1 R.1 p
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G Q R'.1
    ((Q.over_def p).symm.trans (R'.1.over_def p))
  refine ⟨g⁻¹, Subtype.ext ?_⟩
  change ((g⁻¹)⁻¹ • Q).under C = R.1
  rw [inv_inv, ← hg]
  exact (R'.1.over_def R.1).symm

omit [FaithfulSMul C B] [Algebra.IsInvariant A B G] in
/-- Two conjugates contract to the same prime precisely when their
parameters belong to the same decomposition-group double coset. -/
theorem contractedConjugatePrime_eq_iff (a b : G) :
    contractedConjugatePrime A B C G p Q a =
      contractedConjugatePrime A B C G p Q b ↔
    ∃ d ∈ stabilizer G Q, ∃ h ∈ H, b = d * a * h := by
  constructor
  · intro hab
    have hab' : (a⁻¹ • Q).under C = (b⁻¹ • Q).under C :=
      congrArg Subtype.val hab
    obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq C B H
      (a⁻¹ • Q) (b⁻¹ • Q) hab'
    change b⁻¹ • Q = (h : G) • (a⁻¹ • Q) at hh
    have hd : b * (h : G) * a⁻¹ ∈ stabilizer G Q := by
      change (b * (h : G) * a⁻¹) • Q = Q
      rw [mul_smul, mul_smul, ← hh, smul_inv_smul]
    exact ⟨b * (h : G) * a⁻¹, hd, (h : G)⁻¹, H.inv_mem h.2,
      by simp [mul_assoc]⟩
  · rintro ⟨d, hd, h, hh, rfl⟩
    apply Subtype.ext
    change (a⁻¹ • Q).under C = ((d * a * h)⁻¹ • Q).under C
    have hd' : d⁻¹ • Q = Q := (stabilizer G Q).inv_mem hd
    rw [mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, hd']
    exact (Ideal.under_smul C (a⁻¹ • Q) (⟨h⁻¹, H.inv_mem hh⟩ : H)).symm

/-- Actual prime ideals of an intermediate invariant ring are parametrized
by double cosets of the stabilizer of a prime above them. -/
noncomputable def decompositionDoubleCosetsEquivPrimesOver :
    DoubleCoset.Quotient (stabilizer G Q : Set G) H ≃ p.primesOver C := by
  let f := contractedConjugatePrime A B C G p Q
  have heq : DoubleCoset.setoid (stabilizer G Q : Set G) H = Setoid.ker f := by
    ext a b
    rw [DoubleCoset.rel_iff]
    exact (contractedConjugatePrime_eq_iff A B C G H p Q a b).symm
  exact (Quotient.congrRight (Setoid.ext_iff.mp heq)).trans
    (Setoid.quotientKerEquivOfSurjective f
      (contractedConjugatePrime_surjective A B C G H p Q))

end IntermediateInvariantRing

section FixedSubalgebra

variable (A B G : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
  [Algebra.IsInvariant A B G]
  (H : Subgroup G) (p : Ideal A) (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]

/-- The prime fiber in the actual `H`-fixed subalgebra is equivalent to the
orbits of the actual decomposition group on `G / H`. No orbit correspondence
or invariant-ring characterization is assumed for this fixed subalgebra. -/
noncomputable def fixedAlgebraPrimesEquivDecompositionOrbits :
    p.primesOver (FixedPoints.subalgebra A B H) ≃
      orbitRel.Quotient (stabilizer G Q) (G ⧸ H) := by
  letI : Algebra.IsInvariant (FixedPoints.subalgebra A B H) B H :=
    ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  exact (decompositionDoubleCosetsEquivPrimesOver A B
    (FixedPoints.subalgebra A B H) G H p Q).symm.trans
      (doubleCosetEquivOrbits (stabilizer G Q) H)

include Q in
/-- Prime fibers in intermediate invariant rings of a finite group action
are finite. -/
theorem finite_primesOver_fixedAlgebra :
    Finite (p.primesOver (FixedPoints.subalgebra A B H)) :=
  Finite.of_equiv (orbitRel.Quotient (stabilizer G Q) (G ⧸ H))
    (fixedAlgebraPrimesEquivDecompositionOrbits A B G H p Q).symm

/-- The arithmetic prime-fiber count equals the decomposition-group orbit
count. In particular, residue-field conjugates are counted together. -/
theorem card_primesOver_fixedAlgebra_eq_orbits :
    Nat.card (p.primesOver (FixedPoints.subalgebra A B H)) =
      Nat.card (orbitRel.Quotient (stabilizer G Q) (G ⧸ H)) :=
  Nat.card_congr (fixedAlgebraPrimesEquivDecompositionOrbits A B G H p Q)

/-- The numerical index bound gives more than `k` distinct prime ideals
above `p` in the intermediate fixed ring. -/
theorem card_primesOver_fixedAlgebra_gt_of_index_gt {k : ℕ}
    (h : Nat.card (stabilizer G Q) * k < H.index) :
    k < Nat.card (p.primesOver (FixedPoints.subalgebra A B H)) := by
  rw [card_primesOver_fixedAlgebra_eq_orbits A B G H p Q]
  apply orbitCount_gt_of_card_gt
  simpa only [Subgroup.index_eq_card] using h

/-- A divisor of the subgroup index absent from the decomposition-group
order forces at least two distinct prime ideals in the intermediate ring. -/
theorem one_lt_card_primesOver_fixedAlgebra_of_dvd {r : ℕ}
    (hindex : r ∣ H.index) (hdecomp : ¬ r ∣ Nat.card (stabilizer G Q)) :
    1 < Nat.card (p.primesOver (FixedPoints.subalgebra A B H)) := by
  rw [card_primesOver_fixedAlgebra_eq_orbits A B G H p Q]
  apply one_lt_orbitCount_of_dvd _ _ _ hdecomp
  simpa only [Subgroup.index_eq_card] using hindex

end FixedSubalgebra

end Laguerre.Effective
