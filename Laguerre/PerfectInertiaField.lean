import Laguerre.InertiaField

/-!
# The inertia fixed field over perfect residue fields

The unramified fixed-field argument does not require a finite residue
field. The residue fields at the two relevant base primes need only be
perfect, as in the cardinality theorem for inertia. This version applies
in particular to characteristic-zero function fields and is intended for
the generic Laguerre cover.
-/

noncomputable section
namespace Laguerre.InertiaField
open MulAction Pointwise Ideal

variable (A K L : Type*) {B : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing A] [CommRing B] [Algebra A B] {p : Ideal A} (P : Ideal B) [P.LiesOver p]
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [IsScalarTower A B L] [IsFractionRing B L]
  [MulSemiringAction Gal(L/K) B] [SMulDistribClass Gal(L/K) B L]
  (E R : Type*) [Field E] [Algebra E L] [IsInertiaField K L P E] [CommRing R]
  [Algebra R E] [IsFractionRing R E] [Algebra R B] [Algebra R L]
  [IsScalarTower R E L] [IsScalarTower R B L]
  (q : Ideal R) [P.LiesOver q]
  [IsGalois K L] [IsDedekindDomain A] [IsDedekindDomain B]
  [Module.Finite A B] [Module.IsTorsionFree A B]
  [Algebra A R] [Module.Finite A R] [IsScalarTower A R B]
  [IsDedekindDomain R] [q.LiesOver p]
  [FiniteDimensional K L] [q.IsMaximal] [P.IsMaximal]
  [p.IsPrime] [PerfectField p.ResidueField] [PerfectField q.ResidueField]

omit [q.LiesOver p] in
include K L E P in
/-- Replacing the base field by the inertia fixed field preserves the
top ramification index when the relevant residue fields are perfect. -/
theorem ramificationIdxIn_eq_of_perfect :
    ramificationIdxIn q B=p.ramificationIdxIn B := by
  have : Module.Finite R B := Module.Finite.right A R B
  have : Module.IsTorsionFree R B := by
    rw [Module.isTorsionFree_iff_faithfulSMul]
    apply Algebra.IsAlgebraic.faithfulSMul_tower_top A
  have : IsGaloisGroup Gal(L/K) A B := .of_isFractionRing _ _ _ K L
  have : IsGaloisGroup (P.inertia Gal(L/K)) R B := .of_isFractionRing _ _ _ E L
  calc
    ramificationIdxIn q B = Nat.card (P.inertia (P.inertia Gal(L/K))) :=
      (card_inertia_eq_ramificationIdxIn (G:=P.inertia Gal(L/K)) q P).symm
    _ = Nat.card (P.inertia Gal(L/K)) := by rw [relative_inertia_eq_top]; simp
    _ = p.ramificationIdxIn B := card_inertia_eq_ramificationIdxIn (G:=Gal(L/K)) p P

include K L E P in
/-- The inertia fixed field is unramified over its original base at the
selected prime, without a finite-residue-field assumption. -/
theorem ramificationIdx_eq_one_of_perfect (hp:p≠⊥) : q.ramificationIdx A=1 := by
  have : Module.Finite R B := Module.Finite.right A R B
  have : Module.IsTorsionFree R B := by
    rw [Module.isTorsionFree_iff_faithfulSMul]
    apply Algebra.IsAlgebraic.faithfulSMul_tower_top A
  have : Module.IsTorsionFree A R := Module.IsTorsionFree.of_faithfulSMul _ _ B
  have : IsGaloisGroup Gal(L/K) A B := .of_isFractionRing _ _ _ K L
  have : IsGaloisGroup (P.inertia Gal(L/K)) R B := .of_isFractionRing _ _ _ E L
  have hq : q≠⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp q
  have h := ramificationIdx_tower (R:=A) q P
  rwa [←ramificationIdxIn_eq_ramificationIdx q P (P.inertia Gal(L/K)),
    ramificationIdxIn_eq_of_perfect A K L (p:=p) P E R q,
    ramificationIdxIn_eq_ramificationIdx p P Gal(L/K),
    right_eq_mul₀ (ramificationIdx_pos P A).ne'] at h

end Laguerre.InertiaField
