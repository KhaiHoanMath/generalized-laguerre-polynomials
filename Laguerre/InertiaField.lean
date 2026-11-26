import Mathlib.NumberTheory.RamificationInertia.HilbertTheory

/-!
# Unramifiedness of the inertia fixed field

The inertia subgroup acts trivially on the residue field by definition.
When the base field is replaced by its inertia fixed field, the relative
inertia subgroup is therefore the whole Galois group. Its cardinality
recovers the original ramification index, and multiplicativity in towers
shows that the inertia fixed field is unramified at the selected prime.
-/

noncomputable section
namespace Laguerre.InertiaField
open MulAction Pointwise Ideal

variable (A K L : Type*) {B : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing A] [CommRing B] [Algebra A B] {p : Ideal A} (P : Ideal B) [P.LiesOver p]
  [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [IsScalarTower A B L] [IsFractionRing B L]
  [MulSemiringAction Gal(L/K) B] [SMulDistribClass Gal(L/K) B L]
  (E 𝓞E : Type*) [Field E] [Algebra E L] [IsInertiaField K L P E] [CommRing 𝓞E]
  [Algebra 𝓞E E] [IsFractionRing 𝓞E E] [Algebra 𝓞E B] [Algebra 𝓞E L]
  [IsScalarTower 𝓞E E L] [IsScalarTower 𝓞E B L]
  (𝓟E : Ideal 𝓞E) [hE : P.LiesOver 𝓟E]

omit [Algebra B L] [IsFractionRing B L] [SMulDistribClass Gal(L/K) B L] in
/-- Restricting the action to the inertia subgroup makes its relative
inertia subgroup the entire acting group. -/
theorem relative_inertia_eq_top : P.inertia (P.inertia Gal(L/K)) = ⊤ := by
  ext σ
  simp only [Subgroup.mem_top, iff_true]
  exact P.coe_mem_inertia.mp σ.property

include K L E in
/-- The chosen prime is the unique prime above its contraction to the
inertia fixed field. -/
theorem primesOver_eq_singleton [hP : P.IsPrime] [Finite (P.inertia Gal(L/K))]
    [IsIntegrallyClosed 𝓞E] [Algebra.IsIntegral 𝓞E B] :
    primesOver 𝓟E B = {P} := by
  have := IsGaloisGroup.of_isFractionRing (P.inertia Gal(L/K)) 𝓞E B E L
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hP,hE⟩,?_⟩
  rintro Q ⟨_,_⟩
  obtain ⟨σ,rfl⟩ := exists_smul_eq_of_isGaloisGroup 𝓟E P Q (P.inertia Gal(L/K))
  exact inertia_le_stabilizer (M := Gal(L/K)) P σ.property

variable [IsGalois K L] [IsDedekindDomain A] [IsDedekindDomain B]
  [Module.Finite A B] [Module.IsTorsionFree A B]
  [Algebra A 𝓞E] [Module.Finite A 𝓞E] [IsScalarTower A 𝓞E B]
  [IsDedekindDomain 𝓞E] [𝓟E.LiesOver p]

omit [P.LiesOver p] hE in
include K L E P in
private theorem instances (hp : p ≠ ⊥) :
    Module.Finite 𝓞E B ∧ Module.IsTorsionFree 𝓞E B ∧ Module.IsTorsionFree A 𝓞E ∧
      IsGaloisGroup Gal(L/K) A B ∧ IsGaloisGroup (P.inertia Gal(L/K)) 𝓞E B ∧ 𝓟E ≠ ⊥ := by
  have inst₁ : Module.Finite 𝓞E B := Module.Finite.right A 𝓞E B
  have inst₂ : Module.IsTorsionFree 𝓞E B := by
    rw [Module.isTorsionFree_iff_faithfulSMul]
    apply Algebra.IsAlgebraic.faithfulSMul_tower_top A
  have inst₃ : Module.IsTorsionFree A 𝓞E := Module.IsTorsionFree.of_faithfulSMul _ _ B
  have inst₄ : IsGaloisGroup Gal(L/K) A B := .of_isFractionRing _ _ _ K L
  have inst₅ : IsGaloisGroup (P.inertia Gal(L/K)) 𝓞E B := .of_isFractionRing _ _ _ E L
  exact ⟨inst₁,inst₂,inst₃,inst₄,inst₅,Ideal.ne_bot_of_liesOver_of_ne_bot hp 𝓟E⟩

variable [FiniteDimensional K L] [Ring.HasFiniteQuotients A]
  [Ring.HasFiniteQuotients 𝓞E] [𝓟E.IsMaximal] [P.IsMaximal]

attribute [local instance] Ideal.Quotient.field

include K L E P in
/-- Passing from the base field to the inertia fixed field leaves the
ramification index of the top prime unchanged. -/
theorem ramificationIdxIn_eq (hp : p ≠ ⊥) :
    ramificationIdxIn 𝓟E B = p.ramificationIdxIn B := by
  obtain ⟨_,_,_,_,_,h𝓟⟩ := instances A K L P E 𝓞E 𝓟E hp
  have : p.IsMaximal := over_def P p ▸ Ideal.IsMaximal.under A P
  have : Finite (A ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp
  have : Finite (𝓞E ⧸ 𝓟E) := Ring.HasFiniteQuotients.finiteQuotient h𝓟
  calc
    ramificationIdxIn 𝓟E B = Nat.card (P.inertia (P.inertia Gal(L/K))) :=
      (card_inertia_eq_ramificationIdxIn (G := P.inertia Gal(L/K)) 𝓟E P).symm
    _ = Nat.card (P.inertia Gal(L/K)) := by rw [relative_inertia_eq_top]; simp
    _ = p.ramificationIdxIn B := card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p P

include K L E P in
/-- The prime below the chosen top prime is unramified in the inertia
fixed field over the original base field. -/
theorem ramificationIdx_eq_one (hp : p ≠ ⊥) : 𝓟E.ramificationIdx A = 1 := by
  obtain ⟨_,_,_,_,_,_⟩ := instances A K L P E 𝓞E 𝓟E hp
  have h := ramificationIdx_tower (R := A) 𝓟E P
  rwa [← ramificationIdxIn_eq_ramificationIdx 𝓟E P (P.inertia Gal(L/K)),
    ramificationIdxIn_eq A K L P E 𝓞E 𝓟E hp,
    ramificationIdxIn_eq_ramificationIdx p P Gal(L/K),
    right_eq_mul₀ (ramificationIdx_pos P A).ne'] at h

end Laguerre.InertiaField
