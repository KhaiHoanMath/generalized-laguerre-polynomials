import Laguerre.GenericGalois
import Laguerre.Laurent

/-!
# No proper intermediate field in the generic root extension

The proved generic two-transitivity makes a root stabilizer maximal.
The finite Galois correspondence then shows that adjoining one generic
root gives an atom in the lattice of intermediate fields. This is the
field-theoretic obstruction used in interpolation arguments; extracting
a proper intermediate field from a jet relation is a separate step.
-/

noncomputable section
namespace Laguerre
open Polynomial MulAction IntermediateField
open scoped Classical

/-- Fixing the simple root extension is exactly stabilizing that root. -/
theorem fixingSubgroup_root_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : K[X]) (x : p.rootSet L) :
    (IntermediateField.adjoin K {(x : L)}).fixingSubgroup =
      MulAction.stabilizer Gal(L / K) x := by
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    apply Subtype.val_injective
    exact hg x (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))
  · intro hg
    change ∀ y ∈ IntermediateField.adjoin K {(x : L)}, g • y = y
    rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact congrArg Subtype.val hg

/-- In a finite Galois splitting extension, a primitive action on a
nontrivial root set makes each simple root extension an atom. -/
theorem isAtom_root_adjoin_of_preprimitive
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : K[X]) [Nontrivial (p.rootSet L)]
    [IsPreprimitive Gal(L / K) (p.rootSet L)] (x : p.rootSet L) :
    IsAtom (IntermediateField.adjoin K {(x : L)}) := by
  have hc := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive
    (G := Gal(L / K)) x
  rw [← fixingSubgroup_root_adjoin p x] at hc
  exact (IsGalois.intermediateFieldEquivSubgroup.isAtom_iff _).mp hc.dual

/-- An atom in the ambient intermediate-field lattice has no proper
intermediate field internally either. -/
theorem intermediateField_eq_bot_or_top_of_atom
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E : IntermediateField K L} (hE : IsAtom E) (T : IntermediateField K E) :
    T = ⊥ ∨ T = ⊤ := by
  rcases hE.le_iff.mp (IntermediateField.lift_le T) with h | h
  · left
    apply IntermediateField.lift_injective E
    simpa only [IntermediateField.lift_bot] using h
  · right
    apply IntermediateField.lift_injective E
    simpa only [IntermediateField.lift_top] using h

/-- The proved Laurent trace obstruction is impossible in an atomic
root extension. It rules out the trace vanishings themselves and does
not assume or assert any finite-jet extraction theorem. -/
theorem not_character_trace_vanishing_of_atom
    {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
    {E : IntermediateField K L} [FiniteDimensional K E]
    (hE : IsAtom E) {f : E} (hf : f ≠ 0) {e : ℕ}
    (he : 1 < e) (hen : e ∣ Module.finrank K E) (hlt : e < Module.finrank K E)
    {ξ : K} (hξ : IsPrimitiveRoot ξ e) :
    ¬ (∀ m, 0 < m → m < Module.finrank K E → ¬ e ∣ m →
      Algebra.trace K E (f ^ m) = 0) := by
  intro ht
  obtain ⟨T, hbot, htop⟩ :=
    Laurent.exists_proper_intermediate_of_traces hf he hen hlt hξ ht
  exact (intermediateField_eq_bot_or_top_of_atom hE T).elim hbot htop

variable (F : Type*) [Field F] [CharZero F]
variable (L : Type*) [Field L] [Algebra (RatFunc F) L]
  [Algebra F[X] L] [IsScalarTower F[X] (RatFunc F) L]
  [FiniteDimensional (RatFunc F) L] [IsGalois (RatFunc F) L]

/-- The generic Laguerre root extension has no nontrivial proper
intermediate field over the rational function field. -/
theorem generic_root_adjoin_isAtom {n : ℕ} (hn : 2 ≤ n)
    (hsplit : ((genericLaguerrePolynomial F n).map
      (algebraMap (RatFunc F) L)).Splits)
    (x : (genericLaguerrePolynomial F n).rootSet L) :
    IsAtom (IntermediateField.adjoin (RatFunc F) {(x : L)}) := by
  have hsep : (genericLaguerrePolynomial F n).Separable :=
    (Effective.generic_irreducible (K := F) (by omega : 0 < n)).separable
  have hcard : Fintype.card ((genericLaguerrePolynomial F n).rootSet L) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hsplit]
    exact natDegree_H _ _
  let : Nontrivial ((genericLaguerrePolynomial F n).rootSet L) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let : IsPreprimitive Gal(L / RatFunc F)
      ((genericLaguerrePolynomial F n).rootSet L) :=
    isPreprimitive_of_is_two_pretransitive (generic_galois_two_pretransitive F L hn hsplit)
  exact isAtom_root_adjoin_of_preprimitive (genericLaguerrePolynomial F n) x

end Laguerre
