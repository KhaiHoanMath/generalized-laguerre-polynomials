import Laguerre.Effective
import PrimeCycleJordan.PCycleJordan

/-!
# The unconditional finite-group criterion for Runge's method

The proved prime-cycle theorem supplies the Jordan hypothesis in the
historical Hermite-inertia orbit criterion. This file concerns finite
permutation groups. It does not assert an effective integral-point bound
or identify an arithmetic decomposition group for a function field.
-/

namespace Laguerre.Effective
open MulAction

/-- Jordan's prime-cycle implication, with its classical degree condition
and no external theorem premise. -/
theorem jordanPrimeCycle_proved {X : Type*} [Fintype X] [DecidableEq X]
    {p : ℕ} (hp : p.Prime) (hgap : p + 3 ≤ Fintype.card X) :
    JordanPrimeCycle X p := by
  intro H hH hcycle
  obtain ⟨σ, hσ, hc, ho⟩ := hcycle
  exact CFSG.FiveTransitive.OddOrder.Isaacs.Ch08.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem
      hH hp (by simpa only [Nat.card_eq_fintype_card] using hgap)
      hc (hc.orderOf.symm.trans ho) hσ

/-- A transitive subgroup omitting the alternating group has at least
two decomposition-group orbits whenever the inertia generator has the
Hermite cycle type. This is the unconditional finite-group part of the
fixed-degree Laguerre Runge argument, valid in every degree at least five. -/
theorem multiple_orbits_hermite_inertia_proved
    {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 5 ≤ Fintype.card X) (σ : Equiv.Perm X)
    (D H : Subgroup (Equiv.Perm X)) [IsPretransitive H X]
    (hD : D ≤ Subgroup.normalizer (Subgroup.zpowers σ : Set (Equiv.Perm X)))
    (hσ : σ.cycleType = Multiset.replicate (Fintype.card X / 2) 2)
    (hmiss : ¬ alternatingGroup X ≤ H) :
    1 < Nat.card (orbitRel.Quotient D (Equiv.Perm X ⧸ H)) :=
  multiple_orbits_hermite_inertia hn σ D H hD hσ
    (fun _ hp _ hgap => jordanPrimeCycle_proved hp hgap) hmiss

end Laguerre.Effective
