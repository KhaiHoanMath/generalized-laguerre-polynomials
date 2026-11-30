import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Cycle type of a free cyclic action on a packet

If a finite cyclic group acts freely at every point of a packet and fixes
its complement, a generator has cycles of length equal to the group order
throughout the packet. The number of cycles is the packet size divided by
that order. Mathlib omits fixed points from `cycleType`, so the trivial
group is handled separately.
-/

namespace Laguerre

open Equiv Equiv.Perm

/-- A point with trivial stabilizer has minimal period equal to the order
of the acting group element. No finiteness is needed for this identity. -/
theorem minimalPeriod_smul_eq_orderOf_of_free {I X : Type*} [Group I] [MulAction I X]
    (g : I) (x : X) (hfree : ∀ h : I, h • x = x → h = 1) :
    Function.minimalPeriod (fun y : X => g • y) x = orderOf g := by
  apply Nat.dvd_antisymm
  · apply MulAction.pow_smul_eq_iff_minimalPeriod_dvd.mp
    rw [pow_orderOf_eq_one, one_smul]
  · apply orderOf_dvd_of_pow_eq_one
    exact hfree _ (MulAction.pow_period_smul g x)

/-- On a finite set on which a permutation is one cycle, its minimal
period is the size of that set, including a singleton fixed point. -/
theorem minimalPeriod_eq_card_of_isCycleOn {X : Type*} [DecidableEq X]
    (σ : Perm X) (S : Finset X) (hcycle : σ.IsCycleOn S) {x : X} (hx : x ∈ S) :
    Function.minimalPeriod σ x = S.card := by
  apply Nat.dvd_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_dvd (hcycle.pow_card_apply hx)
  · exact (hcycle.pow_apply_eq hx).mp (Function.isPeriodicPt_minimalPeriod σ x)

/-- Equal minimal periods on a packet, together with a fixed complement,
determine the complete cycle type. The case `d = 1` consists entirely of
fixed points and therefore has empty cycle type. -/
theorem cycleType_eq_replicate_of_packet_period {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) (S : Finset X) (d : ℕ) (hd : 0 < d)
    (hperiod : ∀ x ∈ S, Function.minimalPeriod σ x = d)
    (hfix : ∀ x ∉ S, σ x = x) :
    σ.cycleType = if d = 1 then 0 else Multiset.replicate (S.card / d) d := by
  by_cases hd1 : d = 1
  · rw [if_pos hd1]
    apply cycleType_eq_zero.mpr
    ext x
    by_cases hx : x ∈ S
    · exact Function.minimalPeriod_eq_one_iff_isFixedPt.mp ((hperiod x hx).trans hd1)
    · exact hfix x hx
  · rw [if_neg hd1]
    have hsupport : σ.support = S := by
      ext x
      rw [mem_support]
      constructor
      · intro hx
        by_contra hnot
        exact hx (hfix x hnot)
      · intro hx hfixed
        exact hd1 ((hperiod x hx).symm.trans
          (Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfixed))
    have hrep : σ.cycleType = Multiset.replicate σ.cycleType.card d := by
      apply Multiset.eq_replicate_card.mpr
      intro k hk
      rw [cycleType_def] at hk
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hk
      have hc' : c ∈ σ.cycleFactorsFinset := hc
      obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
      have hxs : x ∈ S := hsupport ▸ mem_cycleFactorsFinset_support_le hc' hx
      exact (minimalPeriod_eq_card_of_isCycleOn σ c.support
        (isCycleOn_support_of_mem_cycleFactorsFinset hc') hx).symm.trans (hperiod x hxs)
    have hcount : σ.cycleType.card * d = S.card := by
      have h := σ.sum_cycleType
      rw [hrep, Multiset.sum_replicate, nsmul_eq_mul, hsupport] at h
      exact h
    have hcard : σ.cycleType.card = S.card / d :=
      Nat.eq_div_of_mul_eq_right hd.ne' (by simpa only [mul_comm] using hcount)
    simpa only [hcard] using hrep

/-- A generator of a finite cyclic group acting freely on a packet has
the complete predicted cycle type and the group order as every packet
point's minimal period. Fixing the complement already forces the packet
to be stable under this group action. -/
theorem exists_generator_packet_cycles {I X : Type*} [Group I] [Finite I] [IsCyclic I]
    [Fintype X] [DecidableEq X] [MulAction I X] (S : Finset X)
    (hfree : ∀ x ∈ S, ∀ g : I, g • x = x → g = 1)
    (hfix : ∀ g : I, ∀ x ∉ S, g • x = x) :
    ∃ g : I, Subgroup.zpowers g = ⊤ ∧ orderOf g = Nat.card I ∧
      (∀ x ∈ S, Function.minimalPeriod (MulAction.toPermHom I X g) x = Nat.card I) ∧
      (MulAction.toPermHom I X g).cycleType =
        if Nat.card I = 1 then 0 else Multiset.replicate (S.card / Nat.card I) (Nat.card I) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := I)
  have horder : orderOf g = Nat.card I := orderOf_eq_card_of_forall_mem_zpowers hg
  have hperiod (x : X) (hx : x ∈ S) :
      Function.minimalPeriod (MulAction.toPermHom I X g) x = Nat.card I :=
    (minimalPeriod_smul_eq_orderOf_of_free g x (hfree x hx)).trans horder
  refine ⟨g, (Subgroup.zpowers g).eq_top_iff'.mpr hg, horder, hperiod, ?_⟩
  exact cycleType_eq_replicate_of_packet_period _ S (Nat.card I) Nat.card_pos
    hperiod (hfix g)

end Laguerre
