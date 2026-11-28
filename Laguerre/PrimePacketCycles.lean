import Laguerre.CoprimeInertiaPackets
import Laguerre.CubicAlternating

/-!
# Prime cycles from individual inertia packets

A transitive packet of prime cardinality supplies a prime-order element
of its inertia subgroup. Since that subgroup fixes the packet complement,
the element is a single prime cycle on the full root set. The width prime
need not exceed half the degree. Jordan's theorem therefore gives a direct
alternating-containment test from any prime-width Newton node, assuming
primitivity and at least three roots outside the packet.

The proof uses the actual inertia subgroup supplied by
`CoprimeInertiaPackets`; it assumes neither a cyclic inertia generator nor
the universal primitive-group classification.
-/

noncomputable section
namespace Laguerre.Primitive
open Polynomial MulAction Equiv Finset
open scoped Classical

/-- Cauchy's theorem inside a subgroup supported on a transitive prime
packet produces one prime cycle in the original permutation action. -/
theorem exists_prime_cycle_of_prime_packet
    {G X : Type*} [Group G] [Finite G] [Fintype X] [DecidableEq X]
    [MulAction G X] (hfaith : Function.Injective (toPermHom G X))
    (I : Subgroup G) (C : Finset X) {P : ℕ} (hP : P.Prime)
    (hcard : C.card = P)
    (hfix : ∀ x ∉ C, ∀ g ∈ I, g • x = x)
    (htrans : ∀ x ∈ C, ∀ y ∈ C, ∃ g ∈ I, g • x = y) :
    ∃ g ∈ I, (toPerm g : Perm X).IsCycle ∧
      (toPerm g : Perm X).support.card = P ∧
      (toPerm g : Perm X).support = C := by
  obtain ⟨x, hx⟩ := card_pos.mp (hcard.symm ▸ hP.pos)
  have horbit : orbit I x = (C : Set X) := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      by_contra hnot
      have h := hfix (g • x) hnot (g⁻¹ : I) (g⁻¹).property
      change g⁻¹ • (g • x) = g • x at h
      rw [inv_smul_smul] at h
      exact hnot ((congrArg (fun z : X => z ∈ C) h).mp hx)
    · intro hy
      obtain ⟨g, hg, he⟩ := htrans x hx y hy
      exact ⟨⟨g, hg⟩, he⟩
  have hdiv : P ∣ Nat.card I := by
    have h := (stabilizer I x).index_dvd_card
    have he : (orbit I x).ncard = (stabilizer I x).index :=
      Nat.card_congr (orbitEquivQuotientStabilizer I x)
    rw [horbit, Set.ncard_coe_finset, hcard] at he
    rwa [← he] at h
  let _ : Fact P.Prime := ⟨hP⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := I) P hdiv
  have hfaithI : Function.Injective (toPermHom I X) := by
    intro a b hab
    apply Subtype.ext
    apply hfaith
    exact hab
  have hord : orderOf (toPerm g : Perm X) = P :=
    (orderOf_injective (toPermHom I X) hfaithI g).trans hg
  have hsub : (toPerm (g : G) : Perm X).support ⊆ C := by
    intro z hz
    by_contra hnot
    exact (Perm.mem_support.mp hz) (hfix z hnot g g.property)
  have hle : (toPerm g : Perm X).support.card ≤ P :=
    (card_le_card hsub).trans_eq hcard
  have hPpos := hP.pos
  have hcycle : (toPerm g : Perm X).IsCycle :=
    Perm.isCycle_of_prime_order (hord ▸ hP) (by rw [hord]; omega)
  have hsize : (toPerm g : Perm X).support.card = P := hcycle.orderOf.symm.trans hord
  exact ⟨g, g.property, hcycle, hsize,
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hsize.ge)⟩

end Laguerre.Primitive

namespace Laguerre
open Polynomial MulAction Equiv
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- An actual prime-width Newton node gives a single prime cycle,
without any lower bound on its proportion of the full degree. -/
theorem exists_galois_prime_cycle_of_prime_width_node {n s p j P : ℕ}
    (hf : Irreducible (H n (s : ℚ))) (hp : p.Prime) (hnp : n < p)
    (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hP : P.Prime) (hwidth : n-j = P)
    (hval : ¬P ∣ (s+j).factorization p) :
    ∃ g : (H n (s : ℚ)).Gal,
      (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)).IsCycle ∧
      (toPerm g : Perm ((H n (s : ℚ)).rootSet ℂ)).support.card = P := by
  have hcop : Nat.Coprime (n-j) ((s+j).factorization p) := by
    rw [hwidth]
    exact hP.coprime_iff_not_dvd.mpr hval
  obtain ⟨I, C, hC, hfix, htrans⟩ :=
    exists_transitive_packet_of_coprime_node hf hp hnp hs hj hnode hcop
  obtain ⟨g, _, hcycle, hsize, _⟩ :=
    Primitive.exists_prime_cycle_of_prime_packet
      (Gal.galActionHom_injective (H n (s : ℚ)) ℂ)
      I C hP (hC.trans hwidth) hfix htrans
  exact ⟨g, hcycle, hsize⟩

/-- A prime-width node with at least three outside roots forces
alternating containment in a primitive actual root action. The prime
can be smaller than half the polynomial degree. -/
theorem containsAlternating_of_primitive_prime_width_node {n s p j P : ℕ}
    (hf : Irreducible (H n (s : ℚ)))
    (hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ))
    (hp : p.Prime) (hnp : n < p) (hs : 0 < s) (hj : j < n)
    (hnode : p ∣ s+j) (hP : P.Prime) (hwidth : n-j = P)
    (hval : ¬P ∣ (s+j).factorization p) (hfixed : P+3 ≤ n) :
    ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨g, hcycle, hsize⟩ :=
    exists_galois_prime_cycle_of_prime_width_node hf hp hnp hs hj hnode hP hwidth hval
  let f := H n (s : ℚ)
  let _ : IsPreprimitive f.Gal (f.rootSet ℂ) := hprim
  let ρ := Gal.galActionHom f ℂ
  let G : Subgroup (Perm (f.rootSet ℂ)) := ρ.range
  let φ : f.Gal →* G := ρ.rangeRestrict
  have hG : IsPreprimitive G (f.rootSet ℂ) :=
    IsPreprimitive.of_surjective (φ := ⇑φ) (f := ⟨id, fun _ _ => rfl⟩)
      Function.surjective_id
  have hcard : Nat.card (f.rootSet ℂ) = n := by
    rw [Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _)]
    exact natDegree_H n (s : ℚ)
  change alternatingGroup (f.rootSet ℂ) ≤ G
  exact CFSG.FiveTransitive.OddOrder.Isaacs.Ch08.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem
    hG hP (by rwa [hcard]) hcycle hsize ⟨g, rfl⟩

end Laguerre
