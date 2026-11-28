import Laguerre.HeightOnePackets

/-!
# The exact two-orbit alternative for double-prime Newton packets

At a node of width `2P`, with prime `P` not dividing the node valuation,
every inertia orbit in the packet has at least `P` roots. Consequently
the actual packet is either one orbit, or two disjoint orbits of exactly
`P` roots each. This is the local arithmetic premise used by the proved
small-support argument in `PrimitiveTwoOrbitSmallSupport` and its actual
Galois application in `DoublePrimePacketAlternating`.
-/

noncomputable section
namespace Laguerre.Primitive
open MulAction Finset
open scoped Classical

/-- An invariant finite set of twice the minimum orbit size is either
transitive or the disjoint union of two orbits of that exact size. -/
theorem transitive_or_two_orbits_of_card_eq_twice
    {G X : Type*} [Group G] [MulAction G X] [Finite X]
    (C : Finset X) {P : ℕ} (hP : 0 < P) (hcard : C.card = 2*P)
    (hstable : ∀ g : G, ∀ x ∈ C, g • x ∈ C)
    (hbound : ∀ x ∈ C, P ≤ (orbit G x).ncard) :
    (∀ x ∈ C, ∀ y ∈ C, ∃ g : G, g • x = y) ∨
      ∃ x ∈ C, ∃ y ∈ C,
        Disjoint (orbit G x) (orbit G y) ∧
        orbit G x ∪ orbit G y = (C : Set X) ∧
        (orbit G x).ncard = P ∧ (orbit G y).ncard = P := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.card by omega)
  have hsub (z : X) (hz : z ∈ C) : orbit G z ⊆ (C : Set X) := by
    rintro _ ⟨g, rfl⟩
    exact hstable g z hz
  by_cases hall : ∀ y ∈ C, y ∈ orbit G x
  · left
    intro y hy z hz
    obtain ⟨g, hg⟩ := hall y hy
    obtain ⟨h, hh⟩ := hall z hz
    change g • x = y at hg
    change h • x = z at hh
    refine ⟨h*g⁻¹, ?_⟩
    rw [mul_smul, ← hg, inv_smul_smul, hh]
  · right
    push Not at hall
    obtain ⟨y, hy, hyx⟩ := hall
    have hdisjoint : Disjoint (orbit G x) (orbit G y) := by
      apply Set.disjoint_left.mpr
      rintro z ⟨g, hg⟩ ⟨h, hh⟩
      change g • x = z at hg
      change h • y = z at hh
      apply hyx
      refine ⟨h⁻¹*g, ?_⟩
      change (h⁻¹*g) • x = y
      rw [mul_smul, hg, ← hh, inv_smul_smul]
    have hunion : orbit G x ∪ orbit G y ⊆ (C : Set X) :=
      Set.union_subset (hsub x hx) (hsub y hy)
    have hsum : (orbit G x).ncard + (orbit G y).ncard ≤ 2*P := by
      have h := Set.ncard_le_ncard hunion
      rwa [Set.ncard_union_eq hdisjoint, Set.ncard_coe_finset, hcard] at h
    have hxbound := hbound x hx
    have hybound := hbound y hy
    have hxcard : (orbit G x).ncard = P := by omega
    have hycard : (orbit G y).ncard = P := by omega
    refine ⟨x, hx, y, hy, hdisjoint, ?_, hxcard, hycard⟩
    apply Set.eq_of_subset_of_ncard_le hunion
    rw [Set.ncard_union_eq hdisjoint, Set.ncard_coe_finset, hcard, hxcard, hycard]
    omega

end Laguerre.Primitive

namespace Laguerre
open Polynomial MulAction Finset IsDedekindDomain NumberField
open scoped Classical

section AtPrime
variable {n s : ℕ} [NumberField (H n (s : ℚ)).SplittingField]

/-- At every actual prime over the node prime, a double-prime-width
Newton packet is one inertia orbit or precisely two prime-cardinality
orbits. The subgroup fixes every root outside the packet by
`inertia_fixes_outside_heightOnePacket`. -/
theorem heightOnePacket_one_or_two_orbits
    (hf : Irreducible (H n (s : ℚ))) {p j P : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (H n (s : ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hP : P.Prime) (hwidth : n-j = 2*P)
    (hval : ¬P ∣ (s+j).factorization p) :
    (∀ x ∈ heightOnePacket n s w, ∀ y ∈ heightOnePacket n s w,
      ∃ g : w.asIdeal.inertia (H n (s : ℚ)).Gal, g • x = y) ∨
    (∃ x ∈ heightOnePacket n s w, ∃ y ∈ heightOnePacket n s w,
      Disjoint (orbit (w.asIdeal.inertia (H n (s : ℚ)).Gal) x)
        (orbit (w.asIdeal.inertia (H n (s : ℚ)).Gal) y) ∧
      orbit (w.asIdeal.inertia (H n (s : ℚ)).Gal) x ∪
        orbit (w.asIdeal.inertia (H n (s : ℚ)).Gal) y =
          (heightOnePacket n s w : Set _) ∧
      (orbit (w.asIdeal.inertia (H n (s : ℚ)).Gal) x).ncard = P ∧
      (orbit (w.asIdeal.inertia (H n (s : ℚ)).Gal) y).ncard = P) := by
  apply Primitive.transitive_or_two_orbits_of_card_eq_twice
    (heightOnePacket n s w) hP.pos
      ((heightOnePacket_card hf hp w hnp hs hj hnode).trans hwidth)
  · exact inertia_preserves_heightOnePacket w
  · intro x hx
    apply heightOnePacket_orbit_card_ge hf hp w hnp hs hj hnode hP _ hval x hx
    rw [hwidth]
    exact dvd_mul_left P 2

end AtPrime
end Laguerre
