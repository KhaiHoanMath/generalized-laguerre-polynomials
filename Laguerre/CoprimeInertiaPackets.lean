import Laguerre.HeightOnePackets
import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# Coprime Newton slopes and transitive inertia packets

If the numerator of the actual node slope is coprime to its width,
the orbit-denominator theorem forces inertia to be transitive on the
entire packet.  A proper packet of at least two roots then yields
double transitivity of a primitive ambient action by Jordan's proved
fixing-subgroup criterion.  No cyclic inertia generator is required.
-/

noncomputable section
set_option maxHeartbeats 2000000
namespace Laguerre
open Polynomial Finset IsDedekindDomain NumberField MulAction
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

section AtPrime
variable {n s : ℕ} [NumberField (H n (s : ℚ)).SplittingField]

/-- A coprime Newton slope makes each actual packet one inertia orbit. -/
theorem inertia_transitive_heightOnePacket_of_coprime
    (hf : Irreducible (H n (s : ℚ))) {p j : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (H n (s : ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hcop : Nat.Coprime (n-j) ((s+j).factorization p))
    (x y : (H n (s : ℚ)).rootSet (H n (s : ℚ)).SplittingField)
    (hx : x ∈ heightOnePacket n s w) (hy : y ∈ heightOnePacket n s w) :
    ∃ g : w.asIdeal.inertia (H n (s : ℚ)).Gal, g • x = y := by
  let L := (H n (s : ℚ)).SplittingField
  let : IsGalois ℚ L := @IsGalois.of_separable_splitting_field _ _ _ _ _
    (H n (s : ℚ)) (IsSplittingField.splittingField _) hf.separable
  let I := w.asIdeal.inertia (H n (s : ℚ)).Gal
  have hval : ∀ z ∈ orbit I (x : L), (w.valuation L z)^(n-j) =
      WithZero.exp (-((((s+j).factorization p)*w.asIdeal.ramificationIdx ℤ : ℕ) : ℤ)) := by
    rintro z ⟨g, rfl⟩
    have hmem := inertia_preserves_heightOnePacket w g x hx
    exact Newton.heightOne_node_root_slope_of_mem hp w hnp hs hj hnode
      (integralLaguerreRoot_isRoot n s (g • x)) ((mem_heightOnePacket w (g • x)).mp hmem)
  have hdiv := inertia_orbit_denominator L w (x : L) (n-j) ((s+j).factorization p) hval
  change n-j ∣ (s+j).factorization p * (orbit I (x : L)).ncard at hdiv
  have hcardeq : (orbit I x).ncard = (orbit I (x : L)).ncard := by
    apply orbit_ncard_eq_of_injective_equivariant Subtype.val Subtype.val_injective
    intro g z
    rfl
  rw [← hcardeq] at hdiv
  have hdiv' : n-j ∣ (orbit I x).ncard := hcop.dvd_of_dvd_mul_left hdiv
  have hle : n-j ≤ (orbit I x).ncard := Nat.le_of_dvd
    ((Set.ncard_pos (Finite.finite_mulAction_orbit x)).mpr (MulAction.nonempty_orbit x)) hdiv'
  have hsub : orbit I x ⊆ (heightOnePacket n s w : Set _) := by
    rintro z ⟨g, rfl⟩
    exact inertia_preserves_heightOnePacket w g x hx
  have heq : orbit I x = (heightOnePacket n s w : Set _) :=
    Set.eq_of_subset_of_ncard_le hsub (by
      simpa only [Set.ncard_coe_finset, heightOnePacket_card hf hp w hnp hs hj hnode] using hle)
  have hymem : y ∈ orbit I x := by rw [heq]; exact hy
  exact hymem

end AtPrime

namespace Primitive

/-- Jordan's fixing-subgroup criterion applied to an actual transitive
packet with nonempty complement and at least two points. -/
theorem two_pretransitive_of_proper_packet
    {G X : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
    (hprim : IsPreprimitive G X) (I : Subgroup G) (C : Finset X)
    (hcard : 2 ≤ C.card) (hproper : C.card < Fintype.card X)
    (hfix : ∀ x ∉ C, ∀ g ∈ I, g • x = x)
    (htrans : ∀ x ∈ C, ∀ y ∈ C, ∃ g ∈ I, g • x = y) :
    IsMultiplyPretransitive G X 2 := by
  let s : Set X := (C : Set X)ᶜ
  have hs : s.ncard = Fintype.card X - C.card := by
    change ((C : Set X)ᶜ).ncard = _
    rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl]
  have hspos : 0 < s.ncard := by rw [hs]; omega
  apply hprim.is_two_pretransitive (s := s) (n := s.ncard-1) (by omega)
  · rw [Nat.card_eq_fintype_card]
    rw [hs]
    omega
  · rw [isPretransitive_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hxc : x ∈ C := by
      simpa only [SubMulAction.mem_ofFixingSubgroup_iff, s, Set.mem_compl_iff,
        Finset.mem_coe, not_not] using hx
    have hyc : y ∈ C := by
      simpa only [SubMulAction.mem_ofFixingSubgroup_iff, s, Set.mem_compl_iff,
        Finset.mem_coe, not_not] using hy
    obtain ⟨g, hg, hxy⟩ := htrans x hxc y hyc
    have hgfix : g ∈ fixingSubgroup G s := by
      rw [mem_fixingSubgroup_iff]
      intro z hz
      exact hfix z hz g hg
    refine ⟨⟨g, hgfix⟩, ?_⟩
    apply Subtype.ext
    exact hxy

end Primitive

/-- The actual complex-root action has a transitive packet of the node
width, with pointwise fixed complement. All prime-ideal choices are internal. -/
theorem exists_transitive_packet_of_coprime_node {n s : ℕ}
    (hf : Irreducible (H n (s : ℚ))) {p j : ℕ} (hp : p.Prime)
    (hnp : n < p) (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hcop : Nat.Coprime (n-j) ((s+j).factorization p)) :
    ∃ (I : Subgroup (H n (s : ℚ)).Gal)
      (C : Finset ((H n (s : ℚ)).rootSet ℂ)),
      C.card = n-j ∧
      (∀ x ∉ C, ∀ g ∈ I, g • x = x) ∧
      (∀ x ∈ C, ∀ y ∈ C, ∃ g ∈ I, g • x = y) := by
  let L := (H n (s : ℚ)).SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let v := Newton.rationalPrimeHeight p hp
  let : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 L) v.asIdeal
  let := hQ
  let := hQv
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  let : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hQv
  let I := w.asIdeal.inertia (H n (s : ℚ)).Gal
  let e := Gal.rootsEquivRoots (H n (s : ℚ)) ℂ
  let C := (heightOnePacket n s w).image e
  refine ⟨I, C, ?_, ?_, ?_⟩
  · exact (Finset.card_image_iff.mpr e.injective.injOn).trans
      (heightOnePacket_card hf hp w hnp hs hj hnode)
  · intro x hx g hg
    have hxnot : e.symm x ∉ heightOnePacket n s w := by
      intro hh
      exact hx (mem_image.mpr ⟨e.symm x, hh, e.apply_symm_apply x⟩)
    have hfix := inertia_fixes_outside_heightOnePacket hp w hnp (e.symm x) hxnot ⟨g, hg⟩
    rw [Gal.smul_def]
    change e (g • e.symm x) = x
    change g • e.symm x = e.symm x at hfix
    rw [hfix, e.apply_symm_apply]
  · intro x hx y hy
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp hy
    obtain ⟨g, hg⟩ := inertia_transitive_heightOnePacket_of_coprime
      hf hp w hnp hs hj hnode hcop x₀ y₀ hx₀ hy₀
    refine ⟨g, g.property, ?_⟩
    rw [Gal.smul_def]
    change e ((g : (H n (s : ℚ)).Gal) • e.symm (e x₀)) = e y₀
    rw [e.symm_apply_apply]
    exact congrArg e hg

/-- A proper coprime-slope node packet upgrades actual Galois
primitivity to double transitivity. -/
theorem two_pretransitive_of_coprime_node {n s : ℕ}
    (hf : Irreducible (H n (s : ℚ)))
    (hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ))
    {p j : ℕ} (hp : p.Prime) (hnp : n < p) (hs : 0 < s)
    (hj : j < n) (hnode : p ∣ s+j)
    (hcop : Nat.Coprime (n-j) ((s+j).factorization p))
    (hwidth : 2 ≤ n-j) (hproper : n-j < n) :
    IsMultiplyPretransitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) 2 := by
  obtain ⟨I, C, hC, hfix, htrans⟩ :=
    exists_transitive_packet_of_coprime_node hf hp hnp hs hj hnode hcop
  have hcard : Fintype.card ((H n (s : ℚ)).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _), natDegree_H]
  exact Primitive.two_pretransitive_of_proper_packet hprim I C
    (by omega) (by omega) hfix htrans

end Laguerre
