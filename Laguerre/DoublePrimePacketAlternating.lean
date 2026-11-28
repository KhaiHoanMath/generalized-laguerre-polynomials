import Laguerre.PrimePacketCycles
import Laguerre.TwoOrbitInertiaPackets
import Laguerre.PrimitiveTwoOrbitSmallSupport
import Laguerre.PrimitivePrimeOrder
import Laguerre.PrimitiveDoubleTransitiveLaguerre

/-!
# Alternating containment from one or two prime-width inertia orbits

The Newton packet at a node of width `2P` is one orbit or two orbits of
size `P` whenever the prime `P` does not divide the node valuation.
The uniform small-support theorem and the elementary two-packet argument
therefore give double transitivity when `n/3 < P ≤ 49n/100`. This yields
alternating containment without a classification hypothesis. The same
conclusion at width `P` follows directly from the prime-cycle theorem.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset IsDedekindDomain NumberField MulAction Equiv Filter
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Transport the actual inertia packet to the complex roots, retaining
its exact cardinality, its fixed complement, and the lower bound on every
orbit. All choices of a prime ideal above the rational prime are internal. -/
theorem exists_packet_of_prime_denominator {n s : ℕ}
    (hf : Irreducible (H n (s : ℚ))) {p j P : ℕ} (hp : p.Prime)
    (hnp : n < p) (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hP : P.Prime) (hPN : P ∣ n-j)
    (hval : ¬P ∣ (s+j).factorization p) :
    ∃ (I : Subgroup (H n (s : ℚ)).Gal)
      (C : Finset ((H n (s : ℚ)).rootSet ℂ)),
      C.card = n-j ∧
      (∀ x ∉ C, ∀ g ∈ I, g • x = x) ∧
      (∀ g : I, ∀ x ∈ C, g • x ∈ C) ∧
      (∀ x ∈ C, P ≤ (orbit I x).ncard) := by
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
  have he : ∀ g : I, ∀ x : (H n (s : ℚ)).rootSet L, e (g • x) = g • e x := by
    intro g x
    change e (Adelic.permuteRoots (H n (s : ℚ)) (g : (H n (s : ℚ)).Gal) x) =
      (g : (H n (s : ℚ)).Gal) • e x
    rw [Gal.smul_def]
    exact (congrArg (fun y => e ((g : (H n (s : ℚ)).Gal) • y))
      (e.symm_apply_apply x)).symm
  refine ⟨I, C, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_image_iff.mpr e.injective.injOn).trans
      (heightOnePacket_card hf hp w hnp hs hj hnode)
  · intro x hx g hg
    have hxnot : e.symm x ∉ heightOnePacket n s w := by
      intro hh
      exact hx (mem_image.mpr ⟨e.symm x, hh, e.apply_symm_apply x⟩)
    have hfix := inertia_fixes_outside_heightOnePacket hp w hnp
      (e.symm x) hxnot ⟨g, hg⟩
    rw [Gal.smul_def]
    change e (g • e.symm x) = x
    change g • e.symm x = e.symm x at hfix
    rw [hfix, e.apply_symm_apply]
  · intro g x hx
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨g • x₀, inertia_preserves_heightOnePacket w g x₀ hx₀, he g x₀⟩
  · intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hx
    rw [← orbit_ncard_eq_of_injective_equivariant e e.injective he x₀]
    exact heightOnePacket_orbit_card_ge hf hp w hnp hs hj hnode hP hPN hval x₀ hx₀

/-- The actual width-`2P` node upgrades primitivity to double
transitivity once a nontrivial permutation moves fewer than `P` roots
and fewer than the roots outside the packet. -/
theorem two_pretransitive_of_double_prime_width_node {n s : ℕ}
    (hf : Irreducible (H n (s : ℚ)))
    (hprim : IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ))
    {p j P m : ℕ} (hp : p.Prime) (hnp : n < p) (hs : 0 < s)
    (hj : j < n) (hnode : p ∣ s+j) (hP : P.Prime)
    (hwidth : n-j = 2*P) (hval : ¬P ∣ (s+j).factorization p)
    (u : (H n (s : ℚ)).Gal) (hu : u ≠ 1)
    (hus : (toPerm u : Perm ((H n (s : ℚ)).rootSet ℂ)).support.card ≤ m)
    (hmP : m < P) (hproper : 2*P+m < n) :
    IsMultiplyPretransitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) 2 := by
  obtain ⟨I, C, hC, hfix, hstable, hbound⟩ :=
    exists_packet_of_prime_denominator hf hp hnp hs hj hnode hP
      (by rw [hwidth]; exact dvd_mul_left P 2) hval
  have hcard : Fintype.card ((H n (s : ℚ)).rootSet ℂ) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _), natDegree_H]
  rcases Primitive.transitive_or_two_orbits_of_card_eq_twice C hP.pos
    (hC.trans hwidth) hstable hbound with htrans | ⟨x, _, y, _, _, hU, hxcard, hycard⟩
  · apply Primitive.two_pretransitive_of_proper_packet hprim I C
      (by have := hP.two_le; omega) (by omega) hfix
    intro x hx y hy
    obtain ⟨g, hg⟩ := htrans x hx y hy
    exact ⟨g, g.property, hg⟩
  · let A := (orbit I x).toFinite.toFinset
    let B := (orbit I y).toFinite.toFinset
    have hA : A.card = P := (Set.ncard_eq_toFinset_card (orbit I x)).symm.trans hxcard
    have hB : B.card = P := (Set.ncard_eq_toFinset_card (orbit I y)).symm.trans hycard
    have hAB : A ∪ B = C := by
      apply Finset.coe_injective
      simpa only [coe_union, Set.Finite.coe_toFinset, A, B] using hU
    have htrans (z : (H n (s : ℚ)).rootSet ℂ) :
        ∀ a ∈ (orbit I z).toFinite.toFinset,
          ∀ b ∈ (orbit I z).toFinite.toFinset, ∃ g ∈ I, g • a = b := by
      intro a ha b hb
      obtain ⟨g, hg⟩ := (Set.Finite.mem_toFinset _).mp ha
      obtain ⟨k, hk⟩ := (Set.Finite.mem_toFinset _).mp hb
      change g • z = a at hg
      change k • z = b at hk
      refine ⟨(k*g⁻¹ : I), (k*g⁻¹).property, ?_⟩
      change (k*g⁻¹) • a = b
      rw [mul_smul, ← hg, inv_smul_smul, hk]
    apply Primitive.two_pretransitive_of_two_packets_and_small_support
      hprim (Gal.galActionHom_injective _ ℂ) I A B
      (by omega) (by omega) (by rw [hAB, hC, hwidth, hcard]; exact hproper)
      (by rwa [hAB]) (htrans x) (htrans y) u hu hus

/-- A single degree threshold makes either of the two prime-width nodes
force alternating containment. The width prime stays a fixed distance
below `n/2` so that the elementary two-packet argument has room to join
the orbits while leaving a fixed root. -/
theorem exists_containsAlternating_of_one_or_two_prime_width_node :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) →
      IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ∀ p P ℓ : ℕ, p.Prime → n < p → P.Prime → n < 3*P →
        100*P ≤ 49*n → (ℓ = 1 ∨ ℓ = 2) →
        p ∣ s+(n-ℓ*P) → ¬P ∣ (s+(n-ℓ*P)).factorization p →
        ContainsAlternating (H n (s : ℚ)) := by
  obtain ⟨Ns, hs⟩ := exists_smallSupport_all_parameters 100 (by decide)
  obtain ⟨Na, ha⟩ := exists_two_pretransitive_containsAlternating
  refine ⟨max (max Ns Na) 10, ?_⟩
  intro n s hn hpos hf hprim p P ℓ hp hnp hP hlo hhi hℓ hnode hval
  have hNs : Ns ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hNa : Na ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn10 : 10 ≤ n := (le_max_right _ _).trans hn
  have h2P : 2*P ≤ n := by omega
  rcases hℓ with rfl | rfl
  · apply containsAlternating_of_primitive_prime_width_node (j := n-P) hf hprim hp hnp hpos
      (by have := hP.pos; omega) (by simpa only [one_mul] using hnode)
      hP (by omega) (by simpa only [one_mul] using hval) (by omega)
  · obtain ⟨u, hu, hus⟩ := hs n s hNs hpos hf
    apply ha n s hNa hpos hf
    apply two_pretransitive_of_double_prime_width_node (j := n-2*P) hf hprim hp hnp hpos
      (by have := hP.pos; omega) hnode hP (by omega) hval u hu le_rfl
    · omega
    · omega

end Laguerre
