import Laguerre.TrimmedSeparable
import Laguerre.PrimePacketCycles
import Laguerre.GaloisSign

/-!
# Actual prime-width inertia cycles for trimmed exponential polynomials

The two coefficient levels determine each nonunit root's valuation at
an actual height-one prime. Vieta's formula counts the packet, and the
proved inertia-orbit denominator theorem makes it transitive when its
width is coprime to its height. The exact residual derivative fixes the
complement. A prime-width packet then supplies a single inertia cycle
by Cauchy's theorem. Separability is supplied by the proved large-prime-node theorem.
-/

noncomputable section
namespace Laguerre.Trimmed
open Polynomial Finset IsDedekindDomain NumberField MulAction WithZero
open scoped Classical Pointwise

private theorem map_polynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (n u : ℕ) (φ : R →+* S) :
    ((polynomial n u).map (Int.castRingHom R)).map φ =
      (polynomial n u).map (Int.castRingHom S) := by
  rw [Polynomial.map_map]
  congr 1
  exact Subsingleton.elim _ _

private theorem derivative_ne_zero_at_nonzero_node_root
    {R : Type*} [CommRing R] [IsDomain R] (n u N : ℕ) (hN : N ≤ n)
    (hnode : ((u+N : ℕ) : R) = 0) {x : R} (hx0 : x ≠ 0)
    (hx : ((polynomial n u).map (Int.castRingHom R)).IsRoot x) :
    (((polynomial n u).map (Int.castRingHom R)).derivative).eval x ≠ 0 := by
  let Q := (polynomial (n-N) 0).map (Int.castRingHom R)
  have hfac : (polynomial n u).map (Int.castRingHom R) = X^N*Q := by
    simpa only [Nat.add_sub_of_le hN] using map_polynomial_at_node N (n-N) u hnode
  have hid : Q-Q.derivative = X^(n-N) := by
    have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom R))
      (zero_parameter_sub_derivative (n-N))
    simpa only [Q, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, derivative_map] using h
  have hfx : x^N*Q.eval x = 0 := by
    simpa only [IsRoot.def, hfac, eval_mul, eval_pow, eval_X] using hx
  have hQ : Q.eval x = 0 := (mul_eq_zero.mp hfx).resolve_left (pow_ne_zero _ hx0)
  have hdQ : Q.derivative.eval x ≠ 0 := by
    intro hz
    have h := congrArg (fun f : R[X] => f.eval x) hid
    simp only [eval_sub, hQ, hz, sub_self, eval_pow, eval_X] at h
    exact (pow_ne_zero (n-N) hx0) h.symm
  rw [hfac, derivative_mul, eval_add, eval_mul, eval_mul, hQ,
    mul_zero, zero_add, eval_pow, eval_X]
  exact mul_ne_zero (pow_ne_zero _ hx0) hdQ

/-- Actual ideal inertia fixes each integral root whose reduction is
nonzero at a node. This follows from the explicit residual derivative. -/
theorem inertia_fixes_unit_root {R G : Type*} [CommRing R] [IsDomain R]
    [Group G] [MulSemiringAction G R] (I : Ideal R) [I.IsPrime]
    (n u N : ℕ) (hN : N ≤ n) (hnode : ((u+N : ℕ) : R) ∈ I)
    {x : R} (hx : ((polynomial n u).map (Int.castRingHom R)).IsRoot x)
    (hunit : x ∉ I) (g : G) (hg : g ∈ I.inertia G) : g • x = x := by
  let π := Ideal.Quotient.mk I
  have hr : ((polynomial n u).map (Int.castRingHom (R ⧸ I))).IsRoot (π x) := by
    simpa only [map_polynomial_map] using hx.map (f := π)
  have hπx : π x ≠ 0 := fun h => hunit (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hπnode : ((u+N : ℕ) : R ⧸ I) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hnode)
  have hd := derivative_ne_zero_at_nonzero_node_root n u N hN hπnode hπx hr
  have hder : (((polynomial n u).map (Int.castRingHom R)).derivative).eval x ∉ I := by
    intro hmem
    apply hd
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [← eval_map_apply, ← derivative_map, map_polynomial_map] at hz
    exact hz
  have hgroot : ((polynomial n u).map (Int.castRingHom R)).IsRoot (g • x) := by
    change ((polynomial n u).map (Int.castRingHom R)).IsRoot
      ((MulSemiringAction.toRingHom G R g) x)
    simpa only [map_polynomial_map] using
      hx.map (f := MulSemiringAction.toRingHom G R g)
  exact root_eq_of_sub_mem_of_derivative_not_mem I hx hgroot (hg x) hder

section HeightOne
variable {B L : Type*} [CommRing B] [IsDedekindDomain B]
  [hTF : Module.IsTorsionFree ℤ B] [Field L] [Algebra B L] [IsFractionRing B L]

include hTF in
private theorem heightOne_coefficient_valuation (n u N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum B) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN : N ≤ n) (hnode : p ∣ u+N) (i : ℕ) (hi : i ≤ n) :
    w.valuation L (((polynomial n u).map (Int.castRingHom L)).coeff i) =
      if i < N then exp (-((padicValNat p (u+N)*w.asIdeal.ramificationIdx ℤ : ℕ) : ℤ))
      else 1 := by
  rw [coeff_map, coeff_polynomial, if_pos hi]
  simp only [map_natCast]
  rw [Newton.heightOne_valuation_nat hp w (coefficient_pos n u i).ne',
    Nat.factorization_def _ hp, coefficient_padicValNat n u N p i hp hnp hN hnode]
  split_ifs <;> simp

include hTF in
private theorem heightOne_root_slope (n u N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum B) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    {x : L} (hx : ((polynomial n u).map (Int.castRingHom L)).IsRoot x)
    (hvx : w.valuation L x < 1) :
    (w.valuation L x)^N =
      exp (-((padicValNat p (u+N)*w.asIdeal.ramificationIdx ℤ : ℕ) : ℤ)) := by
  apply Newton.valuation_root_pow_of_two_levels (w.valuation L)
    (n := n) (w := N) ?_ hN0 hN exp_pos
    (heightOne_coefficient_valuation n u N p hp w hnp hN hnode) hx hvx
  rw [(monic_polynomial n u).natDegree_map, natDegree_polynomial]

include hTF in
private theorem heightOne_value_lt_one (u N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum B) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hN0 : 0 < N) (hnode : p ∣ u+N) :
    exp (-((padicValNat p (u+N)*w.asIdeal.ramificationIdx ℤ : ℕ) : ℤ)) < (1 : ℤᵐ⁰) := by
  let : Fact p.Prime := ⟨hp⟩
  have he : 0 < padicValNat p (u+N) := one_le_padicValNat_of_dvd (by omega) hnode
  have hr := Newton.heightOne_ramification_pos hp w
  rw [← exp_zero, exp_lt_exp]
  exact neg_neg_of_pos (by exact_mod_cast Nat.mul_pos he hr)
end HeightOne

section IntegralRoots
variable {E : Type*} [Field E] [Algebra ℚ E]

/-- A member of the rational polynomial's root set satisfies the mapped
polynomial over the extension field. -/
theorem root_isRoot (n u : ℕ)
    (x : ((polynomial n u).map (Int.castRingHom ℚ)).rootSet E) :
    ((polynomial n u).map (Int.castRingHom E)).IsRoot x.val := by
  have h := Polynomial.aeval_eq_zero_of_mem_rootSet x.property
  simpa only [IsRoot.def, ← eval_map_algebraMap, map_polynomial_map] using h

private def integralRoot (n u : ℕ)
    (x : ((polynomial n u).map (Int.castRingHom ℚ)).rootSet E) : 𝓞 E :=
  ⟨x.val, by
    refine ⟨polynomial n u, monic_polynomial n u, ?_⟩
    rw [eval₂_eq_eval_map, algebraMap_int_eq]
    exact (root_isRoot n u x).eq_zero⟩

private theorem integralRoot_isRoot (n u : ℕ)
    (x : ((polynomial n u).map (Int.castRingHom ℚ)).rootSet E) :
    ((polynomial n u).map (Int.castRingHom (𝓞 E))).IsRoot (integralRoot n u x) := by
  apply RingOfIntegers.coe_injective (K := E)
  rw [← eval_map_apply, map_polynomial_map, map_zero]
  exact (root_isRoot n u x).eq_zero
end IntegralRoots

/-- The actual monic integer polynomial viewed over the rational numbers. -/
abbrev rationalPolynomial (n u : ℕ) : ℚ[X] :=
  (polynomial n u).map (Int.castRingHom ℚ)

section ActualPackets
variable (n u : ℕ)
variable [NumberField (rationalPolynomial n u).SplittingField]

/-- Roots in the actual splitting field reducing to zero at the chosen prime. -/
def inertiaPacket (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField)) :
    Finset ((rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField) :=
  univ.filter fun x => w.valuation (rationalPolynomial n u).SplittingField x.val < 1

private theorem mem_inertiaPacket (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    (x : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField) :
    x ∈ inertiaPacket n u w ↔ integralRoot n u x ∈ w.asIdeal := by
  simp only [inertiaPacket, mem_filter, mem_univ, true_and]
  exact w.valuation_lt_one_iff_mem (integralRoot n u x)

/-- The actual integral packet has exactly the node width. -/
theorem inertiaPacket_card
    (N p : ℕ) (hp : p.Prime) (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    (inertiaPacket n u w).card = N := by
  have hsep := separable_of_large_prime_node n u N p hp hnp hN0 hN hnode
  let L := (rationalPolynomial n u).SplittingField
  let a : ℤᵐ⁰ := exp (-((padicValNat p (u+N)*w.asIdeal.ramificationIdx ℤ : ℕ) : ℤ))
  have ha1 : a < 1 := heightOne_value_lt_one u N p hp w hN0 hnode
  apply Newton.valuation_packet_card (fun x : (rationalPolynomial n u).rootSet L => w.valuation L x.val)
    exp_pos ha1.ne
  · intro x
    exact w.valuation_le_one (integralRoot n u x)
  · change (∏ x : ((rationalPolynomial n u).aroots L).toFinset, w.valuation L x.val) = a
    rw [Finset.prod_coe_sort]
    have hs : ((polynomial n u).map (Int.castRingHom L)).Separable := by
      simpa only [map_polynomial_map] using
        (hsep.map : ((rationalPolynomial n u).map (algebraMap ℚ L)).Separable)
    have hsplit : ((polynomial n u).map (Int.castRingHom L)).Splits := by
      simpa only [map_polynomial_map] using SplittingField.splits (rationalPolynomial n u)
    simp only [Polynomial.aroots_def, map_polynomial_map]
    rw [Newton.prod_roots_valuation (w.valuation L) hs hsplit ((monic_polynomial n u).map _)]
    simpa only [if_pos hN0] using
      heightOne_coefficient_valuation n u N p hp w hnp hN hnode 0 (Nat.zero_le n)
  · intro x hx
    exact heightOne_root_slope n u N p hp w hnp hN0 hN hnode (root_isRoot n u x) hx

omit [NumberField (rationalPolynomial n u).SplittingField] in
private theorem integralRoot_smul (g : (rationalPolynomial n u).Gal) (x : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField) :
    integralRoot n u (g • x) = g • integralRoot n u x := by
  apply RingOfIntegers.coe_injective
  rfl

/-- The actual ideal inertia action preserves the zero packet. -/
theorem inertia_preserves_packet (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    (g : w.asIdeal.inertia (rationalPolynomial n u).Gal) (x : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)
    (hx : x ∈ inertiaPacket n u w) : g • x ∈ inertiaPacket n u w := by
  rw [mem_inertiaPacket] at hx ⊢
  rw [show g • x = (g : (rationalPolynomial n u).Gal) • x from rfl, integralRoot_smul]
  have h := w.asIdeal.add_mem (g.property (integralRoot n u x)) hx
  simpa only [sub_add_cancel] using h

/-- Actual inertia fixes each root outside the zero packet. -/
theorem inertia_fixes_outside_packet (N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hN : N ≤ n) (hnode : p ∣ u+N)
    (x : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField) (hx : x ∉ inertiaPacket n u w)
    (g : w.asIdeal.inertia (rationalPolynomial n u).Gal) : g • x = x := by
  let : CharP ((𝓞 (rationalPolynomial n u).SplittingField) ⧸ w.asIdeal) p :=
    residue_charP_of_liesOver hp w.asIdeal
  have hnode' : ((u+N : ℕ) : 𝓞 (rationalPolynomial n u).SplittingField) ∈ w.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_natCast] using
      (CharP.cast_eq_zero_iff ((𝓞 (rationalPolynomial n u).SplittingField) ⧸ w.asIdeal) p (u+N)).mpr hnode
  have hi := inertia_fixes_unit_root w.asIdeal n u N hN hnode'
    (integralRoot_isRoot n u x) ((mem_inertiaPacket n u w x).not.mp hx)
    (g : (rationalPolynomial n u).Gal) g.property
  apply Subtype.ext
  exact congrArg (fun z : 𝓞 (rationalPolynomial n u).SplittingField => (z : (rationalPolynomial n u).SplittingField)) hi

/-- A coprime node slope makes the actual inertia packet transitive. -/
theorem inertia_transitive_packet
    (N p : ℕ) (hp : p.Prime) (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (hcop : N.Coprime (padicValNat p (u+N)))
    (x y : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)
    (hx : x ∈ inertiaPacket n u w) (hy : y ∈ inertiaPacket n u w) :
    ∃ g : w.asIdeal.inertia (rationalPolynomial n u).Gal, g • x = y := by
  have hsep := separable_of_large_prime_node n u N p hp hnp hN0 hN hnode
  let L := (rationalPolynomial n u).SplittingField
  let : IsGalois ℚ L := @IsGalois.of_separable_splitting_field _ _ _ _ _
    (rationalPolynomial n u) (IsSplittingField.splittingField _) hsep
  let I := w.asIdeal.inertia (rationalPolynomial n u).Gal
  have hval : ∀ z ∈ orbit I (x : L), (w.valuation L z)^N =
      exp (-((padicValNat p (u+N)*w.asIdeal.ramificationIdx ℤ : ℕ) : ℤ)) := by
    rintro z ⟨g, rfl⟩
    have hmem := inertia_preserves_packet n u w g x hx
    exact heightOne_root_slope n u N p hp w hnp hN0 hN hnode
      (root_isRoot n u (g • x)) (Finset.mem_filter.mp hmem).2
  have hdiv := inertia_orbit_denominator L w (x : L) N (padicValNat p (u+N)) hval
  change N ∣ padicValNat p (u+N) * (orbit I (x : L)).ncard at hdiv
  have hcardeq : (orbit I x).ncard = (orbit I (x : L)).ncard := by
    apply orbit_ncard_eq_of_injective_equivariant Subtype.val Subtype.val_injective
    intro g z
    rfl
  rw [← hcardeq] at hdiv
  have hdiv' : N ∣ (orbit I x).ncard := hcop.dvd_of_dvd_mul_left hdiv
  have hle : N ≤ (orbit I x).ncard := Nat.le_of_dvd
    ((Set.ncard_pos (Finite.finite_mulAction_orbit x)).mpr (MulAction.nonempty_orbit x)) hdiv'
  have hsub : orbit I x ⊆ (inertiaPacket n u w : Set _) := by
    rintro z ⟨g, rfl⟩
    exact inertia_preserves_packet n u w g x hx
  have heq : orbit I x = (inertiaPacket n u w : Set _) :=
    Set.eq_of_subset_of_ncard_le hsub (by
      simpa only [Set.ncard_coe_finset,
        inertiaPacket_card n u N p hp w hnp hN0 hN hnode] using hle)
  have hymem : y ∈ orbit I x := by rw [heq]; exact hy
  exact hymem

/-- For prime node width not dividing the height, an actual inertia
element is a single cycle supported exactly on the node packet. -/
theorem exists_inertia_prime_cycle
    (N p : ℕ) (hNp : N.Prime) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN : N ≤ n) (hnode : p ∣ u+N)
    (hval : ¬N ∣ padicValNat p (u+N)) :
    ∃ g ∈ w.asIdeal.inertia (rationalPolynomial n u).Gal,
      (toPerm g : Equiv.Perm ((rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)).IsCycle ∧
      (toPerm g : Equiv.Perm ((rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)).support.card = N ∧
      (toPerm g : Equiv.Perm ((rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)).support = inertiaPacket n u w := by
  have hfaith : Function.Injective
      (toPermHom (rationalPolynomial n u).Gal ((rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)) := by
    intro g h hgh
    ext (x hx)
    exact congrArg Subtype.val (Equiv.congr_fun hgh (⟨x, hx⟩ : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField))
  apply Primitive.exists_prime_cycle_of_prime_packet hfaith
    (w.asIdeal.inertia (rationalPolynomial n u).Gal) (inertiaPacket n u w) hNp
    (inertiaPacket_card n u N p hp w hnp hNp.pos hN hnode)
  · intro x hx g hg
    exact inertia_fixes_outside_packet n u N p hp w hN hnode x hx ⟨g, hg⟩
  · intro x hx y hy
    obtain ⟨g, hg⟩ := inertia_transitive_packet n u N p hp w hnp hNp.pos hN hnode
      (hNp.coprime_iff_not_dvd.mpr hval) x y hx hy
    exact ⟨g, g.property, hg⟩

end ActualPackets

/-- A prime-width node supplies a single cycle in the actual
splitting-field root action, with the prime ideal chosen internally. -/
theorem exists_galois_prime_cycle (n u N p : ℕ)
    (hNp : N.Prime) (hp : p.Prime) (hnp : n < p) (hN : N ≤ n)
    (hnode : p ∣ u+N) (hval : ¬N ∣ padicValNat p (u+N)) :
    let f := rationalPolynomial n u
    ∃ g : f.Gal,
      (toPerm g : Equiv.Perm (f.rootSet f.SplittingField)).IsCycle ∧
      (toPerm g : Equiv.Perm (f.rootSet f.SplittingField)).support.card = N := by
  let f := rationalPolynomial n u
  let L := f.SplittingField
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
  obtain ⟨g, _, hcycle, hsize, _⟩ :=
    exists_inertia_prime_cycle n u N p hNp hp w hnp hN hnode hval
  exact ⟨g, hcycle, hsize⟩

/-- The prime packet width divides the actual rational Galois-group order. -/
theorem prime_node_dvd_galois_order (n u N p : ℕ)
    (hNp : N.Prime) (hp : p.Prime) (hnp : n < p) (hN : N ≤ n)
    (hnode : p ∣ u+N) (hval : ¬N ∣ padicValNat p (u+N)) :
    N ∣ Nat.card (rationalPolynomial n u).Gal := by
  obtain ⟨g, hcycle, hsize⟩ :=
    exists_galois_prime_cycle n u N p hNp hp hnp hN hnode hval
  have hdiv := (orderOf_map_dvd
    (toPermHom (rationalPolynomial n u).Gal
      ((rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)) g).trans
        (orderOf_dvd_natCard g)
  change orderOf (toPerm g : Equiv.Perm
    ((rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)) ∣
      Nat.card (rationalPolynomial n u).Gal at hdiv
  rwa [hcycle.orderOf, hsize] at hdiv

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- One prime-width node larger than half the degree and leaving at
least three roots outside the packet forces actual alternating containment. -/
theorem containsAlternating_of_prime_node (n u N p : ℕ)
    (hf : Irreducible (rationalPolynomial n u))
    (hNp : N.Prime) (hp : p.Prime) (hnp : n < p)
    (hlarge : n < 2*N) (hfixed : N+3 ≤ n)
    (hnode : p ∣ u+N) (hval : ¬N ∣ padicValNat p (u+N)) :
    ContainsAlternating (rationalPolynomial n u) := by
  have hdeg : (rationalPolynomial n u).natDegree = n := by
    rw [(monic_polynomial n u).natDegree_map, natDegree_polynomial]
  have horder := prime_node_dvd_galois_order n u N p
    hNp hp hnp (by omega) hnode hval
  have hprim := root_action_primitive_of_large_prime_dvd hf hNp
    (by rwa [hdeg]) horder
  exact containsAlternating_of_primitive_large_prime hf hprim hNp
    (by rwa [hdeg]) (by rwa [hdeg]) horder

/-- With a nonsquare discriminant, the same prime-node criterion gives
the full symmetric image on the actual complex roots. -/
theorem symmetric_image_of_prime_node (n u N p : ℕ)
    (hf : Irreducible (rationalPolynomial n u))
    (hNp : N.Prime) (hp : p.Prime) (hnp : n < p)
    (hlarge : n < 2*N) (hfixed : N+3 ≤ n)
    (hnode : p ∣ u+N) (hval : ¬N ∣ padicValNat p (u+N))
    (hdiscr : ¬IsSquare (rationalPolynomial n u).discr) :
    (Gal.galActionHom (rationalPolynomial n u) ℂ).range = ⊤ := by
  have hpos : 0 < (rationalPolynomial n u).natDegree := by
    rw [(monic_polynomial n u).natDegree_map, natDegree_polynomial]
    omega
  exact (GaloisSign.galois_image_of_alternating_containment
    (rationalPolynomial n u) ((monic_polynomial n u).map _) hf.separable hpos
    (containsAlternating_of_prime_node n u N p hf hNp hp hnp hlarge hfixed hnode hval)).2 hdiscr

end Laguerre.Trimmed
