import Laguerre.TrimmedRootSeparation
import Laguerre.ValuationInertia
import Laguerre.InertiaCharacter
import Laguerre.InertiaCharacterOrder
import Laguerre.CyclicPacketCycles

/-!
# Composite-width inertia for trimmed exponentials

The pairwise root valuations make the leading residue character of every
packet root faithful.  Thus actual inertia is cyclic and acts freely on
the entire packet, including when its width is composite.  All valuation
and residue-action hypotheses are derived from the actual prime ideal.
-/

noncomputable section
namespace Laguerre.Trimmed
open Polynomial Finset IsDedekindDomain NumberField MulAction WithZero
open scoped Classical

section ActualInertia
variable (n u : ℕ)
variable [NumberField (rationalPolynomial n u).SplittingField]

/-- The actual inertia character on the graded piece containing a root. -/
def nodeInertiaCharacter
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    (x : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField) :
    w.asIdeal.inertia (rationalPolynomial n u).Gal →*
      IsLocalRing.ResidueField
        (w.valuation (rationalPolynomial n u).SplittingField).valuationSubring :=
  InertiaCharacter.leadingCharacter
    (G := w.asIdeal.inertia (rationalPolynomial n u).Gal)
    (w.valuation (rationalPolynomial n u).SplittingField)
    (fun g z => Newton.valuation_smul_of_inertia w g z)
    (fun g _ hz => Newton.valuation_inertia_sub_lt_one w g hz)
    x.val (splittingField_root_ne_zero n u x)

/-- At any positive-width node, the leading character of each packet
root is faithful on the actual inertia subgroup. -/
theorem nodeInertiaCharacter_injective
    (N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (x : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)
    (hx : x ∈ inertiaPacket n u w) :
    Function.Injective (nodeInertiaCharacter n u w x) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply Subtype.ext
  ext (z hz)
  let y : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField := ⟨z, hz⟩
  have hfix : g • y = y := by
    by_cases hy : y ∈ inertiaPacket n u w
    · have hvalue := inertiaPacket_valuation_eq n u N p hp w hnp hN0 hN hnode y x hy hx
      have hchar : nodeInertiaCharacter n u w y g = 1 := by
        unfold nodeInertiaCharacter
        rw [InertiaCharacter.leadingCharacter_eq_of_value_eq
          (G := w.asIdeal.inertia (rationalPolynomial n u).Gal)
          (w.valuation (rationalPolynomial n u).SplittingField)
          (fun g z => Newton.valuation_smul_of_inertia w g z)
          (fun g _ hz => Newton.valuation_inertia_sub_lt_one w g hz)
          y.val x.val (splittingField_root_ne_zero n u y)
          (splittingField_root_ne_zero n u x) hvalue]
        exact hg
      have hlt := (InertiaCharacter.leadingCharacter_eq_one_iff
        (G := w.asIdeal.inertia (rationalPolynomial n u).Gal)
        (w.valuation (rationalPolynomial n u).SplittingField)
        (fun g z => Newton.valuation_smul_of_inertia w g z)
        (fun g _ hz => Newton.valuation_inertia_sub_lt_one w g hz)
        y.val (splittingField_root_ne_zero n u y) g).mp hchar
      by_contra hne
      have hsep := node_root_difference_valuation n u N p hp w hnp hN0 hN hnode
        (g • y) y hne
      change w.valuation _ (g • y.val-y.val) =
        max (w.valuation _ (g • y.val)) (w.valuation _ y.val) at hsep
      rw [Newton.valuation_smul_of_inertia w g, max_self] at hsep
      rw [hsep] at hlt
      exact lt_irrefl _ hlt
    · exact inertia_fixes_outside_packet n u N p hp w hN hnode y hy g
  exact congrArg Subtype.val hfix

/-- Actual inertia is cyclic for every node width, without a coprimality
assumption on the width and height. -/
theorem node_inertia_isCyclic
    (N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    IsCyclic (w.asIdeal.inertia (rationalPolynomial n u).Gal) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    ((inertiaPacket_card n u N p hp w hnp hN0 hN hnode).symm ▸ hN0)
  exact isCyclic_of_injective_ringHom (nodeInertiaCharacter n u w x)
    (nodeInertiaCharacter_injective n u N p hp w hnp hN0 hN hnode x hx)

/-- The actual inertia action on the packet is free. Consequently every
packet orbit has the full inertia-group cardinality. -/
theorem node_inertia_free_on_packet
    (N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (x : (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField)
    (hx : x ∈ inertiaPacket n u w)
    (g : w.asIdeal.inertia (rationalPolynomial n u).Gal) (hg : g • x = x) : g = 1 := by
  apply nodeInertiaCharacter_injective n u N p hp w hnp hN0 hN hnode x hx
  rw [map_one]
  apply (InertiaCharacter.leadingCharacter_eq_one_iff
    (G := w.asIdeal.inertia (rationalPolynomial n u).Gal)
    (w.valuation (rationalPolynomial n u).SplittingField)
    (fun g z => Newton.valuation_smul_of_inertia w g z)
    (fun g _ hz => Newton.valuation_inertia_sub_lt_one w g hz)
    x.val (splittingField_root_ne_zero n u x) g).mpr
  have he : g • x.val = x.val := congrArg Subtype.val hg
  rw [he, sub_self, map_zero]
  exact (w.valuation _).pos_iff.mpr (splittingField_root_ne_zero n u x)

/-- The actual inertia group has exactly the reduced Newton denominator
as its order, for every positive node width and height. -/
theorem node_inertia_card
    (N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    Nat.card (w.asIdeal.inertia (rationalPolynomial n u).Gal) =
      N / Nat.gcd N (padicValNat p (u+N)) := by
  let L := (rationalPolynomial n u).SplittingField
  let I := w.asIdeal.inertia (rationalPolynomial n u).Gal
  let v := w.valuation L
  let e := padicValNat p (u+N)
  let r := Nat.card I
  let : IsGalois ℚ L := @IsGalois.of_separable_splitting_field _ _ _ _ _
    (rationalPolynomial n u) (IsSplittingField.splittingField _)
    (separable_of_large_prime_node n u N p hp hnp hN0 hN hnode)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    ((inertiaPacket_card n u N p hp w hnp hN0 hN hnode).symm ▸ hN0)
  have hx0 : x.val ≠ 0 := splittingField_root_ne_zero n u x
  have hvx0 : v x.val ≠ 0 := v.ne_zero_iff.mpr hx0
  have hvx : v x.val < 1 := (Finset.mem_filter.mp hx).2
  have hlogneg : (v x.val).log < 0 := by
    apply (WithZero.log_lt_iff_lt_exp hvx0).mpr
    simpa using hvx
  let a := (-(v x.val).log).toNat
  have ha : 0 < a := Int.pos_iff_toNat_pos.mp (neg_pos.mpr hlogneg)
  have haInt : (a : ℤ) = -(v x.val).log := Int.toNat_of_nonneg (by omega)
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have hπ0 : π ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hvalue : v x.val = v (π^a) := by
    rw [map_pow, show v π = WithZero.exp (-1) from hπ,
      ← WithZero.exp_nsmul, Int.nsmul_eq_mul]
    rw [show (a : ℤ)*(-1) = (v x.val).log by omega, WithZero.exp_log hvx0]
  have hcop : Nat.Coprime r a := InertiaCharacter.coprime_card_of_value_eq_pow
    (G := I) v
    (fun g z => Newton.valuation_smul_of_inertia w g z)
    (fun g _ hz => Newton.valuation_inertia_sub_lt_one w g hz)
    x.val π hx0 hπ0 a ha hvalue
    (nodeInertiaCharacter_injective n u N p hp w hnp hN0 hN hnode x hx)
  have hram : w.asIdeal.ramificationIdx ℤ = r :=
    (Newton.card_numberField_inertia_eq_ramificationIdx L w).symm
  have hslope := congrArg WithZero.log
    (node_root_valuation n u N p hp w hnp hN0 hN hnode
      (root_isRoot n u x) hvx)
  simp only [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, Nat.cast_mul,
    hram] at hslope
  have hbalance : N*a = e*r := by
    have hZ : (N : ℤ)*(a : ℤ) = (e : ℤ)*(r : ℤ) := by
      dsimp [e]
      rw [haInt]
      linear_combination -hslope
    exact_mod_cast hZ
  exact InertiaCharacter.denominator_eq_div_gcd hN0 Nat.card_pos hbalance hcop

/-- The complete inertia cycle formula. Mathlib's `cycleType` omits
fixed points, so denominator one gives the empty multiset; otherwise
there are exactly `gcd(N,e)` cycles of length `N/gcd(N,e)`. -/
theorem exists_node_inertia_generator
    (N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 (rationalPolynomial n u).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    let d := N / Nat.gcd N (padicValNat p (u+N))
    let I := w.asIdeal.inertia (rationalPolynomial n u).Gal
    let X := (rationalPolynomial n u).rootSet (rationalPolynomial n u).SplittingField
    ∃ g : I, Subgroup.zpowers g = ⊤ ∧ orderOf g = d ∧
      (∀ x ∈ inertiaPacket n u w,
        Function.minimalPeriod (MulAction.toPermHom I X g) x = d) ∧
      (MulAction.toPermHom I X g).cycleType =
        if d = 1 then 0 else Multiset.replicate (Nat.gcd N (padicValNat p (u+N))) d := by
  let : IsCyclic (w.asIdeal.inertia (rationalPolynomial n u).Gal) :=
    node_inertia_isCyclic n u N p hp w hnp hN0 hN hnode
  obtain ⟨g, hgen, hord, hperiod, hcycle⟩ := exists_generator_packet_cycles
    (I := w.asIdeal.inertia (rationalPolynomial n u).Gal) (inertiaPacket n u w)
    (node_inertia_free_on_packet n u N p hp w hnp hN0 hN hnode)
    (fun g x hx => inertia_fixes_outside_packet n u N p hp w hN hnode x hx g)
  have hcard := node_inertia_card n u N p hp w hnp hN0 hN hnode
  refine ⟨g, hgen, hord.trans hcard, fun x hx => (hperiod x hx).trans hcard, ?_⟩
  rw [inertiaPacket_card n u N p hp w hnp hN0 hN hnode, hcard,
    Nat.div_div_self (Nat.gcd_dvd_left _ _) hN0.ne'] at hcycle
  exact hcycle

end ActualInertia

/-- Every large-prime node supplies the complete composite-width cycle
type in the actual Galois group. The prime above `p` and the number-field
structure on the splitting field are constructed internally. -/
theorem exists_galois_node_cycle_type (n u N p : ℕ)
    (hp : p.Prime) (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n)
    (hnode : p ∣ u+N) :
    let f := rationalPolynomial n u
    let d := N / Nat.gcd N (padicValNat p (u+N))
    ∃ g : f.Gal, orderOf g = d ∧
      (MulAction.toPerm g : Equiv.Perm (f.rootSet f.SplittingField)).cycleType =
        if d = 1 then 0 else Multiset.replicate (Nat.gcd N (padicValNat p (u+N))) d := by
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
  obtain ⟨g, _, hord, _, hcycle⟩ :=
    exists_node_inertia_generator n u N p hp w hnp hN0 hN hnode
  exact ⟨g.val, (Subgroup.orderOf_coe g).trans hord, hcycle⟩

end Laguerre.Trimmed
