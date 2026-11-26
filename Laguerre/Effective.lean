import Laguerre.Discriminant
import Laguerre.GaloisSign
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.NumberTheory.Bertrand
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Finset.Prod
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.NormNum

/-!
# Finite group actions in the effective specialization argument

An arithmetic decomposition group acts on a coset space.  In the manuscript
its orbits count the closed points lying above infinity.  The proofs below identify
these orbits with double cosets, compute the orders of cyclic normalizers, and
derive the prime-divisor and primitivity criteria. Jordan's general prime-cycle
implication is an explicit theorem argument.
The required prime interval follows from the central-binomial estimates in
mathlib's proof of Bertrand's postulate.
The small-degree cases are proved without a classification of finite groups.
The final section proves generic irreducibility over the rational function field by
Eisenstein, identifies a simple zero of Schur's generic discriminant, and
gives the permutation-group implication from the two cited finite inertia types. The curve-theoretic application of Runge's theorem is in
the manuscript.
-/

namespace Laguerre.Effective

open MulAction

section Actions

variable (D X : Type*) [Group D] [MulAction D X] [Finite D] [Finite X]

/-- The union of all the orbits has at most `|D|` times as many points as orbits. -/
theorem card_le_orbitCount_mul :
    Nat.card X ≤ Nat.card (orbitRel.Quotient D X) * Nat.card D := by
  let f : X → Σ g : D, fixedBy X g := fun x ↦ ⟨1, x, one_smul D x⟩
  have hf : Function.Injective f := by
    intro x y h
    exact congrArg (fun z : Σ g : D, fixedBy X g ↦ (z.2 : X)) h
  have h := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup D X), Nat.card_prod] at h

/-- Orbit-counting part of Proposition `decomposition-runge` for a general bound `k`. -/
theorem orbitCount_gt_of_card_gt {k : ℕ} (h : Nat.card D * k < Nat.card X) :
    k < Nat.card (orbitRel.Quotient D X) := by
  by_contra! h'
  exact (not_lt_of_ge ((card_le_orbitCount_mul D X).trans
    ((Nat.mul_le_mul_right _ h').trans_eq (Nat.mul_comm _ _)))) h

omit [Finite D] [Finite X] in
/-- Orbit-stabilizer in the transitive case, stated as divisibility. -/
theorem card_dvd_of_pretransitive [Nonempty X] (h : IsPretransitive D X) :
    Nat.card X ∣ Nat.card D := by
  let x : X := Classical.choice ‹Nonempty X›
  have horbit : orbit D x = Set.univ := orbit_eq_univ _ _
  have e : orbit D x ≃ X := (Equiv.setCongr horbit).trans (Equiv.Set.univ X)
  refine ⟨Nat.card (stabilizer D x), ?_⟩
  rw [← Nat.card_congr e, ← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup D x)]

omit [Finite D] in
/-- If the degree has a divisor absent from the group order, infinity has at least two orbits. -/
theorem one_lt_orbitCount_of_dvd [Nonempty X] {p : ℕ}
    (hX : p ∣ Nat.card X) (hD : ¬ p ∣ Nat.card D) :
    1 < Nat.card (orbitRel.Quotient D X) := by
  classical
  let := Fintype.ofFinite (orbitRel.Quotient D X)
  rw [Nat.card_eq_fintype_card]
  by_contra! h
  have hsub := Fintype.card_le_one_iff_subsingleton.mp h
  have htrans := (pretransitive_iff_subsingleton_quotient D X).mpr hsub
  exact hD (hX.trans (card_dvd_of_pretransitive D X htrans))

end Actions

/-- A commuting action preserves the set of fixed points of a permutation.
A fixed point and a moved point therefore lie in distinct orbits. -/
theorem not_pretransitive_of_fixed_and_moved
    {D X : Type*} [Group D] [MulAction D X] (σ : Equiv.Perm X)
    (hc : ∀ (g : D) (x : X), σ (g • x) = g • σ x) {u v : X}
    (hu : σ u = u) (hv : σ v ≠ v) : ¬ IsPretransitive D X := by
  intro h
  obtain ⟨g, rfl⟩ := h.exists_smul_eq u v
  exact hv ((hc g u).trans (congrArg (g • ·) hu))

/-- All small degrees in the use of Nagura's theorem admit a prime strictly above
half the degree and at most three below the degree. -/
theorem prime_between_small_degrees {n : ℕ} (hn : 8 ≤ n) (hn' : n ≤ 50) :
    ∃ p : ℕ, p.Prime ∧ n < 2 * p ∧ p + 3 ≤ n := by
  by_cases h₁ : n < 10
  · exact ⟨5, by decide, by omega, by omega⟩
  by_cases h₂ : n < 14
  · exact ⟨7, by decide, by omega, by omega⟩
  by_cases h₃ : n < 22
  · exact ⟨11, by decide, by omega, by omega⟩
  by_cases h₄ : n < 26
  · exact ⟨13, by decide, by omega, by omega⟩
  by_cases h₅ : n < 34
  · exact ⟨17, by decide, by omega, by omega⟩
  by_cases h₆ : n < 46
  · exact ⟨23, by decide, by omega, by omega⟩
  exact ⟨29, by decide, by omega, by omega⟩

/-- An element normalizing a subgroup of order two must centralize its generator. -/
theorem normalizer_zpowers_le_centralizer_of_order_two
    {G : Type*} [Group G] [Finite G] {σ : G} (hσ : orderOf σ = 2) :
    Subgroup.normalizer (Subgroup.zpowers σ : Set G) ≤ Subgroup.centralizer {σ} := by
  classical
  intro g hg
  have hc := (Subgroup.mem_normalizer_iff.mp hg σ).mp (Subgroup.mem_zpowers σ)
  change g * σ * g⁻¹ ∈ Subgroup.zpowers σ at hc
  rw [mem_zpowers_iff_mem_range_orderOf, hσ] at hc
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hc
  have hk' : k < 2 := Finset.mem_range.mp hk
  have hne : σ ≠ 1 := by intro h; simp [h] at hσ
  have hconj : g * σ * g⁻¹ = σ := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [pow_zero] at he
      have he' := congrArg (fun t : G ↦ g⁻¹ * t * g) he
      simp [mul_assoc] at he'
      exact (hne he'.symm).elim
    · simpa using he.symm
  exact Subgroup.mem_centralizer_singleton_iff.mpr ((mul_inv_eq_iff_eq_mul.mp hconj))

/-- Centralizer order for a product of `k` disjoint transpositions. Mathlib's
`cycleType` records the nontrivial cycles, so fixed points contribute separately. -/
theorem card_centralizer_transpositions {X : Type*} [Fintype X] [DecidableEq X]
    {σ : Equiv.Perm X} {k : ℕ} (h : σ.cycleType = Multiset.replicate k 2) :
    Nat.card (Subgroup.centralizer {σ}) =
      (Fintype.card X - 2 * k).factorial * 2 ^ k * k.factorial := by
  rw [Equiv.Perm.nat_card_centralizer, h, Multiset.prod_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_comm k 2]
  cases k with
  | zero => simp
  | succ k =>
    rw [Multiset.toFinset_replicate, if_neg (Nat.succ_ne_zero _), Finset.prod_singleton,
      Multiset.count_replicate_self]

/-- The normalizer of Hermite inertia has order prime to every odd prime
strictly above half the degree. This is the form needed for the Laguerre cover. -/
theorem not_dvd_normalizer_hermite_inertia {X : Type*} [Fintype X] [DecidableEq X]
    {σ : Equiv.Perm X} {p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hhalf : Fintype.card X < 2 * p) (hσ : orderOf σ = 2)
    (ht : σ.cycleType = Multiset.replicate (Fintype.card X / 2) 2) :
    ¬ p ∣ Nat.card (Subgroup.normalizer (Subgroup.zpowers σ : Set (Equiv.Perm X))) := by
  intro hd
  have hc := hd.trans (Subgroup.card_dvd_of_le
    (normalizer_zpowers_le_centralizer_of_order_two hσ))
  rw [card_centralizer_transpositions ht] at hc
  rcases hp.dvd_mul.mp hc with ha | hb
  · rcases hp.dvd_mul.mp ha with hf | ht
    · have := hp.dvd_factorial.mp hf
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow ht)
      omega
  · have := hp.dvd_factorial.mp hb
    omega

/-- A large prime factor of a permutation subgroup's order yields a single
prime-length cycle, as used in the Jordan index argument. -/
theorem exists_prime_cycle_of_dvd_card {X : Type*} [Fintype X]
    (H : Subgroup (Equiv.Perm X)) {p : ℕ} (hp : p.Prime)
    (hhalf : Fintype.card X < 2 * p) (hd : p ∣ Nat.card H) :
    ∃ σ ∈ H, Equiv.Perm.IsCycle σ ∧ orderOf σ = p := by
  let := Fact.mk hp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
  have ho : orderOf (g : Equiv.Perm X) = p := (Subgroup.orderOf_coe g).trans hg
  exact ⟨g, g.property, Equiv.Perm.isCycle_of_prime_order' (ho ▸ hp) (ho ▸ hhalf), ho⟩

open scoped Pointwise

private theorem card_orbit_zpowers_of_moved {G X : Type*} [Group G] [MulAction G X]
    [Finite X] {g : G} {p : ℕ} (hp : p.Prime) (hg : orderOf g = p)
    {x : X} (hx : g • x ≠ x) : (orbit (Subgroup.zpowers g) x).ncard = p := by
  let P := Subgroup.zpowers g
  have hd := (stabilizer P x).index_dvd_card
  rw [index_stabilizer, show Nat.card P = p from (Nat.card_zpowers g).trans hg] at hd
  have hgt : 1 < (orbit P x).ncard := by
    apply Set.one_lt_ncard_iff_nontrivial.mpr
    exact ⟨g • x, mem_orbit x (⟨g, Subgroup.mem_zpowers g⟩ : P), x, mem_orbit_self x, hx⟩
  exact (Nat.dvd_prime hp).mp hd |>.resolve_left (by omega)

/-- A transitive permutation subgroup whose order is divisible by a prime
above half the degree is primitive. For a block containing a moved point,
either the block or its family of translates contains a full orbit of size `p`. -/
theorem preprimitive_of_large_prime_dvd {X : Type*} [Fintype X]
    (H : Subgroup (Equiv.Perm X)) [IsPretransitive H X] {p : ℕ} (hp : p.Prime)
    (hhalf : Fintype.card X < 2 * p) (hd : p ∣ Nat.card H) :
    IsPreprimitive H X := by
  classical
  let := Fact.mk hp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
  have hmoved : ∃ x : X, g • x ≠ x := by
    by_contra! hall
    have hone : (g : Equiv.Perm X) = 1 := Equiv.ext hall
    have : g = 1 := Subtype.ext hone
    rw [this, orderOf_one] at hg
    exact hp.ne_one hg.symm
  obtain ⟨x, hx⟩ := hmoved
  have hn : Nat.card X < 2 * p := by simpa using hhalf
  apply IsPreprimitive.of_isTrivialBlock_base x
  intro B hxB hB
  by_cases h : g • B = B
  · right
    have hstab : Subgroup.zpowers g ≤ stabilizer H B := Subgroup.zpowers_le.mpr h
    have hsubset : orbit (Subgroup.zpowers g) x ⊆ B := by
      rintro _ ⟨a, rfl⟩
      have heq := mem_stabilizer_iff.mp (hstab a.property)
      exact heq ▸ Set.smul_mem_smul_set hxB
    have hcard := Set.ncard_le_ncard hsubset
    rw [card_orbit_zpowers_of_moved hp hg hx] at hcard
    exact hB.eq_univ_of_card_lt (by omega)
  · left
    have hcard := Set.ncard_le_ncard (orbit_subgroup_subset (Subgroup.zpowers g) B)
    rw [card_orbit_zpowers_of_moved hp hg h] at hcard
    exact hB.subsingleton_of_card_lt (by omega)


private theorem cycleType_pow_of_coprime {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) {k : ℕ} (hk : k.Coprime (orderOf σ)) :
    (σ ^ k).cycleType = σ.cycleType := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one => simp
  | base_cycles σ h =>
    rw [(h.pow_iff.mpr hk).cycleType, h.cycleType, Equiv.Perm.support_pow_coprime hk]
  | induction_disjoint σ τ hd _ hσ hτ =>
    rw [hd.orderOf] at hk
    rw [hd.commute.mul_pow, (hd.pow_disjoint_pow k k).cycleType_mul,
      hd.cycleType_mul, hσ (hk.coprime_dvd_right (Nat.dvd_lcm_left _ _)),
      hτ (hk.coprime_dvd_right (Nat.dvd_lcm_right _ _))]

/-- Every automorphism of a cyclic subgroup of a symmetric group is induced
by conjugation in the symmetric group. -/
private theorem normalizerMap_surjective {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) : Function.Surjective (Subgroup.zpowers σ).normalizerMonoidHom := by
  intro f
  let S := Subgroup.zpowers σ
  let gen : S := ⟨σ, Subgroup.mem_zpowers σ⟩
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (f gen).property
  change σ ^ k = (f gen : Equiv.Perm X) at hk
  have horder : orderOf (σ ^ k) = orderOf σ := by
    rw [hk, Subgroup.orderOf_coe, f.orderOf_eq]
    exact (Subgroup.orderOf_coe gen).symm
  rw [orderOf_pow, Nat.div_eq_self] at horder
  have hcop : k.Coprime (orderOf σ) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    exact horder.resolve_left (orderOf_pos _).ne'
  obtain ⟨g, hconj⟩ := isConj_iff.mp
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (cycleType_pow_of_coprime σ hcop).symm)
  have hmap : ∀ x : S, g * (x : Equiv.Perm X) * g⁻¹ = (f x : Equiv.Perm X) := by
    intro x
    obtain ⟨i, hi⟩ := x.property
    have hgen : gen ^ i = x := Subtype.ext hi
    rw [← hgen, map_zpow, Subgroup.coe_zpow, Subgroup.coe_zpow]
    change g * σ ^ i * g⁻¹ = (f gen : Equiv.Perm X) ^ i
    rw [← hk, ← hconj, conj_zpow]
  have hnorm : g ∈ Subgroup.normalizer (S : Set (Equiv.Perm X)) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro x
    constructor
    · intro hx
      rw [hmap ⟨x, hx⟩]
      exact (f ⟨x, hx⟩).property
    · intro hx
      obtain ⟨y, hy⟩ := f.surjective ⟨_, hx⟩
      have he := (hmap y).trans (congrArg Subtype.val hy)
      have he' := congrArg (fun t : Equiv.Perm X ↦ g⁻¹ * t * g) he
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at he'
      exact he' ▸ y.property
  refine ⟨⟨g, hnorm⟩, ?_⟩
  ext x : 1
  exact Subtype.ext (hmap x)

private theorem centralizer_zpowers_eq {G : Type*} [Group G] (g : G) :
    Subgroup.centralizer (Subgroup.zpowers g : Set G) = Subgroup.centralizer {g} := by
  apply le_antisymm
  · exact Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers g))
  · rw [Subgroup.le_centralizer_iff, Subgroup.zpowers_le]
    intro x hx
    exact Subgroup.mem_centralizer_singleton_iff.mp hx

/-- Order of the normalizer of a cyclic permutation group. The fixed points are
encoded by the first factorial, since Mathlib omits them from `cycleType`. -/
theorem card_normalizer_zpowers {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers σ : Set (Equiv.Perm X))) =
      (orderOf σ).totient * ((Fintype.card X - σ.cycleType.sum).factorial *
        σ.cycleType.prod * ∏ d ∈ σ.cycleType.toFinset, (σ.cycleType.count d).factorial) := by
  let S := Subgroup.zpowers σ
  let f := S.normalizerMonoidHom
  have hsurj : Function.Surjective f := normalizerMap_surjective σ
  have hindex : f.ker.index = (orderOf σ).totient := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
      Subgroup.card_top, IsCyclic.card_mulAut, Nat.card_zpowers]
  have hker : Nat.card f.ker = Nat.card (Subgroup.centralizer {σ}) := by
    rw [show f.ker = _ from S.normalizerMonoidHom_ker,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer _)).toEquiv,
      centralizer_zpowers_eq]
  rw [← f.ker.index_mul_card, hindex, hker, Equiv.Perm.nat_card_centralizer]

/-- For an odd prime above half the degree, the only possible sources of that
prime in the cyclic normalizer are a cycle of that length or enough fixed points. -/
theorem not_dvd_normalizer_iff {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) {p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hhalf : Fintype.card X < 2 * p) :
    ¬ p ∣ Nat.card (Subgroup.normalizer (Subgroup.zpowers σ : Set (Equiv.Perm X))) ↔
      p ∉ σ.cycleType ∧ Fintype.card (Function.fixedPoints σ) < p := by
  rw [card_normalizer_zpowers, σ.card_fixedPoints]
  constructor
  · intro hn
    constructor
    · intro h
      exact hn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Multiset.dvd_prod h) _) _) _)
    · by_contra! hf
      exact hn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (hp.dvd_factorial.mpr hf) _) _) _)
  · rintro ⟨hno, hfix⟩
    have hprod : ¬ p ∣ σ.cycleType.prod := by
      intro hd
      obtain ⟨d, hmem, hdiv⟩ := hp.prime.exists_mem_multiset_dvd hd
      have hle := (Equiv.Perm.le_card_support_of_mem_cycleType hmem).trans σ.support.card_le_univ
      have hpos := Equiv.Perm.two_le_of_mem_cycleType hmem
      have he := Nat.eq_of_dvd_of_lt_two_mul (by omega : d ≠ 0) hdiv (by omega)
      exact hno (he ▸ hmem)
    have horder : ¬ p ∣ orderOf σ := by
      intro hd
      rw [← σ.lcm_cycleType] at hd
      exact hprod (hd.trans (Multiset.lcm_dvd.mpr fun d h ↦ Multiset.dvd_prod h))
    have htot : ¬ p ∣ (orderOf σ).totient := by
      rw [Nat.totient_eq_div_primeFactors_mul]
      intro hd
      rcases hp.dvd_mul.mp hd with hdiv | hdiv
      · exact horder (hdiv.trans (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd _)))
      obtain ⟨q, hq, hdiv⟩ := hp.prime.exists_mem_finset_dvd hdiv
      have hq' := Nat.prime_of_mem_primeFactors hq
      have hfac := (Nat.dvd_of_mem_primeFactors hq).trans (orderOf_dvd_card (x := σ))
      rw [Fintype.card_perm] at hfac
      have hqle := hq'.dvd_factorial.mp hfac
      have he := Nat.eq_of_dvd_of_lt_two_mul (by have := hq'.two_le; omega : q - 1 ≠ 0)
        hdiv (by omega)
      have ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
      have ⟨v, hv⟩ := hq'.odd_of_ne_two (by omega)
      omega
    have hnum : Multiset.card σ.cycleType * 2 ≤ σ.cycleType.sum := by
      simpa using Multiset.card_nsmul_le_sum (s := σ.cycleType)
        (fun d h ↦ Equiv.Perm.two_le_of_mem_cycleType h)
    rw [σ.sum_cycleType] at hnum
    have hsup := σ.support.card_le_univ
    intro hd
    rcases hp.dvd_mul.mp hd with ht | hc
    · exact htot ht
    rcases hp.dvd_mul.mp hc with h | h
    · rcases hp.dvd_mul.mp h with hf | hf
      · exact (not_le_of_gt hfix) (hp.dvd_factorial.mp hf)
      · exact hprod hf
    · obtain ⟨d, _, hd⟩ := hp.prime.exists_mem_finset_dvd h
      have := hp.dvd_factorial.mp hd
      have := Multiset.count_le_card d σ.cycleType
      omega


/-- The precise external implication of Jordan's prime-cycle theorem (Dixon and
Mortimer, Theorem 3.3E) used below. -/
def JordanPrimeCycle (X : Type*) [Fintype X] [DecidableEq X] (p : ℕ) : Prop :=
  ∀ H : Subgroup (Equiv.Perm X), IsPreprimitive H X →
    (∃ σ ∈ H, Equiv.Perm.IsCycle σ ∧ orderOf σ = p) → alternatingGroup X ≤ H

/-- The index conclusion of Lemma `jordan-index`, with the cited external
Jordan implication isolated as an argument. -/
theorem prime_dvd_index_of_missing_alternating {X : Type*} [Fintype X] [DecidableEq X]
    (H : Subgroup (Equiv.Perm X)) [IsPretransitive H X] {p : ℕ} (hp : p.Prime)
    (hhalf : Fintype.card X < 2 * p) (hpdeg : p ≤ Fintype.card X)
    (hJordan : JordanPrimeCycle X p) (hmiss : ¬ alternatingGroup X ≤ H) :
    ¬ p ∣ Nat.card H ∧ p ∣ H.index := by
  have hn : ¬ p ∣ Nat.card H := by
    intro hd
    exact hmiss (hJordan H (preprimitive_of_large_prime_dvd H hp hhalf hd)
      (exists_prime_cycle_of_dvd_card H hp hhalf hd))
  have hdiv : p ∣ H.index * Nat.card H := by
    rw [H.index_mul_card, Nat.card_eq_fintype_card, Fintype.card_perm]
    exact hp.dvd_factorial.mpr hpdeg
  exact ⟨hn, (hp.dvd_mul.mp hdiv).resolve_right hn⟩

/-- Finite-group part of Theorem `infinity-cycle`: every subgroup corresponding
to an irreducible specialization missing the alternating group has more than
one decomposition-group orbit on its coset space. -/
theorem multiple_orbits_at_infinity {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) (D H : Subgroup (Equiv.Perm X)) [IsPretransitive H X]
    (hD : D ≤ Subgroup.normalizer (Subgroup.zpowers σ : Set (Equiv.Perm X)))
    {p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hhalf : Fintype.card X < 2 * p) (hpdeg : p + 3 ≤ Fintype.card X)
    (hcycle : p ∉ σ.cycleType) (hfix : Fintype.card (Function.fixedPoints σ) < p)
    (hJordan : JordanPrimeCycle X p) (hmiss : ¬ alternatingGroup X ≤ H) :
    1 < Nat.card (orbitRel.Quotient D (Equiv.Perm X ⧸ H)) := by
  have hi := (prime_dvd_index_of_missing_alternating H hp hhalf (by omega) hJordan hmiss).2
  rw [Subgroup.index_eq_card] at hi
  apply one_lt_orbitCount_of_dvd D (Equiv.Perm X ⧸ H) hi
  intro hd
  exact ((not_dvd_normalizer_iff σ hp hodd hhalf).mpr ⟨hcycle, hfix⟩)
    (hd.trans (Subgroup.card_dvd_of_le hD))

open Finset Nat

/-- The upper end of Bertrand's interval can be shortened by two for
large arguments. In Erdős's central-binomial argument, the possible prime
`2m - 1` takes the place of `1` in the count of small prime factors. -/
private theorem prime_below_shortened_double (m : ℕ) (hm : 512 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ p + 3 ≤ 2 * m := by
  by_contra! hnone
  let f := fun p : ℕ ↦ p ^ m.centralBinom.factorization p
  let T := (range (2 * m + 1)).filter
    (fun p ↦ p.Prime ∧ (p ≤ 2 * m / 3 ∨ p = 2 * m - 1))
  have hm₂ : 0 < 2 * m := by omega
  have ht : (∏ p ∈ T, f p) = m.centralBinom := by
    rw [← m.prod_pow_factorization_centralBinom]
    apply Finset.prod_filter_of_ne
    intro p hp hf
    have hp' : p ≤ 2 * m := by simpa using hp
    have hpP : p.Prime := by
      by_contra hh
      exact hf (by simp [f, factorization_eq_zero_of_not_prime m.centralBinom hh])
    refine ⟨hpP, ?_⟩
    by_cases h : p ≤ m
    · left
      by_contra! hh
      have hz := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (by omega : 2 < m) h (by omega)
      exact hf (by simp [f, hz])
    · right
      have hnear := hnone p hpP (by omega)
      obtain ⟨k, hk⟩ := hpP.odd_of_ne_two (by omega)
      omega
  let small := fun p : ℕ ↦ p ≤ sqrt (2*m) ∨ p = 2*m-1
  have hs : (T.filter small).card ≤ sqrt (2*m) := by
    have hsubset : T.filter small ⊆ insert (2*m-1) (Icc 2 (sqrt (2*m))) := by
      intro p hp
      have hpT := (mem_filter.mp hp).1
      have hpP := (mem_filter.mp hpT).2.1
      rcases (mem_filter.mp hp).2 with h | h
      · exact mem_insert_of_mem (mem_Icc.mpr ⟨hpP.two_le, h⟩)
      · exact mem_insert.mpr (Or.inl h)
    have hcard := (card_le_card hsubset).trans (card_insert_le _ _)
    rw [Nat.card_Icc] at hcard
    have := Nat.sqrt_pos.mpr hm₂
    omega
  have hsmall : (∏ p ∈ T.filter small, f p) ≤ (2*m) ^ sqrt (2*m) := by
    calc
      _ ≤ ∏ _p ∈ T.filter small, 2*m :=
        Finset.prod_le_prod' (fun p _ ↦ Nat.pow_factorization_choose_le hm₂)
      _ ≤ _ := by rw [Finset.prod_const]; exact pow_right_mono₀ hm₂ hs
  have hlarge : (∏ p ∈ T.filter (fun p ↦ ¬small p), f p) ≤ 4 ^ (2*m/3) := by
    apply le_trans _ (primorial_le_four_pow _)
    calc
      _ ≤ ∏ p ∈ T.filter (fun p ↦ ¬ small p), p := by
        apply Finset.prod_le_prod'
        intro p hp
        obtain ⟨hT, hc⟩ := mem_filter.mp hp
        have hP := (mem_filter.mp hT).2.1
        have hs : sqrt (2*m) < p := lt_of_not_ge (fun h ↦ hc (Or.inl h))
        have he : m.centralBinom.factorization p ≤ 1 := Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hs)
        exact (pow_right_mono₀ hP.one_lt.le he).trans (pow_one p).le
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          obtain ⟨hT, hc⟩ := mem_filter.mp hp
          obtain ⟨hP, hr⟩ := (mem_filter.mp hT).2
          exact mem_filter.mpr ⟨mem_range.mpr (by
            have := hr.resolve_right (fun h ↦ hc (Or.inr h)); omega), hP⟩
        · exact fun p hp _ ↦ (mem_filter.mp hp).2.one_lt.le
  have hb : m.centralBinom ≤ (2*m) ^ sqrt (2*m) * 4 ^ (2*m/3) := by
    rw [← ht, ← Finset.prod_filter_mul_prod_filter_not T small]
    exact Nat.mul_le_mul hsmall hlarge
  have hlow := Nat.four_pow_lt_mul_centralBinom m (by omega)
  have hup : m * m.centralBinom ≤ 4^m := (Nat.mul_le_mul_left m hb).trans (by
    rw [← mul_assoc]; exact bertrand_main_inequality hm)
  exact (not_lt_of_ge hup) hlow

/-- Every degree `n ≥ 8` admits a prime strictly above half the degree and
at least three below the degree. -/
theorem prime_between_degrees {n : ℕ} (hn : 8 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < 2*p ∧ p+3 ≤ n := by
  by_cases h₀ : n ≤ 50
  · exact prime_between_small_degrees hn h₀
  by_cases h₁ : n < 58
  · exact ⟨29, by norm_num1, by omega, by omega⟩
  by_cases h₂ : n < 106
  · exact ⟨53, by norm_num1, by omega, by omega⟩
  by_cases h₃ : n < 202
  · exact ⟨101, by norm_num1, by omega, by omega⟩
  by_cases h₄ : n < 394
  · exact ⟨197, by norm_num1, by omega, by omega⟩
  by_cases h₅ : n < 778
  · exact ⟨389, by norm_num1, by omega, by omega⟩
  by_cases h₆ : n < 1024
  · exact ⟨773, by norm_num1, by omega, by omega⟩
  obtain ⟨p, hp, h₁, h₂⟩ := prime_below_shortened_double (n/2) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

/-- The stabilizer of a coset is the conjugate of the defining subgroup. -/
theorem stabilizer_coset {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    stabilizer G (g : G ⧸ H) = H.map (MulAut.conj g).toMonoidHom := by
  have he : (g : G ⧸ H) = g • ((1 : G) : G ⧸ H) := by
    simp [smul_eq_mul]
  rw [he, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]

open Equiv.Perm

/-- Jordan's implication for the prime three is already proved in mathlib. -/
theorem jordan_three {X : Type*} [Fintype X] [DecidableEq X] : JordanPrimeCycle X 3 := by
  rintro H hprim ⟨u, hu, hc, ho⟩
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim
    (card_support_eq_three_iff.mp (hc.orderOf.symm.trans ho)) hu

/-- In degree five, the prime three suffices. -/
theorem multiple_orbits_degree_five {X : Type*} [Fintype X] [DecidableEq X]
    (hn : Fintype.card X = 5) (σ : Equiv.Perm X) (D H : Subgroup (Equiv.Perm X))
    [IsPretransitive H X] (hD : D ≤ Subgroup.centralizer {σ})
    (ht : σ.cycleType = Multiset.replicate 2 2) (hmiss : ¬ alternatingGroup X ≤ H) :
    1 < Nat.card (orbitRel.Quotient D (Equiv.Perm X ⧸ H)) := by
  have hi := (prime_dvd_index_of_missing_alternating H Nat.prime_three
    (by omega) (by omega) jordan_three hmiss).2
  rw [Subgroup.index_eq_card] at hi
  apply one_lt_orbitCount_of_dvd D (Equiv.Perm X ⧸ H) hi
  intro h
  have hd := h.trans (Subgroup.card_dvd_of_le hD)
  rw [card_centralizer_transpositions ht, hn] at hd
  norm_num at hd

/-- Reversing a product of two subgroups exchanges their coset actions. -/
private theorem pretransitive_cosets_reverse {G : Type*} [Group G] (D H : Subgroup G)
    (h : IsPretransitive D (G ⧸ H)) : IsPretransitive H (G ⧸ D) := by
  apply (isPretransitive_iff_base ((1 : G) : G ⧸ D)).mpr
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨d, hd⟩ := h.exists_smul_eq ((1 : G) : G ⧸ H) (g⁻¹ : G)
  change ((d.val * 1 : G) : G ⧸ H) = _ at hd
  rw [mul_one, QuotientGroup.eq] at hd
  refine ⟨⟨g * d.val, by simpa using H.inv_mem hd⟩, ?_⟩
  apply QuotientGroup.eq.mpr
  change ((g * d.val) * 1)⁻¹ * g ∈ D
  simp [mul_assoc]

private def pairSwap : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5

private def doubleTriple : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 4 5

private def singleTriple : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 1 2

private theorem commuting_cycle_types {X : Type*} [Fintype X] [DecidableEq X]
    (hx : 6 ≤ Fintype.card X) :
    ∃ r s u : Equiv.Perm X, r.cycleType = Multiset.replicate 3 2 ∧
      s.cycleType = Multiset.replicate 2 3 ∧ Commute r s ∧ u.IsThreeCycle := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin 6) ≤
    Fintype.card X from by simpa using hx)
  let f := Equiv.Perm.extendDomainHom (Equiv.ofInjective e e.injective)
  refine ⟨f pairSwap, f doubleTriple, f singleTriple, ?_, ?_, ?_, ?_⟩
  · rw [show (f pairSwap).cycleType = pairSwap.cycleType from cycleType_extendDomain _]
    decide
  · rw [show (f doubleTriple).cycleType = doubleTriple.cycleType from cycleType_extendDomain _]
    decide
  · exact (show Commute pairSwap doubleTriple by change pairSwap * doubleTriple = doubleTriple * pairSwap; decide).map f
  · change (f singleTriple).cycleType = {3}
    rw [show (f singleTriple).cycleType = singleTriple.cycleType from cycleType_extendDomain _]
    decide



/-- A pair of disjoint triples preserves a matching: pair corresponding
positions in their two cycles. The same calculation fixes a seventh point. -/
private theorem fixed_matching_of_two_triples {X : Type*} [Fintype X] [DecidableEq X]
    (hx : 6 ≤ Fintype.card X) {σ u : Equiv.Perm X}
    (hσ : σ.cycleType = Multiset.replicate 3 2) (hu : u.cycleType = Multiset.replicate 2 3) :
    ∃ x : Equiv.Perm X ⧸ Subgroup.centralizer {σ}, u • x = x := by
  obtain ⟨r, s, -, hr, hs, hcomm, -⟩ := commuting_cycle_types hx
  obtain ⟨k, hk⟩ := isConj_iff.mp (isConj_of_cycleType_eq (hr.trans hσ.symm))
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_of_cycleType_eq (hs.trans hu.symm))
  refine ⟨((g * k⁻¹ : Equiv.Perm X) : Equiv.Perm X ⧸ Subgroup.centralizer {σ}), ?_⟩
  apply QuotientGroup.eq.mpr
  have hc := hcomm.map (MulAut.conj k)
  change Commute (k * r * k⁻¹) (k * s * k⁻¹) at hc
  rw [hk] at hc
  rw [Subgroup.mem_centralizer_singleton_iff]
  change (u * (g * k⁻¹))⁻¹ * (g * k⁻¹) * σ = σ * ((u * (g * k⁻¹))⁻¹ * (g * k⁻¹))
  rw [← hg]
  simpa [mul_assoc] using hc.symm.inv_left.eq

/-- If a prime does not divide the subgroup index, some conjugate of each
element of that prime order lies in the subgroup. -/
private theorem exists_conjugate_mem_of_prime_not_dvd_index {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (H : Subgroup G) (hindex : ¬ p ∣ H.index)
    {u : G} (hu : orderOf u = p) : ∃ v ∈ H, IsConj u v := by
  let := Fact.mk hp
  let U := Subgroup.zpowers u
  have hU : IsPGroup p U := IsPGroup.of_card (n := 1) (by simp [U, Nat.card_zpowers, hu])
  obtain ⟨q, hq⟩ := hU.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ H) hindex
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hstab : u ∈ stabilizer G (g : G ⧸ H) :=
    hq (⟨u, Subgroup.mem_zpowers u⟩ : U)
  rw [stabilizer_coset] at hstab
  obtain ⟨v, hv, hvu⟩ := hstab
  exact ⟨v, hv, (isConj_iff.mpr ⟨g, hvu⟩).symm⟩

private theorem index_three_dvd_stabilizer_of_two_triples {X : Type*} [Fintype X] [DecidableEq X]
    (hx : 6 ≤ Fintype.card X) {σ : Equiv.Perm X} (hσ : σ.cycleType = Multiset.replicate 3 2)
    (H : Subgroup (Equiv.Perm X)) [IsPretransitive H (Equiv.Perm X ⧸ Subgroup.centralizer {σ})]
    {u : H} (hu : orderOf u = 3) (ht : (u.val).cycleType = Multiset.replicate 2 3) :
    3 * (Subgroup.centralizer {σ}).index ∣ Nat.card H := by
  obtain ⟨q, hq⟩ := fixed_matching_of_two_triples hx hσ ht
  let S := stabilizer H q
  let v : S := ⟨u, hq⟩
  have hv : orderOf v = 3 := (Subgroup.orderOf_coe v).symm.trans hu
  have hd : 3 ∣ Nat.card S := hv ▸ orderOf_dvd_natCard v
  have hi : S.index = (Subgroup.centralizer {σ}).index := index_stabilizer_of_transitive H q
  rw [← S.index_mul_card, hi, Nat.mul_comm 3]
  exact Nat.mul_dvd_mul_left _ hd

/-- For degrees six and seven a transitive action on all the matchings
forces a three-cycle in the subgroup. -/
private theorem three_cycle_of_transitive_on_matchings {X : Type*} [Fintype X] [DecidableEq X]
    (hn : Fintype.card X = 6 ∨ Fintype.card X = 7)
    {σ : Equiv.Perm X} (hσ : σ.cycleType = Multiset.replicate 3 2)
    (H : Subgroup (Equiv.Perm X)) [IsPretransitive H (Equiv.Perm X ⧸ Subgroup.centralizer {σ})]
    (hdiv : 3 ∣ (Subgroup.centralizer {σ}).index) : ∃ u ∈ H, IsThreeCycle u := by
  classical
  let C := Subgroup.centralizer {σ}
  have hx : 6 ≤ Fintype.card X := by omega
  have hh : C.index ∣ Nat.card H :=
    card_dvd_of_pretransitive H (Equiv.Perm X ⧸ C) inferInstance
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 3 (hdiv.trans hh)
  have ho : orderOf u.val = 3 := (Subgroup.orderOf_coe u).trans hu
  by_cases ht : IsThreeCycle u.val
  · exact ⟨u.val, u.property, ht⟩
  obtain ⟨a, ha⟩ := cycleType_prime_order (σ := u.val) (ho ▸ Nat.prime_three)
  rw [ho] at ha
  have hsum := sum_cycleType_le (σ := u.val)
  rw [ha, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsum
  have ha' : a ≠ 0 := by
    intro he
    apply ht
    simpa [he, IsThreeCycle] using ha
  have ha₂ : a + 1 = 2 := by omega
  rw [ha₂] at ha
  have h9 : 9 ∣ Nat.card H := (Nat.mul_dvd_mul_left 3 hdiv).trans
    (index_three_dvd_stabilizer_of_two_triples hx hσ H hu ha)
  have hi : ¬ 3 ∣ H.index := by
    intro h
    have hd := Nat.mul_dvd_mul h h9
    rw [H.index_mul_card, Nat.card_eq_fintype_card, Fintype.card_perm] at hd
    rcases hn with h | h <;> rw [h] at hd <;> norm_num [Nat.factorial] at hd
  obtain ⟨-, -, t, -, -, -, ht⟩ := commuting_cycle_types hx
  obtain ⟨v, hv, htv⟩ := exists_conjugate_mem_of_prime_not_dvd_index Nat.prime_three H hi ht.orderOf
  exact ⟨v, hv, (isConj_iff_cycleType_eq.mp htv).symm.trans ht.cycleType⟩


/-- In degrees six and seven the matching action alone gives the required
orbit obstruction. This proof does not use the classification of transitive
subgroups of these degrees. -/
theorem multiple_orbits_degrees_six_seven {X : Type*} [Fintype X] [DecidableEq X]
    (hn : Fintype.card X = 6 ∨ Fintype.card X = 7) (σ : Equiv.Perm X)
    (D H : Subgroup (Equiv.Perm X)) [IsPretransitive H X]
    (hD : D ≤ Subgroup.centralizer {σ}) (hσ : σ.cycleType = Multiset.replicate 3 2)
    (hmiss : ¬ alternatingGroup X ≤ H) :
    1 < Nat.card (orbitRel.Quotient D (Equiv.Perm X ⧸ H)) := by
  classical
  let G := Equiv.Perm X
  let C := Subgroup.centralizer {σ}
  have hcard := C.index_mul_card
  rw [show Nat.card C = _ from card_centralizer_transpositions hσ,
    Nat.card_eq_fintype_card, Fintype.card_perm] at hcard
  have hind : C.index = 15 ∨ C.index = 105 := by
    rcases hn with h | h <;> rw [h] at hcard <;> norm_num [Nat.factorial] at hcard <;> omega
  by_contra! h
  let := Fintype.ofFinite (orbitRel.Quotient D (G ⧸ H))
  rw [Nat.card_eq_fintype_card] at h
  have hd := (pretransitive_iff_subsingleton_quotient D (G ⧸ H)).mpr
    (Fintype.card_le_one_iff_subsingleton.mp h)
  have hc : IsPretransitive C (G ⧸ H) := ⟨fun x y ↦ by
    obtain ⟨g, hg⟩ := hd.exists_smul_eq x y
    exact ⟨⟨g.val, hD g.property⟩, hg⟩⟩
  let : IsPretransitive H (G ⧸ C) := pretransitive_cosets_reverse C H hc
  obtain ⟨v, hv, hv₃⟩ := three_cycle_of_transitive_on_matchings hn hσ H (by change 3 ∣ C.index; omega)
  have hfive : 5 ∣ C.index := by omega
  have hH : 5 ∣ Nat.card H :=
    hfive.trans (card_dvd_of_pretransitive H (G ⧸ C) inferInstance)
  have hprim := preprimitive_of_large_prime_dvd H (p := 5) (by decide) (by omega) hH
  exact hmiss (alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hv₃ hv)

/-- The finite-group conclusion for the actual inertia cycle type, uniformly
in all degrees at least five. Only the Jordan implication for large prime
cycles in degrees at least eight is supplied as an external argument. -/
theorem multiple_orbits_hermite_inertia {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 5 ≤ Fintype.card X) (σ : Equiv.Perm X) (D H : Subgroup (Equiv.Perm X))
    [IsPretransitive H X]
    (hD : D ≤ Subgroup.normalizer (Subgroup.zpowers σ : Set (Equiv.Perm X)))
    (hσ : σ.cycleType = Multiset.replicate (Fintype.card X / 2) 2)
    (hJordan : ∀ p : ℕ, p.Prime → Fintype.card X < 2 * p → p + 3 ≤ Fintype.card X →
      JordanPrimeCycle X p)
    (hmiss : ¬ alternatingGroup X ≤ H) :
    1 < Nat.card (orbitRel.Quotient D (Equiv.Perm X ⧸ H)) := by
  by_cases hlarge : 8 ≤ Fintype.card X
  · obtain ⟨p, hp, hhalf, hgap⟩ := prime_between_degrees hlarge
    apply multiple_orbits_at_infinity σ D H hD hp (by omega) hhalf hgap _ _
      (hJordan p hp hhalf hgap) hmiss
    · intro hc
      have := Multiset.eq_of_mem_replicate (hσ ▸ hc)
      omega
    · rw [σ.card_fixedPoints, hσ, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
      omega
  have hsq : σ ^ 2 = 1 := pow_prime_eq_one_iff.mpr (fun _ h ↦ Multiset.eq_of_mem_replicate (hσ ▸ h))
  have ho : orderOf σ = 2 := by
    apply ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hsq)).resolve_left
    intro h
    rw [orderOf_eq_one_iff.mp h, cycleType_one] at hσ
    have := congrArg Multiset.card hσ
    simp at this
    omega
  have hc := hD.trans (normalizer_zpowers_le_centralizer_of_order_two ho)
  by_cases hf : Fintype.card X = 5
  · exact multiple_orbits_degree_five hf σ D H hc (by simpa [hf] using hσ) hmiss
  have hs : Fintype.card X = 6 ∨ Fintype.card X = 7 := by omega
  exact multiple_orbits_degrees_six_seven hs σ D H hc
    (by rwa [show Fintype.card X / 2 = 3 by omega] at hσ) hmiss

/-- The unramified specialization's subgroup fixes a sheet of `G/H` precisely
when it is contained in some conjugate of `H`. -/
theorem fixed_coset_iff {G : Type*} [Group G] (U H : Subgroup G) :
    (∃ x : G ⧸ H, ∀ u : U, u • x = x) ↔
      ∃ g : G, U ≤ H.map (MulAut.conj g).toMonoidHom := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨g, ?_⟩
    rw [← stabilizer_coset]
    exact fun u hu ↦ hx ⟨u, hu⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, fun u ↦ ?_⟩
    rw [← stabilizer_coset] at hg
    exact hg u.property

/-- The `D`-orbits on `G/H` are exactly the double cosets `D ∖ G / H`. -/
noncomputable def doubleCosetEquivOrbits {G : Type*} [Group G] (D H : Subgroup G) :
    DoubleCoset.Quotient (D : Set G) H ≃ orbitRel.Quotient D (G ⧸ H) := by
  let f : G → orbitRel.Quotient D (G ⧸ H) := fun g ↦ Quotient.mk _ (g : G ⧸ H)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, rfl⟩
  have heq : DoubleCoset.setoid (D : Set G) H = Setoid.ker f := by
    ext a b
    rw [DoubleCoset.rel_iff]
    change (∃ d ∈ D, ∃ h ∈ H, b = d * a * h) ↔
      Quotient.mk (orbitRel D (G ⧸ H)) (a : G ⧸ H) =
      Quotient.mk (orbitRel D (G ⧸ H)) (b : G ⧸ H)
    rw [eq_comm (a := Quotient.mk _ (a : G ⧸ H)), Quotient.eq, orbitRel_apply, mem_orbit_iff]
    constructor
    · rintro ⟨d, hd, h, hh, rfl⟩
      refine ⟨⟨d, hd⟩, ?_⟩
      change ((d * a : G) : G ⧸ H) = ((d * a * h : G) : G ⧸ H)
      simpa [QuotientGroup.eq, mul_assoc] using hh
    · rintro ⟨d, hd⟩
      change ((d.val * a : G) : G ⧸ H) = (b : G ⧸ H) at hd
      refine ⟨d, d.property, (d.val * a)⁻¹ * b, QuotientGroup.eq.mp hd, ?_⟩
      exact (mul_inv_cancel_left _ _).symm
  exact (Quotient.congrRight (Setoid.ext_iff.mp heq)).trans
    (Setoid.quotientKerEquivOfSurjective f hsurj)

/-- Assemble explicit fixed-degree exception lists for all degrees below a
uniform cut-off. -/
def exceptionalPairsBelow (N : ℕ) (exceptions : ℕ → Finset ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N).biUnion fun n ↦ (exceptions n).image (Prod.mk n)

/-- The finite enumeration is exact whenever `exceptions` is exact in each
remaining degree and `N` is a valid uniform cut-off. -/
theorem exceptionalPairsBelow_spec (N : ℕ) (exceptions : ℕ → Finset ℕ)
    (bad : ℕ → ℕ → Prop)
    (hbounded : ∀ n s, bad n s → n < N)
    (hfiber : ∀ n < N, ∀ s, s ∈ exceptions n ↔ bad n s)
    (n s : ℕ) : (n, s) ∈ exceptionalPairsBelow N exceptions ↔ bad n s := by
  constructor
  · intro h
    obtain ⟨i, hi, himage⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp himage
    cases he
    exact (hfiber _ (Finset.mem_range.mp hi) _).mp ht
  · intro h
    have hn := hbounded n s h
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hn,
      Finset.mem_image.mpr ⟨s, (hfiber n hn s).mpr h, rfl⟩⟩

open Polynomial

/-- In the constant coefficient of the family, the parameter has a simple
zero: the coefficient of the parameter to the first power is `k!`. -/
theorem coeff_one_rising_parameter {R : Type*} [CommSemiring R] (k : ℕ) :
    (rising (X : R[X]) (k + 1)).coeff 1 = k.factorial := by
  rw [rising_succ_left, coeff_X_mul, coeff_zero_eq_eval_zero]
  change (evalRingHom (0 : R)) (rising (X+1) k) = _
  rw [map_rising]
  simp

/-- Treating the parameter as an indeterminate, all positive-degree members
are Eisenstein at the parameter ideal in characteristic zero. -/
theorem generic_eisenstein {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    (H n (X : K[X])).IsEisensteinAt (Ideal.span {X}) := by
  have hp : (Ideal.span {(X : K[X])}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime Polynomial.prime_X
  apply (monic_H n (X : K[X])).isEisensteinAt_of_mem_of_notMem hp.ne_top
  · intro j hj
    rw [natDegree_H] at hj
    rw [Ideal.mem_span_singleton, coeff_H]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - j ≠ 0)
    rw [hk, rising_succ_left]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro h
    have h₁ := h 1 (by decide)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [coeff_one_rising_parameter] at h₁
    exact Nat.factorial_ne_zero _ h₁

/-- Irreducibility of the generic member as a bivariate polynomial over
any field of characteristic zero. -/
theorem generic_irreducible_polynomial {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) : Irreducible (H n (X : K[X])) := by
  exact (generic_eisenstein hn).irreducible
    (Ideal.isPrime_span_singleton_of_prime Polynomial.prime_X)
    (monic_H _ _).isPrimitive (by simpa using hn)

/-- Generic irreducibility over the rational function field `K(T)`.
This applies in particular to `K = ℚ` and to its algebraic closure. -/
theorem generic_irreducible {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    Irreducible (H n (algebraMap K[X] (RatFunc K) X)) := by
  have h := ((monic_H n (X : K[X])).isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := RatFunc K)).mp (generic_irreducible_polynomial hn)
  simpa using h


/-- The generic discriminant has a simple zero at the parameter `-m` in
degree `m+2`. -/
theorem generic_discr_simple_zero {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    rootMultiplicity (-(m : K)) (H (m+2) (X : K[X])).discr = 1 := by
  rw [discr_H, Finset.prod_range_succ (n := m)]
  let A : K[X] := (-1)^((m+2)*(m+1)/2) *
    (∏ j ∈ range (m+2), (j+1 : K[X])^(j+1)) *
    (∏ i ∈ range m, (X+i)^(m+1-i))
  have ha : A.eval (-(m : K)) ≠ 0 := by
    simp only [A, eval_mul, eval_pow, eval_neg, eval_one, eval_prod, eval_add, eval_natCast, eval_X]
    apply mul_ne_zero (mul_ne_zero (by simp) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero i)
    · apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      have hin : i < m := Finset.mem_range.mp hi
      apply pow_ne_zero
      intro hh
      have he : (i : K) = m := by linear_combination hh
      exact (Nat.ne_of_lt hin) (Nat.cast_injective he)
  have hne : A ≠ 0 := by rintro h; simp [h] at ha
  have ht : ((X : K[X]) + (m : K[X])) = X - C (-(m : K)) := by simp
  rw [show m+1-m=1 by omega, pow_one, ← mul_assoc]
  change rootMultiplicity _ (A * (X + (m : K[X]))) = _
  rw [ht, ← pow_one (X - C (-(m : K))), rootMultiplicity_mul_X_sub_C_pow hne,
    rootMultiplicity_eq_zero ha, zero_add]

/-- A polynomial with a simple root cannot become a square in its fraction
field. Integral closedness descends any proposed square root. -/
private theorem nonsquare_of_simple_root {K : Type*} [Field K] {P : K[X]} {a : K}
    (hm : rootMultiplicity a P = 1) : ¬ IsSquare (algebraMap K[X] (RatFunc K) P) := by
  rintro ⟨z, hz⟩
  have hzi : IsIntegral K[X] (z^2) := by
    rw [sq, ← hz]
    exact isIntegral_algebraMap
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hzi
  rw [← hg, ← map_mul] at hz
  have hP := (IsFractionRing.injective K[X] (RatFunc K)) hz
  have hne : g * g ≠ 0 := by
    intro h
    rw [hP, h, rootMultiplicity_zero] at hm
    contradiction
  rw [hP, rootMultiplicity_mul hne] at hm
  omega

/-- For every positive degree at least two, Schur's discriminant is a
nonsquare over the rational function field, including over geometric constants. -/
theorem generic_discr_nonsquare {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    ¬ IsSquare (H (m+2) (algebraMap K[X] (RatFunc K) X)).discr := by
  have hmap : algebraMap K[X] (RatFunc K) (H (m+2) (X : K[X])).discr =
      (H (m+2) (algebraMap K[X] (RatFunc K) X)).discr := by
    simp [discr_H]
  rw [← hmap]
  exact nonsquare_of_simple_root (generic_discr_simple_zero m)

/-- The generic Galois action contains an odd permutation in every degree
at least two, even after extending the characteristic-zero constant field. -/
theorem generic_galois_not_le_alternating {K : Type*} [Field K] [CharZero K] (m : ℕ)
    {E : Type*} [Field E] [Algebra (RatFunc K) E] :
    let f := H (m+2) (algebraMap K[X] (RatFunc K) X)
    ∀ [Fact ((f.map (algebraMap (RatFunc K) E)).Splits)] [DecidableEq (f.rootSet E)],
      ¬ (Gal.galActionHom f E).range ≤ alternatingGroup (f.rootSet E) := by
  intro f _ _
  apply mt (GaloisSign.square_discr_iff_gal_le_alternating_of_splits (E := E) f
    (monic_H ..) (generic_irreducible (by omega : 0 < m+2)).separable (by simp [f])).mpr
  exact generic_discr_nonsquare m

/-- Positive rational parameters lie outside the branch locus in all
positive degrees, directly from Schur's product. -/
theorem separable_H_of_positive (m : ℕ) {s : ℚ} (hs : 0 < s) : (H (m+1) s).Separable := by
  apply (GaloisSign.discr_ne_zero_iff_separable _ (monic_H ..) (by simp)).mp
  rw [discr_H]
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (by positivity)
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by positivity)

/-- In a transitive group, a cycle fixing precisely one point forces
primitivity: a block through that point containing any other point contains
the whole support of the cycle. -/
theorem preprimitive_of_cycle_one_fixed {X : Type*} {H : Subgroup (Equiv.Perm X)}
    [IsPretransitive H X] {τ : Equiv.Perm X} (hτ : τ ∈ H) (hc : τ.IsCycle)
    {x : X} (hfix : ∀ y, τ y = y ↔ y = x) : IsPreprimitive H X := by
  apply IsPreprimitive.of_isTrivialBlock_base x
  intro B hx hB
  by_cases h : B.Subsingleton
  · exact Or.inl h
  · right
    have hy : ∃ y ∈ B, y ≠ x := by
      by_contra! hy
      exact h (fun a ha b hb ↦ (hy a ha).trans (hy b hb).symm)
    obtain ⟨y, hy, hyx⟩ := hy
    have ht : (⟨τ, hτ⟩ : H) • B = B :=
      hB.smul_eq_of_mem hx (by simpa only [show (⟨τ, hτ⟩ : H) • x = x from (hfix x).mpr rfl])
    apply Set.eq_univ_of_forall
    intro z
    by_cases hzx : z = x
    · exact hzx ▸ hx
    obtain ⟨k, hk⟩ := hc.exists_zpow_eq (fun he ↦ hyx ((hfix y).mp he))
      (fun he ↦ hzx ((hfix z).mp he))
    have hstab : (⟨τ, hτ⟩ : H) ∈ stabilizer H B := ht
    have hzstab := (stabilizer H B).zpow_mem hstab k
    have hset := mem_stabilizer_iff.mp hzstab
    have hmem := Set.smul_mem_smul_set (a := (⟨τ, hτ⟩ : H) ^ k) hy
    rw [hset] at hmem
    exact hk ▸ hmem

/-- The finite group deduction from the two inertia types used in the
generic Laguerre cover. Transitivity can come from generic irreducibility. -/
theorem full_group_of_codimension_one_cycle_and_swap {X : Type*} [Finite X] [DecidableEq X]
    {H : Subgroup (Equiv.Perm X)} [IsPretransitive H X]
    {τ σ : Equiv.Perm X} (hτ : τ ∈ H) (hc : τ.IsCycle)
    {x : X} (hfix : ∀ y, τ y = y ↔ y = x) (hσ : σ ∈ H) (hs : σ.IsSwap) :
    H = ⊤ := by
  classical
  exact Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem
    (preprimitive_of_cycle_one_fixed hτ hc hfix) σ hs hσ

/-- When `f` is irreducible, the two indicated inertia elements suffice to
identify its entire permutation Galois group. The hypotheses can be supplied
by Hajir--Wong, Lemma 15, for the generic Laguerre member. -/
theorem full_galois_image_of_inertia_types {K E : Type*} [Field K] [Field E] [Algebra K E]
    (f : Polynomial K) [Fact ((f.map (algebraMap K E)).Splits)]
    [DecidableEq (f.rootSet E)] (hirr : Irreducible f)
    {τ σ : Equiv.Perm (f.rootSet E)} (hτ : τ ∈ (Polynomial.Gal.galActionHom f E).range)
    (hc : τ.IsCycle) {x : f.rootSet E} (hfix : ∀ y, τ y = y ↔ y = x)
    (hσ : σ ∈ (Polynomial.Gal.galActionHom f E).range) (hs : σ.IsSwap) :
    (Polynomial.Gal.galActionHom f E).range = ⊤ := by
  let H := (Polynomial.Gal.galActionHom f E).range
  have htrans := Polynomial.Gal.galAction_isPretransitive f E hirr
  let : IsPretransitive H (f.rootSet E) := ⟨fun u v ↦ by
    obtain ⟨g, hg⟩ := htrans.exists_smul_eq u v
    exact ⟨⟨Polynomial.Gal.galActionHom f E g, ⟨g, rfl⟩⟩, hg⟩⟩
  exact full_group_of_codimension_one_cycle_and_swap (H := H) hτ hc hfix hσ hs

end Laguerre.Effective
