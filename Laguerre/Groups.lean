import Laguerre.SmallDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Dist
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Large prime cycles and block occupations

The group-theoretic step in the Newton-polygon criterion uses only the
divisibility of the group order by a prime. A block system is represented by
a surjective map to its set of blocks. The last result gives the integral
variance estimate in the prime-occupation lemma.
-/

namespace Laguerre

open Equiv Finset
open scoped Pointwise

/-- Congruent positions in an interval of length at most the modulus coincide. -/
theorem unique_divisible_node {p s i j : ℕ} (hi : i < p) (hj : j < p)
    (hpi : p ∣ s+i) (hpj : p ∣ s+j) : i = j := by
  have h := (Nat.modEq_zero_iff_dvd.mpr hpi).trans (Nat.modEq_zero_iff_dvd.mpr hpj).symm
  have h' := Nat.ModEq.add_left_cancel' s h
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h'

private theorem rising_nat_pos {s : ℕ} (hs : 0 < s) (m : ℕ) : 0 < rising s m := by
  induction m with
  | zero => simp
  | succ m ih => simpa only [rising_succ, Nat.cast_id] using Nat.mul_pos ih (by omega : 0 < s+m)

/-- At a prime above the degree, a rising factorial either contains the unique
divisible node or has valuation zero. The two branches also cover `m=0`. -/
theorem rising_factorization_at_node {p s n j : ℕ} (hn : n < p) (hs : 0 < s)
    (hj : j < n) (hd : p ∣ s+j) (m : ℕ) (hm : m ≤ n) :
    (rising s m).factorization p = if j < m then (s+j).factorization p else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rising_succ, Nat.cast_id, Nat.factorization_mul (rising_nat_pos hs m).ne'
      (by omega : s+m ≠ 0), Finsupp.add_apply, ih (by omega)]
    by_cases heq : m = j
    · subst m
      simp
    · have hnd : ¬p ∣ s+m := fun hd' =>
        heq (unique_divisible_node (by omega) (by omega) hd' hd)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
      have hcomp : j < m ↔ j < m+1 := by omega
      simp only [hcomp]

/-- The coefficient valuations of the Laguerre polynomial are constant below
degree `n-j` and vanish from `n-j` through `n`. This is the Newton polygon
calculation in the polynomial-height exclusion corollary. -/
theorem coeff_factorization_at_node {p s n j k : ℕ} (hp : p.Prime) (hn : n < p)
    (hs : 0 < s) (hj : j < n) (hd : p ∣ s+j) (hk : k ≤ n) :
    ((H n s).coeff k).factorization p =
      if k < n-j then (s+j).factorization p else 0 := by
  have hchoose : ¬ p ∣ n.choose k := by
    intro h
    apply (Nat.not_le_of_lt hn) (hp.dvd_factorial.mp ?_)
    rw [← Nat.choose_mul_factorial_mul_factorial hk, Nat.mul_assoc]
    exact h.trans (Nat.dvd_mul_right _ _)
  rw [coeff_H, Nat.cast_id, Nat.factorization_mul (Nat.choose_pos hk).ne'
    (rising_nat_pos hs _).ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hchoose, zero_add,
    rising_factorization_at_node hn hs hj hd (n-k) (by omega)]
  have hcomp : j < n-k ↔ k < n-j := by omega
  simp only [hcomp]

/-- The line of slope `-vₚ(s+j)/(n-j)` supports the lower coefficient polygon.
The displayed equality cases certify that this edge has width exactly `n-j`. -/
theorem initial_newton_edge {p s n j : ℕ} (hp : p.Prime) (hn : n < p)
    (hs : 0 < s) (hj : j < n) (hd : p ∣ s+j) (k : ℕ) (hk : k ≤ n) :
    let e := (s+j).factorization p
    let N := n-j
    let v := ((H n s).coeff k).factorization p
    N*e ≤ N*v+k*e ∧ (N*v+k*e = N*e ↔ k=0 ∨ k=N) := by
  dsimp only
  rw [coeff_factorization_at_node hp hn hs hj hd hk]
  have he : 0 < (s+j).factorization p := hp.factorization_pos_of_dvd (by omega) hd
  split_ifs with h
  · constructor
    · omega
    · simp only [Nat.add_eq_left, Nat.mul_eq_zero, he.ne', or_false]
      omega
  · simp only [Nat.mul_zero, zero_add, Nat.mul_le_mul_right_iff he,
      Nat.mul_left_inj he.ne']
    omega

/-- The product of all nonzero distances from `j` to the nodes of
`{0,…,M}`, counting the node `j` with factor one. -/
theorem prod_node_distances (M j : ℕ) (hj : j ≤ M) :
    (∏ i ∈ range (M+1), if i = j then 1 else Nat.dist i j) =
      j.factorial * (M-j).factorial := by
  induction M generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ M ih =>
    cases j with
    | zero =>
      rw [prod_range_succ']
      simp [Nat.dist_zero_right]
    | succ j =>
      rw [prod_range_succ']
      simp only [Nat.succ.injEq, Nat.dist_succ_succ, Nat.zero_ne_add_one, ↓reduceIte,
        Nat.dist_zero_left, Nat.succ_sub_succ_eq_sub, ih j (by omega), Nat.factorial_succ]
      ring

/-- Maximal-valuation deletion for an arbitrary set of distinct nodes in an
interval of length `M`. Removing one node of maximal `p`-valuation makes
the product of all remaining `p`-parts divide `M!`. -/
theorem maximal_valuation_deletion {s M p j : ℕ} (S : Finset ℕ)
    (hS : S ⊆ range (M+1)) (hj : j ∈ S)
    (hmax : ∀ i ∈ S, (s+i).factorization p ≤ (s+j).factorization p) :
    (∏ i ∈ S.erase j, p ^ (s+i).factorization p) ∣ M.factorial := by
  have hM : j ≤ M := by simpa using hS hj
  let d (i : ℕ) := if i=j then 1 else Nat.dist i j
  have heach (i : ℕ) (hi : i ∈ S.erase j) : p ^ (s+i).factorization p ∣ d i := by
    have hd₁ : p ^ (s+i).factorization p ∣ s+i := Nat.ordProj_dvd _ _
    have hd₂ : p ^ (s+i).factorization p ∣ s+j :=
      (pow_dvd_pow p (hmax i (mem_of_mem_erase hi))).trans (Nat.ordProj_dvd _ _)
    simp only [d, if_neg (ne_of_mem_erase hi)]
    rcases le_total i j with hij | hji
    · rw [Nat.dist_eq_sub_of_le hij, ← Nat.add_sub_add_left s j i]
      exact Nat.dvd_sub hd₂ hd₁
    · rw [Nat.dist_eq_sub_of_le_right hji, ← Nat.add_sub_add_left s i j]
      exact Nat.dvd_sub hd₁ hd₂
  calc
    _ ∣ ∏ i ∈ S.erase j, d i := prod_dvd_prod_of_dvd _ _ heach
    _ ∣ ∏ i ∈ range (M+1), d i :=
      prod_dvd_prod_of_subset _ _ _ ((erase_subset j S).trans hS)
    _ = j.factorial * (M-j).factorial := prod_node_distances M j hM
    _ ∣ M.factorial := Nat.factorial_mul_factorial_dvd_factorial hM

/-- Simultaneous allocation over an arbitrary finite set of primes. Each
prime is removed from a node where its valuation is largest; all remaining
prime parts together still divide one copy of the factorial. -/
theorem small_prime_allocation {s M : ℕ} (S P : Finset ℕ) (choose : ℕ → ℕ)
    (hS : S ⊆ range (M+1)) (hprime : ∀ p ∈ P, p.Prime)
    (hchosen : ∀ p ∈ P, choose p ∈ S)
    (hmax : ∀ p ∈ P, ∀ i ∈ S, (s+i).factorization p ≤ (s+choose p).factorization p) :
    (∏ i ∈ S, ∏ p ∈ P, if i=choose p then 1 else p ^ (s+i).factorization p) ∣
      M.factorial := by
  let e (p : ℕ) := ∑ i ∈ S.erase (choose p), (s+i).factorization p
  have hswap (p : ℕ) (hp : p ∈ P) :
      (∏ i ∈ S, if i=choose p then 1 else p ^ (s+i).factorization p) = p ^ e p := by
    rw [← S.prod_erase_mul _ (hchosen p hp), if_pos rfl, mul_one]
    change _ = p ^ ∑ i ∈ S.erase (choose p), (s+i).factorization p
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl
    exact fun i hi => if_neg (ne_of_mem_erase hi)
  rw [prod_comm, prod_congr rfl hswap]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes (hprime p hp)
      (hprime q hq)).mpr hpq).pow _ _)
  · intro p hp
    have h := maximal_valuation_deletion S hS (hchosen p hp) (hmax p hp)
    simpa only [Finset.prod_pow_eq_pow_sum, e] using h

/-- A prime divisor exceeding half the degree gives a single cycle of that length. -/
theorem exists_prime_cycle_of_dvd_card {X : Type*} [Fintype X] [DecidableEq X]
    (G : Subgroup (Perm X)) {p : ℕ} (hp : p.Prime) (hlarge : Fintype.card X < 2 * p)
    (hdiv : p ∣ Nat.card G) :
    ∃ σ ∈ G, σ.IsCycle ∧ σ.support.card = p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdiv
  have hord : orderOf (g : Perm X) = p := (Subgroup.orderOf_coe g).trans hg
  have hcycle : (g : Perm X).IsCycle :=
    Perm.isCycle_of_prime_order' (hord ▸ hp) (hord ▸ hlarge)
  exact ⟨g, g.property, hcycle, hcycle.orderOf.symm.trans hord⟩

/-- A polynomial has a Galois cycle of length `p` if some automorphism of
its splitting field induces a single `p`-cycle on the set of distinct roots. -/
noncomputable def HasGaloisCycle {K : Type*} [Field K] (f : Polynomial K) (p : ℕ) : Prop :=
  let _ : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨Polynomial.SplittingField.splits f⟩
  ∃ g : f.Gal, (Polynomial.Gal.galActionHom f f.SplittingField g).IsCycle ∧
    orderOf (Polynomial.Gal.galActionHom f f.SplittingField g) = p

/-- A large prime divisor of the splitting-field group order yields an
actual prime cycle on the roots, even if the polynomial is reducible. -/
theorem hasGaloisCycle_of_dvd_card {K : Type*} [Field K] (f : Polynomial K)
    {p : ℕ} (hp : p.Prime) (hlarge : f.natDegree < 2*p) (hdiv : p ∣ Nat.card f.Gal) :
    HasGaloisCycle f p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨Polynomial.SplittingField.splits f⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := f.Gal) p hdiv
  let ρ := Polynomial.Gal.galActionHom f f.SplittingField
  have hord : orderOf (ρ g) = p :=
    (orderOf_injective ρ (Polynomial.Gal.galActionHom_injective _ _) g).trans hg
  have hsize : Fintype.card (f.rootSet f.SplittingField) ≤ f.natDegree := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
      f.ncard_rootSet_le f.SplittingField
  refine ⟨g, Perm.isCycle_of_prime_order' (hord ▸ hp) ?_, hord⟩
  rw [hord]
  exact lt_of_le_of_lt hsize hlarge

/-- In prime degree, irreducibility yields a full-length cycle in the
splitting-field action of the actual Laguerre polynomial over the rationals. -/
theorem prime_degree_laguerre_cycle {n : ℕ} (hn : n.Prime) (s : ℚ)
    (hirr : Irreducible (H n s)) : HasGaloisCycle (H n s) n := by
  apply hasGaloisCycle_of_dvd_card _ hn
  · rw [natDegree_H]
    have := hn.pos
    omega
  · have hdeg : (H n s).natDegree.Prime := by simpa only [natDegree_H] using hn
    simpa only [natDegree_H] using Polynomial.Gal.prime_degree_dvd_card hirr hdeg

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- For every positive integral parameter, all six permutations of the three
complex roots of the cubic arise from rational Galois automorphisms. -/
theorem cubic_full_galois_group (s : ℤ) (hs : 0 < s) :
    Function.Bijective (Polynomial.Gal.galActionHom (H 3 (s : ℚ)) ℂ) := by
  let f := H 3 (s : ℚ)
  have hi : Irreducible f := irreducible_H_three s hs
  have hdeg : f.natDegree = 3 := natDegree_H _ _
  have hc : Fintype.card (f.rootSet ℂ) = 3 :=
    (Polynomial.card_rootSet_eq_natDegree hi.separable (IsAlgClosed.splits _)).trans hdeg
  have hmono : StrictMono (fun x : ℝ => (x+s)^3 + 3*(s : ℝ)*(x+s) + 2*s) := by
    intro x y hxy
    have hlen : x+(s : ℝ) < y+s := by linarith
    have hcube := (show Odd 3 by decide).strictMono_pow hlen
    have hlin := mul_lt_mul_of_pos_left hlen (by exact_mod_cast (show 0 < 3*s by omega) :
      0 < 3*(s : ℝ))
    dsimp
    linarith
  have heval (x : f.rootSet ℝ) :
      ((x : ℝ)+s)^3 + 3*(s : ℝ)*((x : ℝ)+s) + 2*s = 0 := by
    have hr := (Polynomial.mem_rootSet.mp x.property).2
    rw [← Polynomial.eval_map_algebraMap] at hr
    simpa [f, map_H, eval_H_three] using hr
  have hr : Fintype.card (f.rootSet ℝ) ≤ 1 :=
    Fintype.card_le_one_iff.mpr (fun x y =>
      Subtype.ext (hmono.injective ((heval x).trans (heval y).symm)))
  apply Polynomial.Gal.galActionHom_bijective_of_prime_degree' hi
  · rw [hdeg]
    decide
  · omega
  · omega

/-- A permutation of fewer than `p` points whose `p`th power is the identity
is itself the identity, for prime `p`. -/
theorem perm_eq_one_of_prime_power_eq_one {X : Type*} [Fintype X]
    {p : ℕ} (hp : p.Prime) (hsmall : Fintype.card X < p)
    (σ : Perm X) (hpow : σ ^ p = 1) : σ = 1 := by
  classical
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exact orderOf_eq_one_iff.mp h
  · have hdvd : orderOf σ ∣ (Fintype.card X).factorial := by
      simpa only [Fintype.card_perm] using (orderOf_dvd_card (x := σ))
    rw [h] at hdvd
    exact ((hp.dvd_factorial.mp hdvd).not_gt hsmall).elim

/-- If the number of blocks and every block size are smaller than the prime
`p`, a nonidentity element of order `p` cannot preserve the partition. -/
theorem prime_order_excludes_blocks {X I : Type*} [Fintype X] [Fintype I]
    [DecidableEq I] (block : X → I) (honto : Function.Surjective block)
    {p : ℕ} (hp : p.Prime) (hfew : Fintype.card I < p)
    (hsmall : ∀ i, Fintype.card {x // block x = i} < p)
    (σ : Perm X) (horder : orderOf σ = p) :
    ¬ ∃ τ : Perm I, Function.Semiconj block σ τ := by
  classical
  rintro ⟨τ, hτ⟩
  have hσ : σ ^ p = 1 := horder ▸ pow_orderOf_eq_one σ
  have hτpow : τ ^ p = 1 := by
    ext i
    obtain ⟨x, rfl⟩ := honto i
    have h := hτ.iterate_right p x
    simpa only [Perm.iterate_eq_pow, hσ, Perm.one_apply] using h.symm
  have ht := perm_eq_one_of_prime_power_eq_one hp hfew τ hτpow
  have hinv (x : X) : block (σ x) = block x := by
    simpa only [ht, Perm.one_apply] using hτ x
  have hfiber (i : I) (x : X) : block (σ x) = i ↔ block x = i := by rw [hinv]
  have hσid : σ = 1 := by
    ext x
    let i := block x
    let σi : Perm {y // block y = i} := σ.subtypePerm (hfiber i)
    have hpowi : σi ^ p = 1 := by
      ext y : 1
      apply Subtype.ext
      change (((σ.subtypePerm (hfiber i) ^ p) y : {y // block y = i}) : X) = y.val
      simp only [Perm.subtypePerm_pow, Perm.subtypePerm_apply, hσ, Perm.one_apply]
    have hi := perm_eq_one_of_prime_power_eq_one hp (hsmall i) σi hpowi
    exact congrArg Subtype.val (Equiv.congr_fun hi ⟨x,rfl⟩)
  exact hp.ne_one (by simpa [hσid] using horder.symm)

/-- Application of Cauchy's theorem to a partition preserved by a permutation
group. The fibres may have different sizes. -/
theorem prime_divisor_excludes_invariant_partition {X I : Type*} [Fintype X]
    [Fintype I] [DecidableEq I] (G : Subgroup (Perm X)) (block : X → I)
    (honto : Function.Surjective block) {p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ Nat.card G) (hfew : Fintype.card I < p)
    (hsmall : ∀ i, Fintype.card {x // block x = i} < p) :
    ¬ ∀ σ ∈ G, ∃ τ : Perm I, Function.Semiconj block σ τ := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdiv
  exact fun h => prime_order_excludes_blocks block honto hp hfew hsmall g
    ((Subgroup.orderOf_coe g).trans hg) (h g g.property)

/-- A transitive permutation group whose order has a prime divisor larger than
half the degree is primitive. This is the group-theoretic primitivity step in
both the Newton-node criterion and the cubic parameter range. -/
theorem isPreprimitive_of_large_prime_dvd {X : Type*} [Fintype X]
    (G : Subgroup (Perm X)) [MulAction.IsPretransitive G X] {p : ℕ} (hp : p.Prime)
    (hlarge : Fintype.card X < 2*p) (hdiv : p ∣ Nat.card G) :
    MulAction.IsPreprimitive G X := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdiv
  have hgpow : g ^ p = 1 := hg ▸ pow_orderOf_eq_one g
  have hσpow : (g : Perm X) ^ p = 1 := congrArg G.subtype hgpow
  constructor
  intro B hB
  by_contra hn
  have hs : ¬ B.Subsingleton := fun h => hn (Or.inl h)
  have hu : B ≠ Set.univ := fun h => hn (Or.inr h)
  have hBsmall : 2*B.ncard ≤ Nat.card X := by
    by_contra! h
    exact hu (hB.eq_univ_of_card_lt (by omega))
  have hOsmall : 2*(MulAction.orbit G B).ncard ≤ Nat.card X := by
    by_contra! h
    exact hs (hB.subsingleton_of_card_lt h)
  rw [Nat.card_eq_fintype_card] at hBsmall hOsmall
  let O := MulAction.orbit G B
  let _ := Fintype.ofFinite O
  let ρ := MulAction.toPermHom G O
  have hρ : ρ g = 1 := by
    apply perm_eq_one_of_prime_power_eq_one hp
    · rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      change (MulAction.orbit G B).ncard < p
      omega
    · rw [← map_pow, hgpow, map_one]
  have hfixed (C : O) : g • (C : Set X) = C :=
    congrArg Subtype.val (Equiv.congr_fun hρ C)
  have hσid : (g : Perm X) = 1 := by
    ext x
    obtain ⟨b, hb⟩ := (Set.not_subsingleton_iff.mp hs).nonempty
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G b x
    let C : O := ⟨t • B, MulAction.mem_orbit B t⟩
    have hxC : x ∈ (C : Set X) := by
      rw [← ht]
      exact Set.smul_mem_smul_set_iff.mpr hb
    have hstab (y : X) : (g : Perm X) y ∈ (C : Set X) ↔ y ∈ (C : Set X) := by
      change g • y ∈ (C : Set X) ↔ y ∈ (C : Set X)
      conv_lhs => rw [← hfixed C]
      exact Set.smul_mem_smul_set_iff
    let τ : Perm C.val := (g : Perm X).subtypePerm hstab
    have hτpow : τ ^ p = 1 := by
      ext y : 1
      apply Subtype.ext
      change (((g.val.subtypePerm hstab ^ p) y : C.val) : X) = y.val
      simp only [Perm.subtypePerm_pow, Perm.subtypePerm_apply, hσpow, Perm.one_apply]
    let _ := Fintype.ofFinite C.val
    have hCsmall : Fintype.card C.val < p := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      change (t • B).ncard < p
      rw [Set.ncard_smul_set]
      omega
    exact congrArg Subtype.val (Equiv.congr_fun
      (perm_eq_one_of_prime_power_eq_one hp hCsmall τ hτpow) ⟨x,hxC⟩)
  have hid : g = 1 := Subtype.ext hσid
  exact hp.ne_one (by simpa [hid] using hg.symm)

/-- Integer occupations with sum `a*h+r` satisfy the sharp integral variance
bound `a∑tᵢ² − (∑tᵢ)² ≥ r(a−r)`. No restriction on `r` is needed for this
algebraic inequality. For the Euclidean remainder the lower bound is sharp. -/
theorem block_occupation_variance {a : ℕ} (t : Fin a → ℤ) (h r : ℤ)
    (ht : ∑ i, t i = a * h + r) :
    r * (a - r) ≤ a * (∑ i, (t i)^2) - (∑ i, t i)^2 := by
  have hterm (i : Fin a) : (2*h+1) * t i - h*(h+1) ≤ (t i)^2 := by
    by_cases hi : h < t i
    · have : 0 ≤ (t i - h) * (t i - h - 1) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
    · have : 0 ≤ (h - t i) * (h + 1 - t i) :=
        mul_nonneg (by omega) (by omega)
      nlinarith
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a))) (fun i _ => hterm i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ht] at hs
  have hm := mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg a)
  rw [ht]
  nlinarith

/-- The integer inequality in the prime-occupation lemma, with denominators
cleared. If the packet occupies block `i` in groups of `P` points and the
sum of the group counts is not divisible by the number of blocks, its
variance numerator is at least `P²(a−1)`. -/
theorem prime_occupation_gap {a : ℕ} (ha : 0 < a) (t : Fin a → ℤ)
    (P : ℤ) (hdiv : ¬ (a : ℤ) ∣ ∑ i, t i) :
    P^2 * (a - 1) ≤ a * (∑ i, (P * t i)^2) - (∑ i, P * t i)^2 := by
  let L := ∑ i, t i
  let r := L % a
  have ha' : 0 < (a : ℤ) := by exact_mod_cast ha
  have hr : r ≠ 0 := fun h => hdiv (Int.dvd_of_emod_eq_zero h)
  have h₀ : 0 ≤ r := Int.emod_nonneg L ha'.ne'
  have h₁ : r < a := Int.emod_lt_of_pos L ha'
  have hreconstruct : L = a * (L / a) + r := by
    simpa [r, add_comm] using (Int.emod_add_mul_ediv L a).symm
  have hgap := block_occupation_variance t (L / a) r hreconstruct
  have hprod : 0 ≤ (r - 1) * (a - r - 1) := mul_nonneg (by omega) (by omega)
  have hbound : (a : ℤ) - 1 ≤ a * (∑ i, (t i)^2) - (∑ i, t i)^2 := by
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hbound (sq_nonneg P)
  simp only [mul_pow, ← Finset.mul_sum]
  nlinarith

end Laguerre
