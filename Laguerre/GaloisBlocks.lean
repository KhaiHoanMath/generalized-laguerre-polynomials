import Laguerre.BlockSupport
import Laguerre.RootBlockEnergy
import Laguerre.NewtonIndex

/-!
# Block obstructions in the actual polynomial Galois action

The combinatorial support and prime-order arguments are applied to the
orbit partition of an actual `RootBlock`. A prime divisor of the Galois
order cannot exceed both the block size and the number of blocks. Combined
with the proved Newton denominator theorem, this yields primitivity from
a concrete prime and parameter node. The odd-support obstruction likewise
applies to actual Galois automorphisms, without assuming abstract partitions.
-/

namespace Laguerre

open Polynomial MulAction Equiv Finset Energy
open scoped Classical Pointwise

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ
attribute [local instance] RootBlock.blockIndexDecidableEq

namespace RootBlock

variable {f : ℚ[X]} (B : RootBlock f)

/-- For an actual Galois block, a coprime killing exponent makes the
root support exactly the union of the moved translated blocks. -/
theorem galois_support_card_eq (hf : Irreducible f) (g : f.Gal) {m : ℕ}
    (hpow : g^m = 1) (hcop : m.Coprime B.size.factorial) :
    (Gal.galActionHom f ℂ g).support.card =
      B.size * (MulAction.toPerm g : Perm B.BlockIndex).support.card := by
  apply support_card_eq_blockSize_mul_of_coprime (B.complexLabel hf)
    (B.complexLabel_fiber_card hf) (Gal.galActionHom f ℂ g)
    (MulAction.toPerm g : Perm B.BlockIndex)
  · exact B.complexLabel_equivariant hf g
  · rw [←map_pow,hpow,map_one]
  · exact hcop

/-- The block size divides the support of every actual Galois element
with a killing exponent coprime to the block-size factorial. -/
theorem size_dvd_galois_support (hf : Irreducible f) (g : f.Gal) {m : ℕ}
    (hpow : g^m = 1) (hcop : m.Coprime B.size.factorial) :
    B.size ∣ (Gal.galActionHom f ℂ g).support.card :=
  ⟨(MulAction.toPerm g : Perm B.BlockIndex).support.card,
    B.galois_support_card_eq hf g hpow hcop⟩

/-- An actual Galois automorphism of odd order and odd support rules out
blocks of size two. No equal-cycle-length assumption is needed. -/
theorem size_ne_two_of_odd_galois_support (hf : Irreducible f) (g : f.Gal)
    {m : ℕ} (hm : Odd m) (hpow : g^m = 1)
    (hsupport : Odd (Gal.galActionHom f ℂ g).support.card) : B.size ≠ 2 := by
  intro hb
  have hcop : m.Coprime B.size.factorial := by
    simpa only [hb,show Nat.factorial 2 = 2 by decide] using hm.coprime_two_right
  have hdiv := B.size_dvd_galois_support hf g hpow hcop
  rw [hb] at hdiv
  exact (Nat.not_even_iff_odd.mpr hsupport) (even_iff_two_dvd.mpr hdiv)

/-- Every prime divisor of the Galois order is at most the block size
or at most the number of translated blocks. -/
theorem prime_dvd_galois_order_bound (hf : Irreducible f) {p : ℕ}
    (hp : p.Prime) (hdiv : p ∣ Nat.card f.Gal) :
    p ≤ B.size ∨ p ≤ B.count := by
  by_contra! h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := f.Gal) p hdiv
  let σ := Gal.galActionHom f ℂ g
  have hord : orderOf σ = p :=
    (orderOf_injective (Gal.galActionHom f ℂ) (Gal.galActionHom_injective _ _) g).trans hg
  have honto : Function.Surjective (B.complexLabel hf) :=
    partition_surjective (B.complexLabel hf) (by have := B.size_ge_two; omega)
      (B.complexLabel_fiber_card hf)
  apply prime_order_excludes_blocks (B.complexLabel hf) honto hp
    (by simpa only [B.card_blockIndex] using h.2) ?_ σ hord
  · exact ⟨(MulAction.toPerm g : Perm B.BlockIndex),B.complexLabel_equivariant hf g⟩
  · intro k
    rw [Fintype.card_subtype]
    exact (B.complexLabel_fiber_card hf k) ▸ h.1

/-- A prime greater than half the degree is incompatible with a
nontrivial block of an irreducible polynomial. -/
theorem not_large_prime_dvd_galois_order (B : RootBlock f) (hf : Irreducible f) {p : ℕ}
    (hp : p.Prime) (hlarge : f.natDegree < 2*p) : ¬p ∣ Nat.card f.Gal := by
  intro hdiv
  have hs := B.size_ge_two
  have hc := B.count_ge_two hf
  have hprod := B.size_mul_count hf
  have hsize : B.size < p := by nlinarith
  have hcount : B.count < p := by nlinarith
  rcases B.prime_dvd_galois_order_bound hf hp hdiv with h | h <;> omega

/-- Odd degree precludes pair blocks. -/
theorem size_ne_two_of_odd_degree (hf : Irreducible f) (hn : Odd f.natDegree) :
    B.size ≠ 2 := by
  intro hsize
  have h := B.size_mul_count hf
  rw [hsize] at h
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr ⟨B.count,h.symm⟩)

/-- Odd degree precludes a quadratic block field arising from two blocks. -/
theorem count_ne_two_of_odd_degree (hf : Irreducible f) (hn : Odd f.natDegree) :
    B.count ≠ 2 := by
  intro hcount
  have h := B.size_mul_count hf
  rw [hcount,mul_comm B.size 2] at h
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr ⟨B.size,h.symm⟩)

end RootBlock

/-- Primitivity for the actual root action follows from a sufficiently
large prime divisor of the Galois order. -/
theorem root_action_primitive_of_large_prime_dvd {f : ℚ[X]} (hf : Irreducible f)
    {p : ℕ} (hp : p.Prime) (hlarge : f.natDegree < 2*p)
    (hdiv : p ∣ Nat.card f.Gal) : IsPreprimitive f.Gal (f.rootSet ℂ) := by
  by_contra h
  obtain ⟨B⟩ := rootBlock_of_not_primitive hf h
  exact B.not_large_prime_dvd_galois_order hf hp hlarge hdiv

/-- The concrete Newton node criterion for primitivity. All group and
valuation constructions are supplied by the development. -/
theorem laguerre_primitive_of_newton_node {n s p j q : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (hp : p.Prime) (hnp : n < p)
    (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hq : q.Prime) (hqbig : n < 2*q) (hwidth : q ∣ n-j)
    (hval : ¬q ∣ (s+j).factorization p) :
    IsPreprimitive (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ) := by
  apply root_action_primitive_of_large_prime_dvd hf hq (by simpa only [natDegree_H] using hqbig)
  exact (hq.dvd_mul.mp (hwidth.trans
    (Newton.node_degree_dvd_galois_order hp hnp hs hj hnode))).resolve_left hval

/-- A prime degree makes every transitive root action primitive. -/
theorem root_action_primitive_of_prime_degree {f : ℚ[X]} (hf : Irreducible f)
    (hn : f.natDegree.Prime) : IsPreprimitive f.Gal (f.rootSet ℂ) := by
  let _ := Gal.galAction_isPretransitive f ℂ hf
  apply IsPreprimitive.of_prime_card
  rw [Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _)]
  exact hn

/-- Prime degree leaves no nontrivial Galois block. -/
theorem no_rootBlock_of_prime_degree {f : ℚ[X]} (hf : Irreducible f)
    (hn : f.natDegree.Prime) : ¬Nonempty (RootBlock f) := by
  rintro ⟨B⟩
  let _ := root_action_primitive_of_prime_degree hf hn
  rcases B.isBlock.subsingleton_or_eq_univ with h | h
  · exact B.not_subsingleton h
  · exact B.ne_univ h

end Laguerre
