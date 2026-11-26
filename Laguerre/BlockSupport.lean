import Laguerre.BlockProjectors

/-!
# Support of a permutation preserving small blocks

If an exponent killing a permutation is coprime to the factorial of the
block size, the permutation fixes every point of each fixed block. Its
support is therefore a union of entire blocks. The size-two specialization
is the finite-group obstruction used for the odd packets in the pair-block
argument. No local inertia element is assumed to have been constructed here.
-/

namespace Laguerre

open Equiv

/-- An exponent coprime to the order of the symmetric group kills only
the identity permutation. -/
theorem perm_eq_one_of_pow_eq_one_of_coprime_factorial
    {X : Type*} [Fintype X] (σ : Perm X) {m : ℕ}
    (hpow : σ^m = 1) (hcop : m.Coprime (Fintype.card X).factorial) : σ = 1 := by
  classical
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one hpow)
  simpa only [Fintype.card_perm] using orderOf_dvd_card (x := σ)

namespace Energy

open Finset
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The induced permutation on the blocks satisfies every exponent
relation satisfied by the permutation on the points. -/
theorem partition_permutation_pow_eq_one (π : ι → κ) (honto : Function.Surjective π)
    (σ : Perm ι) (τ : Perm κ) (hπ : Function.Semiconj π σ τ)
    {m : ℕ} (hpow : σ^m = 1) : τ^m = 1 := by
  ext k
  obtain ⟨i,rfl⟩ := honto k
  have h := hπ.iterate_right m i
  simpa only [Perm.iterate_eq_pow,hpow,Perm.one_apply] using h.symm

omit [Fintype κ] [DecidableEq ι] in
/-- A fixed block is fixed pointwise if its factorial is coprime to an
exponent killing the permutation. -/
theorem partition_fixed_block_pointwise (π : ι → κ) {b : ℕ}
    (hcard : ∀ k, (partitionFiber π k).card = b)
    (σ : Perm ι) (τ : Perm κ) (hπ : Function.Semiconj π σ τ)
    {m : ℕ} (hpow : σ^m = 1) (hcop : m.Coprime b.factorial)
    {k : κ} (hfix : τ k = k) {i : ι} (hi : π i = k) : σ i = i := by
  have hfiber (x : ι) : π (σ x) = k ↔ π x = k := by
    calc
      _ ↔ τ (π x) = τ k := by rw [hπ x,hfix]
      _ ↔ _ := τ.injective.eq_iff
  let σk : Perm {x // π x = k} := σ.subtypePerm hfiber
  have hpowk : σk^m = 1 := by
    ext x : 1
    apply Subtype.ext
    change (((σ.subtypePerm hfiber ^ m) x : {x // π x = k}) : ι) = x.val
    simp only [Perm.subtypePerm_pow,Perm.subtypePerm_apply,hpow,Perm.one_apply]
  have hsize : Fintype.card {x // π x = k} = b := by
    rw [Fintype.card_subtype]
    exact hcard k
  have hσk : σk = 1 := perm_eq_one_of_pow_eq_one_of_coprime_factorial σk hpowk
    (by simpa only [hsize] using hcop)
  exact congrArg Subtype.val (Equiv.congr_fun hσk ⟨i,hi⟩)

omit [Fintype κ] in
/-- With this coprimality condition, each packet occupation is either zero
or the whole block size, according as the block is fixed or moved. -/
theorem partition_support_occupation_of_coprime (π : ι → κ) {b : ℕ}
    (hcard : ∀ k, (partitionFiber π k).card = b)
    (σ : Perm ι) (τ : Perm κ) (hπ : Function.Semiconj π σ τ)
    {m : ℕ} (hpow : σ^m = 1) (hcop : m.Coprime b.factorial) (k : κ) :
    partitionOccupation π σ.support k = if τ k = k then 0 else b := by
  by_cases hfix : τ k = k
  · rw [if_pos hfix]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hik⟩ := mem_filter.mp hi
    exact (Perm.mem_support.mp hi)
      (partition_fixed_block_pointwise π hcard σ τ hπ hpow hcop hfix hik)
  · rw [if_neg hfix]
    have he : (σ.support.filter (π · = k)) = partitionFiber π k := by
      ext i
      simp only [mem_filter,Perm.mem_support,mem_partitionFiber]
      constructor
      · exact And.right
      · intro hik
        refine ⟨?_,hik⟩
        intro hσ
        have ht := hπ i
        rw [hσ,hik] at ht
        exact hfix ht.symm
    exact (congrArg Finset.card he).trans (hcard k)

/-- The support consists of exactly all the points in the moved blocks. -/
theorem support_card_eq_blockSize_mul_of_coprime (π : ι → κ) {b : ℕ}
    (hcard : ∀ k, (partitionFiber π k).card = b)
    (σ : Perm ι) (τ : Perm κ) (hπ : Function.Semiconj π σ τ)
    {m : ℕ} (hpow : σ^m = 1) (hcop : m.Coprime b.factorial) :
    σ.support.card = b*τ.support.card := by
  calc
    _ = ∑ k, partitionOccupation π σ.support k := (partitionOccupation_sum π _).symm
    _ = ∑ k, if τ k = k then 0 else b := by
      simp only [partition_support_occupation_of_coprime π hcard σ τ hπ hpow hcop]
    _ = ∑ k ∈ τ.support, b := by
      rw [Perm.support,Finset.sum_filter]
      simp only [ite_not]
    _ = _ := by simp [mul_comm]

/-- In particular, the block size divides the support size. -/
theorem blockSize_dvd_support_card_of_coprime (π : ι → κ) {b : ℕ}
    (hcard : ∀ k, (partitionFiber π k).card = b)
    (σ : Perm ι) (τ : Perm κ) (hπ : Function.Semiconj π σ τ)
    {m : ℕ} (hpow : σ^m = 1) (hcop : m.Coprime b.factorial) :
    b ∣ σ.support.card :=
  ⟨τ.support.card,support_card_eq_blockSize_mul_of_coprime π hcard σ τ hπ hpow hcop⟩

/-- An odd-order permutation preserving a partition into pairs has even
support. This does not require its nontrivial cycles to have equal length. -/
theorem even_support_of_odd_exponent_on_pairs (π : ι → κ)
    (hcard : ∀ k, (partitionFiber π k).card = 2)
    (σ : Perm ι) (τ : Perm κ) (hπ : Function.Semiconj π σ τ)
    {m : ℕ} (hodd : Odd m) (hpow : σ^m = 1) : Even σ.support.card := by
  apply even_iff_two_dvd.mpr
  exact blockSize_dvd_support_card_of_coprime π hcard σ τ hπ hpow
    (by simpa only [show Nat.factorial 2 = 2 by decide] using hodd.coprime_two_right)

/-- Odd support and an odd killing exponent exclude every preserved
partition into pairs. -/
theorem odd_support_excludes_pairs (π : ι → κ)
    (hcard : ∀ k, (partitionFiber π k).card = 2)
    (σ : Perm ι) {m : ℕ} (hm : Odd m) (hpow : σ^m = 1)
    (hsupport : Odd σ.support.card) :
    ¬ ∃ τ : Perm κ, Function.Semiconj π σ τ := by
  rintro ⟨τ,hτ⟩
  exact (Nat.not_even_iff_odd.mpr hsupport)
    (even_support_of_odd_exponent_on_pairs π hcard σ τ hτ hm hpow)

end Energy
end Laguerre
