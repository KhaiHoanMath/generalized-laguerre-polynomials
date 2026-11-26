import Laguerre.SmoothPowers
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.PrimeCounting

/-!
# Maximal-valuation deletion in a primitive arithmetic progression

This is the factorial divisibility used in the dense-power progression theorem.
The common difference is cancelled using coprimality of the initial term
and common difference. At a chosen prime,
all nodes except one of maximal valuation divide the corresponding
distances to that node, prime part by prime part. Distances to the
left and right give the two factorials in a binomial coefficient.
-/

namespace Laguerre
open Finset

private theorem prod_dvd_factorial_of_distinct_offsets (I : Finset ℕ) (m : ℕ)
    (a h : ℕ → ℕ) (hinj : Set.InjOn h (I : Set ℕ))
    (hb : ∀ i ∈ I, 1 ≤ h i ∧ h i ≤ m) (hd : ∀ i ∈ I, a i ∣ h i) :
    (∏ i ∈ I, a i) ∣ m.factorial := by
  have h₁ := prod_dvd_prod_of_dvd a h hd
  have hi : I.image h ⊆ Ico 1 (m+1) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ⟨(hb j hj).1, Nat.lt_succ_of_le (hb j hj).2⟩
  have h₂ := prod_dvd_prod_of_subset _ _ id hi
  rw [prod_image (f := id) hinj] at h₂
  change (∏ i ∈ I, h i) ∣ ∏ x ∈ Ico 1 (m+1), x at h₂
  rw [Finset.prod_Ico_id_eq_factorial] at h₂
  exact h₁.trans h₂

/-- Delete the prime power part only at its maximal-valuation node.
The remaining parts for this prime divide the factorial of the interval
length, even for an arbitrary subset of nodes. -/
theorem progression_max_prime_product_dvd_factorial {n s d p r : ℕ} {I : Finset ℕ}
    (hsd : s.Coprime d) (hI : I ⊆ range n) (hr : r ∈ I)
    (hmax : ∀ j ∈ I, (s+d*j).factorization p ≤ (s+d*r).factorization p) :
    (∏ j ∈ I.erase r, p^(s+d*j).factorization p) ∣ (n-1).factorial := by
  let D := I.erase r
  let a := fun j => p^(s+d*j).factorization p
  have hrn := mem_range.mp (hI hr)
  have hdvd (j : ℕ) (hj : j ∈ I) : a j ∣ s+d*j ∧ a j ∣ s+d*r :=
    ⟨Nat.ordProj_dvd _ _, (pow_dvd_pow p (hmax j hj)).trans (Nat.ordProj_dvd _ _)⟩
  have hleft : (∏ j ∈ D.filter (· < r), a j) ∣ r.factorial := by
    apply prod_dvd_factorial_of_distinct_offsets _ _ _ (fun j => r-j)
    · intro j hj k hk he
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      dsimp at he
      omega
    · intro j hj
      have h := (mem_filter.mp hj).2
      omega
    · intro j hj
      have hj' := mem_of_mem_erase (mem_filter.mp hj).1
      obtain ⟨h₁,h₂⟩ := hdvd j hj'
      have hcop : (a j).Coprime d := Nat.Coprime.of_dvd_left h₁
        ((Nat.coprime_add_mul_left_left s d j).mpr hsd)
      apply hcop.dvd_of_dvd_mul_left
      simpa only [Nat.add_sub_add_left, ← Nat.mul_sub] using Nat.dvd_sub h₂ h₁
  have hright : (∏ j ∈ D.filter (fun j => ¬j<r), a j) ∣ (n-1-r).factorial := by
    apply prod_dvd_factorial_of_distinct_offsets _ _ _ (fun j => j-r)
    · intro j hj k hk he
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      dsimp at he
      omega
    · intro j hj
      obtain ⟨hjD,hjr⟩ := mem_filter.mp hj
      obtain ⟨hne,hI'⟩ := mem_erase.mp hjD
      have hjn := mem_range.mp (hI hI')
      omega
    · intro j hj
      have hj' := mem_of_mem_erase (mem_filter.mp hj).1
      obtain ⟨h₁,h₂⟩ := hdvd j hj'
      have hcop : (a j).Coprime d := Nat.Coprime.of_dvd_left h₁
        ((Nat.coprime_add_mul_left_left s d j).mpr hsd)
      apply hcop.dvd_of_dvd_mul_left
      simpa only [Nat.add_sub_add_left, ← Nat.mul_sub] using Nat.dvd_sub h₁ h₂
  have h := (mul_dvd_mul hleft hright).trans (Nat.factorial_mul_factorial_dvd_factorial (by omega : r ≤ n-1))
  rwa [prod_filter_mul_prod_filter_not] at h

private theorem prod_distinct_prime_powers_dvd {P : Finset ℕ} {e : ℕ → ℕ} {M : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h : ∀ p ∈ P, p^(e p) ∣ M) :
    (∏ p ∈ P, p^(e p)) ∣ M := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hpr := hP p (mem_insert_self _ _)
    have ht q hq := hP q (mem_insert_of_mem hq)
    rw [prod_insert hp]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (h p (mem_insert_self _ _))
      (ih ht (fun q hq => h q (mem_insert_of_mem hq)))
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact Nat.coprime_pow_primes _ _ hpr (ht q hq) (fun he => hp (he ▸ hq))

/-- For a prescribed finite set of primes and a choice of maximal node for
each prime, remove its prime part at precisely that node. The resulting
product divides `(n-1)!`, independently of the common difference. -/
theorem progression_max_all_primes_dvd {n s d : ℕ} {I P : Finset ℕ} (r : ℕ → ℕ)
    (hsd : s.Coprime d) (hI : I ⊆ range n) (hP : ∀ p ∈ P, p.Prime)
    (hr : ∀ p ∈ P, r p ∈ I)
    (hmax : ∀ p ∈ P, ∀ j ∈ I, (s+d*j).factorization p ≤ (s+d*r p).factorization p) :
    (∏ p ∈ P, ∏ j ∈ I.erase (r p), p^(s+d*j).factorization p) ∣ (n-1).factorial := by
  simp_rw [Finset.prod_pow_eq_pow_sum]
  exact prod_distinct_prime_powers_dvd hP (fun p hp => by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact progression_max_prime_product_dvd_factorial hsd hI (hr p hp) (hmax p hp))

/-- Maximal-valuation deletion in a primitive progression. Removing at most one node for each
chosen prime leaves a set whose entire smooth part divides `(n-1)!`. -/
theorem exists_smooth_progression_deletion {n s d : ℕ} (I P : Finset ℕ)
    (hsd : s.Coprime d) (hI : I ⊆ range n) (hP : ∀ p ∈ P, p.Prime) :
    ∃ J ⊆ I, I.card ≤ J.card + P.card ∧
      (∏ j ∈ J, ∏ p ∈ P, p^(s+d*j).factorization p) ∣ (n-1).factorial := by
  classical
  by_cases hne : I.Nonempty
  · choose r hr hm using fun p : ℕ => I.exists_max_image (fun j => (s+d*j).factorization p) hne
    let R := P.image r
    let J := I \ R
    have hsub : J ⊆ I := sdiff_subset
    have hdel : I.card ≤ J.card + P.card := by
      have hR : R.card ≤ P.card := card_image_le
      have hU : I ⊆ J ∪ R := by
        intro j hj
        by_cases h : j ∈ R
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,h⟩)
      have hu := (card_le_card hU).trans (card_union_le ..)
      omega
    refine ⟨J,hsub,hdel,?_⟩
    rw [Finset.prod_comm]
    refine (prod_dvd_prod_of_dvd _ _ fun p hp =>
        prod_dvd_prod_of_subset J (I.erase (r p)) (fun j => p^(s+d*j).factorization p) ?_).trans
      (progression_max_all_primes_dvd r hsd hI hP (fun p _ => hr p) (fun p _ => hm p))
    intro j hj
    obtain ⟨hjI,hjR⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨fun h => hjR (h ▸ mem_image_of_mem r hp),hjI⟩
  · have h := Finset.not_nonempty_iff_eq_empty.mp hne
    subst I
    exact ⟨∅,by simp,by simp,by simp⟩

/-- The first arithmetic step of the dense-power theorem, for arbitrary
node-dependent exponents. After deleting at most `π(M)` terms, the product
of all canonical power-free coefficients divides `(k-1)!`. -/
theorem exists_powerFree_progression_deletion {k A d M : ℕ} (r : ℕ → ℕ)
    (hA : 0 < A) (hAd : A.Coprime d) (I : Finset ℕ) (hI : I ⊆ range k)
    (hlarge : ∀ j ∈ I, ∀ p : ℕ, p.Prime → M < p →
      p ∣ A+d*j → r j ∣ (A+d*j).factorization p) :
    ∃ J ⊆ I, I.card ≤ J.card + M.primeCounting ∧
      (∏ j ∈ J, powerFreePart (A+d*j) (r j)) ∣ (k-1).factorial := by
  obtain ⟨J,hJI,hcard,hprod⟩ := exists_smooth_progression_deletion I M.primesLE
    hAd hI (fun p hp => Nat.prime_of_mem_primesLE hp)
  refine ⟨J,hJI,?_,?_⟩
  · simpa only [Nat.primesLE_card_eq_primeCounting] using hcard
  · refine (prod_dvd_prod_of_dvd _ _ fun j hj => ?_).trans hprod
    apply divisor_dvd_prime_product (powerFreePart_pos _ _) (by omega)
      (powerFreePart_dvd _ _)
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    apply Nat.mem_primesLE.mpr
    exact ⟨powerFreePart_smooth_of_large_exponents (hlarge j (hJI hj)) p hpr
      (Nat.dvd_of_mem_primeFactors hp), hpr⟩

end Laguerre
