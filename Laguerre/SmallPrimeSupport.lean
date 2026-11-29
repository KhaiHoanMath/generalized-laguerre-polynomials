import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Radical.NatInt

/-!
# Counting large primes in a small radical

If `radical k < n^m` with `n ≥ 2`, fewer than `m` members of
`k.primeFactors` can be at least `n`. For positive `k`, this counts
its distinct prime divisors; the finite set is empty at zero. Thus the
growing prime rank of a positive four-fiber obstruction must come from
primes below the degree.
-/

namespace Laguerre
open Finset UniqueFactorizationMonoid

/-- Each member of `k.primeFactors` at least `n` costs a factor of `n`
in the radical. No condition on the valuations or on `k` is needed
with the finite-set convention `Nat.primeFactors 0 = ∅`. -/
theorem large_primeFactors_card_lt_of_radical_lt_pow {n k m : ℕ}
    (hn : 2 ≤ n) (hrad : radical k < n^m) :
    (k.primeFactors.filter (n ≤ ·)).card < m := by
  let P := k.primeFactors.filter (n ≤ ·)
  have hpow : n^P.card ≤ ∏ p ∈ P, p := by
    calc
      _ = ∏ _p ∈ P, n := by simp
      _ ≤ _ := prod_le_prod' (fun p hp => (mem_filter.mp hp).2)
  have hprod : (∏ p ∈ P, p) ≤ radical k := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < n)).mp
    ((hpow.trans hprod).trans_lt hrad)

/-- Under the four-fiber radical bound, at most five distinct prime
divisors are at least the degree. All remaining prime rank is below it. -/
theorem primeFactors_card_le_small_add_five {n k : ℕ}
    (hn : 2 ≤ n) (hrad : radical k < n^6) :
    (k.primeFactors.filter (n ≤ ·)).card ≤ 5 ∧
      k.primeFactors.card ≤ (k.primeFactors.filter (· < n)).card + 5 := by
  have hlarge := large_primeFactors_card_lt_of_radical_lt_pow hn hrad
  have hsplit := card_filter_add_card_filter_not
    (s := k.primeFactors) (fun p => p < n)
  simp only [not_lt] at hsplit
  constructor <;> omega

end Laguerre
