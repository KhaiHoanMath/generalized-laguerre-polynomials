import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-!
# Canonical power-free factors

The local inertia arguments give divisibility of the valuations at large
primes. This file extracts the actual integral power factor, with exact
valuation identities. The same construction works for every exponent,
including exponents that vary from one node to another.
-/

namespace Laguerre
open Finset
open scoped Classical

/-- The factor left after reducing every prime valuation modulo `r`. -/
def powerFreePart (m r : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (m.factorization p % r)

/-- The integral `r`th root of the extracted perfect-power factor. -/
def powerRootPart (m r : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (m.factorization p / r)

theorem powerFreePart_pos (m r : ℕ) : 0 < powerFreePart m r :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem powerRootPart_pos (m r : ℕ) : 0 < powerRootPart m r :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- The extraction is an equality of positive natural numbers. -/
theorem eq_powerFreePart_mul_powerRootPart {m : ℕ} (hm : 0 < m) (r : ℕ) :
    m = powerFreePart m r * powerRootPart m r ^ r := by
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm.ne'
    _ = ∏ p ∈ m.primeFactors,
        p ^ (m.factorization p % r) * (p ^ (m.factorization p / r)) ^ r := by
      apply prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add, Nat.mul_comm (m.factorization p / r), Nat.mod_add_div]
    _ = powerFreePart m r * powerRootPart m r ^ r := by
      rw [prod_mul_distrib, prod_pow]
      rfl

private theorem factorization_primeFactors_product (m p : ℕ) (e : ℕ → ℕ)
    (hzero : ∀ q, q ∉ m.primeFactors → e q = 0) :
    (∏ q ∈ m.primeFactors, q ^ e q).factorization p = e p := by
  rw [Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  calc
    (∑ q ∈ m.primeFactors, (q ^ e q).factorization p) =
        ∑ q ∈ m.primeFactors, if q = p then e p else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
      by_cases h : q = p
      · subst q
        simp
      · simp [h, Ne.symm h]
    _ = e p := by
      by_cases h : p ∈ m.primeFactors
      · simp [h]
      · simp [hzero p h]

/-- The retained factor has exactly the remainder valuations. -/
theorem factorization_powerFreePart (m r p : ℕ) :
    (powerFreePart m r).factorization p = m.factorization p % r := by
  apply factorization_primeFactors_product
  intro q hq
  rw [Finsupp.notMem_support_iff.mp hq, Nat.zero_mod]

/-- The extracted root has exactly the quotient valuations. -/
theorem factorization_powerRootPart (m r p : ℕ) :
    (powerRootPart m r).factorization p = m.factorization p / r := by
  apply factorization_primeFactors_product
  intro q hq
  rw [Finsupp.notMem_support_iff.mp hq, Nat.zero_div]

/-- In particular, no prime occurs to the `r`th power in the remainder. -/
theorem factorization_powerFreePart_lt (m : ℕ) {r : ℕ} (hr : 0 < r) (p : ℕ) :
    (powerFreePart m r).factorization p < r := by
  rw [factorization_powerFreePart]
  exact Nat.mod_lt _ hr

theorem powerFreePart_dvd (m r : ℕ) : powerFreePart m r ∣ m := by
  by_cases hm : m = 0
  · simp [hm]
  · exact ⟨powerRootPart m r ^ r,
      eq_powerFreePart_mul_powerRootPart (Nat.pos_of_ne_zero hm) r⟩

/-- Divisibility of all large-prime valuations gives an `n`-smooth
power-free factor. -/
theorem powerFreePart_smooth_of_large_exponents {m n r : ℕ}
    (hdiv : ∀ p : ℕ, p.Prime → n < p → p ∣ m → r ∣ m.factorization p) :
    ∀ p : ℕ, p.Prime → p ∣ powerFreePart m r → p ≤ n := by
  intro p hp hpa
  by_contra hpn
  have hpm := hpa.trans (powerFreePart_dvd m r)
  have hmod := Nat.mod_eq_zero_of_dvd (hdiv p hp (lt_of_not_ge hpn) hpm)
  have hpos := (hp.dvd_iff_one_le_factorization (powerFreePart_pos m r).ne').mp hpa
  rw [factorization_powerFreePart, hmod] at hpos
  omega

/-- The canonical smooth-power decomposition, retaining all exact
valuation information. -/
theorem exists_smooth_mul_power_of_factorization {m n r : ℕ} (hm : 0 < m)
    (hdiv : ∀ p : ℕ, p.Prime → n < p → p ∣ m → r ∣ m.factorization p) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m = a*b^r ∧
      (∀ p : ℕ, p.Prime → p ∣ a → p ≤ n) ∧
      ∀ p : ℕ, a.factorization p = m.factorization p % r := by
  exact ⟨powerFreePart m r, powerRootPart m r,
    powerFreePart_pos m r, powerRootPart_pos m r,
    eq_powerFreePart_mul_powerRootPart hm r,
    powerFreePart_smooth_of_large_exponents hdiv,
    factorization_powerFreePart m r⟩

/-- Conversely, a smooth coefficient forces every large-prime valuation
of the represented integer to be divisible by the exponent. -/
theorem large_exponents_of_smooth_mul_power {m n a b r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hm : m = a*b^r)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ n) :
    ∀ p : ℕ, p.Prime → n < p → r ∣ m.factorization p := by
  intro p hp hnp
  have hpa : ¬p ∣ a := fun h => hnp.not_ge (hsmooth p hp h)
  rw [hm, Nat.factorization_mul ha.ne' (pow_ne_zero _ hb.ne'),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpa,
    Nat.factorization_pow, Finsupp.smul_apply]
  simp

/-- A divisor supported on a prescribed set of primes divides the
corresponding part of the original integer. -/
theorem divisor_dvd_prime_product {m a : ℕ} (ha : 0 < a) (hm : 0 < m)
    (ham : a ∣ m) (P : Finset ℕ) (hP : a.primeFactors ⊆ P) :
    a ∣ ∏ p ∈ P, p ^ m.factorization p := by
  have hval := (Nat.factorization_le_iff_dvd ha.ne' hm.ne').mpr ham
  calc
    a = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
      Nat.prod_primeFactors_pow_factorization ha.ne'
    _ ∣ ∏ p ∈ a.primeFactors, p ^ m.factorization p :=
      prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (hval p)
    _ ∣ ∏ p ∈ P, p ^ m.factorization p :=
      prod_dvd_prod_of_subset _ _ _ hP

/-- A large-prime valuation is unchanged on dividing out a small factor. -/
theorem factorization_div_eq_of_large_prime {m g n p : ℕ}
    (hgm : g ∣ m) (hgn : g ≤ n) (hnp : n < p) :
    (m/g).factorization p = m.factorization p := by
  rw [Nat.factorization_div hgm, Finsupp.tsub_apply,
    Nat.factorization_eq_zero_of_lt (hgn.trans_lt hnp), Nat.sub_zero]

end Laguerre
