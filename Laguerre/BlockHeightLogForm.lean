import Laguerre.BlockHeightWitness

/-!
# The logarithmic form attached to the selected block nodes

The finite witness gives an explicit nonzero form in two rational bases
and at most six prime bases. This file proves its identity, upper bound,
coefficient bounds, and the heights of both rational bases.
-/

noncomputable section
namespace Laguerre
open Finset Polynomial Real
open scoped Classical

private theorem log_nat_power_product {d x P : ℕ} (hd : 0<d) (hx : 0<x)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) (e : ℕ → ℕ) :
    Real.log ((d*x^P*(∏ p ∈ E, p^(e p)):ℕ):ℝ) =
      Real.log d+(P:ℝ)*Real.log x+∑ p ∈ E, (e p:ℝ)*Real.log p := by
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have hx' : (x:ℝ)≠0 := by exact_mod_cast hx.ne'
  have hp : ∀ p ∈ E, (p:ℝ)^(e p)≠0 := fun p hp =>
    pow_ne_zero _ (by exact_mod_cast (hE p hp).ne_zero)
  push_cast
  rw [Real.log_mul (mul_ne_zero hd' (pow_ne_zero _ hx'))
    (Finset.prod_ne_zero_iff.mpr hp), Real.log_mul hd' (pow_ne_zero _ hx'),
    Real.log_pow,Real.log_prod hp]
  simp only [Real.log_pow]

namespace BlockHeightWitness

variable {n s : ℕ} (W : BlockHeightWitness n s)

/-- All prime bases used in the selected logarithmic form. -/
def exceptionalPrimes : Finset ℕ := W.primesOne ∪ W.primesTwo

theorem exceptionalPrimes_card : W.exceptionalPrimes.card ≤ 6 :=
  (card_union_le _ _).trans W.primes_card

theorem exceptionalPrimes_small : W.exceptionalPrimes ⊆ n.primesLE :=
  union_subset W.primesOne_small W.primesTwo_small

/-- Signed residue exponents of the assigned primes. -/
def primeCoefficient (p : ℕ) : ℤ :=
  (if p∈W.primesOne then (((s+(n-W.widthPrime)).factorization p % W.widthPrime:ℕ):ℤ) else 0) -
  (if p∈W.primesTwo then (((s+(n-2*W.widthPrime)).factorization p % W.widthPrime:ℕ):ℤ) else 0)

theorem primeCoefficient_abs_lt (p : ℕ) :
    |(W.primeCoefficient p:ℝ)| < W.widthPrime := by
  have h₁ := Nat.mod_lt ((s+(n-W.widthPrime)).factorization p) W.widthPrime_prime.pos
  have h₂ := Nat.mod_lt ((s+(n-2*W.widthPrime)).factorization p) W.widthPrime_prime.pos
  have h₁' : (((s+(n-W.widthPrime)).factorization p % W.widthPrime:ℕ):ℝ) < W.widthPrime := by
    exact_mod_cast h₁
  have h₂' : (((s+(n-2*W.widthPrime)).factorization p % W.widthPrime:ℕ):ℝ) < W.widthPrime := by
    exact_mod_cast h₂
  have hp' : (0:ℝ)<W.widthPrime := by exact_mod_cast W.widthPrime_prime.pos
  simp only [primeCoefficient,Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero]
  split_ifs <;> rw [abs_lt] <;> constructor <;>
    linarith [Nat.cast_nonneg (α:=ℝ) ((s+(n-W.widthPrime)).factorization p % W.widthPrime),
      Nat.cast_nonneg (α:=ℝ) ((s+(n-2*W.widthPrime)).factorization p % W.widthPrime)]

theorem primeCoefficient_sum :
    (∑ p ∈ W.exceptionalPrimes, (W.primeCoefficient p:ℝ)*Real.log p) =
      (∑ p ∈ W.primesOne,
        (((s+(n-W.widthPrime)).factorization p % W.widthPrime:ℕ):ℝ)*Real.log p) -
      ∑ p ∈ W.primesTwo,
        (((s+(n-2*W.widthPrime)).factorization p % W.widthPrime:ℕ):ℝ)*Real.log p := by
  simp only [primeCoefficient,Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero,
    sub_mul,sum_sub_distrib,ite_mul,zero_mul]
  congr 1
  · rw [←sum_filter]
    congr 1
    ext p
    simp [exceptionalPrimes]
  · rw [←sum_filter]
    congr 1
    ext p
    simp [exceptionalPrimes]

/-- The logarithm of the ratio of the two nearby nodes. -/
def logForm : ℝ := Real.log (s+(n-W.widthPrime):ℕ)-Real.log (s+(n-2*W.widthPrime):ℕ)

/-- Exact expression in two rational logarithms and at most six primes. -/
theorem logForm_eq :
    W.logForm = Real.log W.cofactorOne-Real.log W.cofactorTwo+
      (W.widthPrime:ℝ)*(Real.log W.rootOne-Real.log W.rootTwo)+
      ∑ p ∈ W.exceptionalPrimes, (W.primeCoefficient p:ℝ)*Real.log p := by
  have h₁ := congrArg (fun m : ℕ => Real.log (m:ℝ)) W.nodeOne_eq
  have h₂ := congrArg (fun m : ℕ => Real.log (m:ℝ)) W.nodeTwo_eq
  rw [log_nat_power_product W.cofactorOne_pos W.rootOne_pos W.primesOne
    (fun p hp => Nat.prime_of_mem_primesLE (W.primesOne_small hp))] at h₁
  rw [log_nat_power_product W.cofactorTwo_pos W.rootTwo_pos W.primesTwo
    (fun p hp => Nat.prime_of_mem_primesLE (W.primesTwo_small hp))] at h₂
  rw [logForm,h₁,h₂,W.primeCoefficient_sum]
  ring

theorem logForm_pos (hs : 0<s) : 0<W.logForm := by
  apply sub_pos.mpr
  apply Real.log_lt_log (by exact_mod_cast (show 0<s+(n-2*W.widthPrime) by omega))
  exact_mod_cast (show s+(n-2*W.widthPrime) < s+(n-W.widthPrime) by
    have := W.widthPrime_upper
    have := W.widthPrime_prime.pos
    omega)

/-- The elementary upper estimate uses only the distance between the
two nodes and the lower endpoint `s`. -/
theorem logForm_le (hs : 0<s) : W.logForm ≤ (n:ℝ)/s := by
  let z₁ := s+(n-W.widthPrime)
  let z₂ := s+(n-2*W.widthPrime)
  have hz₂ : (0:ℝ)<z₂ := by dsimp [z₂]; exact_mod_cast (show 0<s+(n-2*W.widthPrime) by omega)
  have hz₁ : (0:ℝ)<z₁ := by dsimp [z₁]; exact_mod_cast (show 0<s+(n-W.widthPrime) by omega)
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hdiff : (z₁:ℝ)-(z₂:ℝ)=W.widthPrime := by
    exact_mod_cast (show (z₁:ℤ)-(z₂:ℤ)=W.widthPrime by
      have := W.widthPrime_upper
      dsimp [z₁,z₂]
      omega)
  have h := Real.log_le_sub_one_of_pos (div_pos hz₁ hz₂)
  rw [Real.log_div hz₁.ne' hz₂.ne'] at h
  have hid : (z₁:ℝ)/z₂-1 = ((z₁:ℝ)-z₂)/z₂ := by field_simp
  rw [hid,hdiff] at h
  apply h.trans
  apply div_le_div₀ (by positivity) _ hs' _
  · exact_mod_cast (show W.widthPrime≤n by have := W.widthPrime_upper; omega)
  · exact_mod_cast (show s≤z₂ by dsimp [z₂]; omega)

/-- After taking one more logarithm the small form gives `log n-log s`. -/
theorem log_logForm_le (hs : 0<s) : Real.log W.logForm ≤ Real.log n-Real.log s := by
  have hn : 0<n := by have := W.widthPrime_upper; have := W.widthPrime_prime.pos; omega
  have h := Real.log_le_log (W.logForm_pos hs) (W.logForm_le hs)
  rw [Real.log_div (show (n:ℝ)≠0 by exact_mod_cast hn.ne')
    (show (s:ℝ)≠0 by exact_mod_cast hs.ne')] at h
  exact h

private theorem root_power_le_node (d x P : ℕ) (E : Finset ℕ) (e : ℕ→ℕ)
    (hd : 0<d) (hE : ∀ p∈E, p.Prime) : x^P ≤ d*x^P*∏ p∈E, p^(e p) := by
  have he : 1≤∏ p∈E, p^(e p) := Finset.one_le_prod (fun p hp =>
    Nat.one_le_pow _ _ (hE p hp).pos)
  calc
    x^P ≤ d*x^P := Nat.le_mul_of_pos_left _ hd
    _ ≤ _ := Nat.le_mul_of_pos_right _ he

/-- The extracted powers have logarithmic height at most
`log(s+n)/P`, before any asymptotic comparison. -/
theorem root_log_height :
    Real.log W.rootOne ≤ Real.log ((s:ℝ)+n)/W.widthPrime ∧
      Real.log W.rootTwo ≤ Real.log ((s:ℝ)+n)/W.widthPrime := by
  have hp : (0:ℝ)<W.widthPrime := by exact_mod_cast W.widthPrime_prime.pos
  constructor
  · apply (le_div_iff₀ hp).mpr
    have hnode : W.rootOne^W.widthPrime ≤ s+n := by
      have h := root_power_le_node W.cofactorOne W.rootOne W.widthPrime W.primesOne
        (fun p => (s+(n-W.widthPrime)).factorization p % W.widthPrime)
        W.cofactorOne_pos (fun p hp => Nat.prime_of_mem_primesLE (W.primesOne_small hp))
      rw [←W.nodeOne_eq] at h
      omega
    have h := Real.log_le_log
      (pow_pos (show (0:ℝ)<W.rootOne by exact_mod_cast W.rootOne_pos) _)
      (show (W.rootOne:ℝ)^W.widthPrime ≤ (s:ℝ)+n by exact_mod_cast hnode)
    rw [Real.log_pow] at h
    nlinarith
  · apply (le_div_iff₀ hp).mpr
    have hnode : W.rootTwo^W.widthPrime ≤ s+n := by
      have h := root_power_le_node W.cofactorTwo W.rootTwo W.widthPrime W.primesTwo
        (fun p => (s+(n-2*W.widthPrime)).factorization p % W.widthPrime)
        W.cofactorTwo_pos (fun p hp => Nat.prime_of_mem_primesLE (W.primesTwo_small hp))
      rw [←W.nodeTwo_eq] at h
      omega
    have h := Real.log_le_log
      (pow_pos (show (0:ℝ)<W.rootTwo by exact_mod_cast W.rootTwo_pos) _)
      (show (W.rootTwo:ℝ)^W.widthPrime ≤ (s:ℝ)+n by exact_mod_cast hnode)
    rw [Real.log_pow] at h
    nlinarith

end BlockHeightWitness
end Laguerre
