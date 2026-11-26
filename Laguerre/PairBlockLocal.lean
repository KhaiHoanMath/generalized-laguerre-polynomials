import Laguerre.HeightOnePackets

/-!
# Large-prime exponents forced by pair blocks

At an odd packet width, a partition into pairs is incompatible with
inertia orbits whose sizes are divisible by an odd prime. The actual
inertia-field argument therefore forces divisibility of the node's
valuation numerator. For widths `3(1+2t)`, every prime above the degree
occurs to an exponent divisible by three, as needed in the progression
of cubes argument.
-/

noncomputable section
namespace Laguerre.RootBlock
open Polynomial

/-- For an odd packet width, any prime divisor of the width greater
than two must divide every large-prime valuation numerator if pair
blocks exist. All inertia data are supplied internally. -/
theorem prime_dvd_node_factorization_of_pair {n s p j P : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hB : B.size = 2) (hp : p.Prime) (hnp : n < p)
    (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hP : P.Prime) (hP2 : 2 < P) (hPN : P ∣ n-j) (hodd : Odd (n-j)) :
    P ∣ (s+j).factorization p := by
  by_contra hPe
  have hdiv := B.size_dvd_nodeWidth hf hp hnp hs hj hnode hP
    (by simpa only [hB] using hP2) hPN hPe
  rw [hB] at hdiv
  obtain ⟨k,hk⟩ := hodd
  omega

/-- The local cubic condition in the pair-block argument. -/
theorem three_dvd_node_factorization_of_pair {n s p j : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hB : B.size = 2) (hp : p.Prime) (hnp : n < p)
    (hs : 0 < s) (hj : j < n) (hnode : p ∣ s+j)
    (hthree : 3 ∣ n-j) (hodd : Odd (n-j)) :
    3 ∣ (s+j).factorization p :=
  B.prime_dvd_node_factorization_of_pair hf hB hp hnp hs hj hnode
    (by decide) (by omega) hthree hodd

/-- The concrete odd widths used by the paper, in their natural-number
range, satisfy the cubic valuation condition at every prime above `n`. -/
theorem three_dvd_pair_progression_factorization {n s p t : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hB : B.size = 2) (hp : p.Prime) (hnp : n < p) (hs : 0 < s)
    (hwidth : 3*(1+2*t) ≤ n) (hnode : p ∣ s+(n-3*(1+2*t))) :
    3 ∣ (s+(n-3*(1+2*t))).factorization p := by
  apply B.three_dvd_node_factorization_of_pair hf hB hp hnp hs
    (by omega) hnode
  · rw [Nat.sub_sub_self hwidth]
    exact dvd_mul_right 3 (1+2*t)
  · rw [Nat.sub_sub_self hwidth]
    exact ⟨1+3*t,by omega⟩

end Laguerre.RootBlock

namespace Laguerre
open Finset Polynomial
open scoped Classical

/-- If every large-prime exponent is divisible by three, extracting the
quotients of the exponents leaves a positive smooth factor and a cube. -/
theorem exists_smooth_mul_cube_of_factorization {m n : ℕ} (hm : 0 < m)
    (hdiv : ∀ p : ℕ, p.Prime → n < p → p ∣ m → 3 ∣ m.factorization p) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ m = a*b^3 ∧
      ∀ p : ℕ, p.Prime → p ∣ a → p ≤ n := by
  let a := ∏ p ∈ m.primeFactors, p^(m.factorization p%3)
  let b := ∏ p ∈ m.primeFactors, p^(m.factorization p/3)
  have ha : 0 < a := Finset.prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  have hb : 0 < b := Finset.prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  refine ⟨a,b,ha,hb,?_,?_⟩
  · calc
      m = ∏ p ∈ m.primeFactors, p^m.factorization p :=
        Nat.prod_primeFactors_pow_factorization hm.ne'
      _ = ∏ p ∈ m.primeFactors,
          p^(m.factorization p%3)*(p^(m.factorization p/3))^3 := by
        apply Finset.prod_congr rfl
        intro p _
        rw [←pow_mul,←pow_add]
        congr 1
        omega
      _ = a*b^3 := by rw [Finset.prod_mul_distrib,Finset.prod_pow]
  · intro p hp hpa
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpa
    have heq : p=q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp
      (hp.dvd_of_dvd_pow hpq)
    subst q
    by_contra hpn
    have he := hdiv p hp (lt_of_not_ge hpn) (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.mod_eq_zero_of_dvd he,pow_zero] at hpq
    exact hp.not_dvd_one hpq

namespace RootBlock

/-- An odd width divisible by three has a node which is a cube times
a positive `n`-smooth integer whenever pair blocks exist. -/
theorem node_eq_smooth_mul_cube_of_pair {n s j : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hB : B.size = 2) (hs : 0 < s) (hj : j < n)
    (hthree : 3 ∣ n-j) (hodd : Odd (n-j)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ s+j = a*b^3 ∧
      ∀ p : ℕ, p.Prime → p ∣ a → p ≤ n := by
  apply exists_smooth_mul_cube_of_factorization (by omega : 0<s+j)
  intro p hp hnp hnode
  exact B.three_dvd_node_factorization_of_pair hf hB hp hnp hs hj hnode hthree hodd

end RootBlock
end Laguerre
