import Laguerre.HeightOnePackets

/-!
# Power divisibility at nodes attached to a block partition

The local input to the many-block parameter bound is proved directly for
the actual Galois action. If the packet width is `ℓ P`, where `P` is prime
and `0 < ℓ < b < P` for the block size `b`, every prime above the degree
has valuation divisible by `P` at the corresponding parameter node.

The proof uses the already constructed inertia orbits. A valuation not
divisible by `P` would force `b ∣ ℓ P`; coprimality with `P` would then give
`b ∣ ℓ`, a contradiction. No cyclic inertia generator is assumed.
-/

noncomputable section
namespace Laguerre.RootBlock

open Polynomial

/-- A short multiple of a large prime width forces the corresponding
prime to divide every valuation numerator at a rational prime above `n`. -/
theorem prime_dvd_node_factorization_of_short_multiple {n s p j P ℓ : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hp : p.Prime) (hnp : n < p) (hs : 0 < s) (hj : j < n)
    (hnode : p ∣ s+j) (hP : P.Prime) (hbP : B.size < P)
    (hℓ : 0 < ℓ) (hℓb : ℓ < B.size) (hwidth : n-j = ℓ*P) :
    P ∣ (s+j).factorization p := by
  by_contra hPe
  have hPN : P ∣ n-j := hwidth ▸ dvd_mul_left P ℓ
  have hd := B.size_dvd_nodeWidth hf hp hnp hs hj hnode hP hbP hPN hPe
  rw [hwidth] at hd
  have hbc : B.size.Coprime P :=
    (hP.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by have := B.size_ge_two; omega) hbP)).symm
  exact (Nat.not_dvd_of_pos_of_lt hℓ hℓb) (hbc.dvd_of_dvd_mul_right hd)

/-- The two widths `P` and `2P` in the many-block argument both force
`P`-divisibility of all large-prime exponents. -/
theorem prime_dvd_two_width_node_factorization {n s p P ℓ : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hb : 3 ≤ B.size) (hbP : B.size < P)
    (hp : p.Prime) (hnp : n < p) (hs : 0 < s)
    (hP : P.Prime) (hℓ : ℓ = 1 ∨ ℓ = 2) (hwidth : ℓ*P ≤ n)
    (hnode : p ∣ s+(n-ℓ*P)) : P ∣ (s+(n-ℓ*P)).factorization p := by
  apply B.prime_dvd_node_factorization_of_short_multiple (ℓ := ℓ) hf hp hnp hs
    (by have := hP.pos; rcases hℓ with rfl | rfl <;> omega) hnode hP hbP
    (by rcases hℓ with rfl | rfl <;> omega)
    (by rcases hℓ with rfl | rfl <;> omega)
  exact Nat.sub_sub_self hwidth

/-- A partition with at least three blocks has size at most `n/3`. -/
theorem three_mul_size_le_degree {n s : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : 3 ≤ B.count) : 3*B.size ≤ n := by
  have h := Nat.mul_le_mul_left B.size hc
  simpa only [B.size_mul_count hf, natDegree_H, Nat.mul_comm B.size 3] using h

/-- The prime interval used in the parameter-height proof automatically
lies above the size of every partition with at least three blocks. -/
theorem size_lt_prime_of_third_lt {n s P : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : 3 ≤ B.count) (hP : n < 3*P) : B.size < P := by
  have h := B.three_mul_size_le_degree hf hc
  omega

/-- Concrete local arithmetic in the entire prime interval `(n/3,n/2]`.
The only group hypothesis is an actual block with size and count at least
three. -/
theorem prime_dvd_two_node_factorization_of_many_blocks {n s p P ℓ : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hb : 3 ≤ B.size) (hc : 3 ≤ B.count)
    (hp : p.Prime) (hnp : n < p) (hs : 0 < s)
    (hP : P.Prime) (hPlo : n < 3*P) (hPhi : 2*P ≤ n)
    (hℓ : ℓ = 1 ∨ ℓ = 2) (hnode : p ∣ s+(n-ℓ*P)) :
    P ∣ (s+(n-ℓ*P)).factorization p := by
  apply B.prime_dvd_two_width_node_factorization hf hb
    (B.size_lt_prime_of_third_lt hf hc hPlo) hp hnp hs hP hℓ _ hnode
  rcases hℓ with rfl | rfl <;> omega

end Laguerre.RootBlock
