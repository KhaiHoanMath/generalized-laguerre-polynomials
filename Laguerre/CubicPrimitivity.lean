import Laguerre.CubicPrimes
import Laguerre.CubicNewton
import Laguerre.GaloisBlocks

/-!
# Actual Galois cycles and primitivity in the cubic parameter range

The prime-counting argument supplies a square-free prime window. The local
Newton argument makes its prime divide the actual splitting-field Galois
order. Cauchy's theorem then gives a long prime cycle, and irreducibility
implies primitivity. No inertia generator or general Jordan theorem is
assumed in these results.
-/

noncomputable section
namespace Laguerre
open Polynomial Filter MulAction

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- An actual prime cycle of the Galois action throughout the cubic range.
The polynomial need not be irreducible for the cycle assertion. -/
theorem eventually_cubic_has_prime_cycle :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (s:ℝ) ≤ (n:ℝ)^3/(10*Real.log n) →
      ∃ p : ℕ, p.Prime ∧ 9*n < 10*p ∧ p+3 ≤ n ∧
        p ∣ Nat.card (H n (s:ℚ)).Gal ∧ HasGaloisCycle (H n (s:ℚ)) p := by
  filter_upwards [eventually_exists_cubic_prime_no_square] with n hn
  intro s hs hsmall
  obtain ⟨p,hp,hlarge,hpn,hsquare⟩ := hn s hs hsmall
  have hhalf : n < 2*p := by omega
  have hdiv := Newton.upper_half_no_square_prime_dvd_galois_order hp hhalf (by omega) hs hsquare
  exact ⟨p,hp,hlarge,hpn,hdiv,hasGaloisCycle_of_dvd_card _ hp
    (by simpa only [natDegree_H] using hhalf) hdiv⟩

/-- Irreducibility makes the actual cubic-range Galois action primitive.
Thus the separate cubic alternating-group input follows from the primitive
group input already used in the final theorem. -/
theorem eventually_cubic_galois_primitive :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      (s:ℝ) ≤ (n:ℝ)^3/(10*Real.log n) →
      Irreducible (H n (s:ℚ)) →
      IsPreprimitive (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ) := by
  filter_upwards [eventually_cubic_has_prime_cycle] with n hn
  intro s hs hsmall hirr
  obtain ⟨p,hp,hlarge,_,hdiv,_⟩ := hn s hs hsmall
  apply root_action_primitive_of_large_prime_dvd hirr hp ?_ hdiv
  simp only [natDegree_H]
  omega

/-- A common absolute threshold for cubic-range primitivity. -/
theorem exists_cubic_galois_primitive :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (s:ℝ) ≤ (n:ℝ)^3/(10*Real.log n) →
      Irreducible (H n (s:ℚ)) →
      IsPreprimitive (H n (s:ℚ)).Gal ((H n (s:ℚ)).rootSet ℂ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually_cubic_galois_primitive
  exact ⟨N,fun n s hn => hN n hn s⟩

end Laguerre
