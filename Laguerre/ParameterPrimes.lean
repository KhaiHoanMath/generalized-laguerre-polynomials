import Laguerre.Basic
import Laguerre.OneSlope
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Int

/-!
# Full packets at primes dividing the Laguerre parameter

For each prime `p ≥ n` dividing the positive parameter `s`, a single edge
restricts every rational factor degree. The restrictions combine across
different primes even when none of their valuations alone is coprime to `n`.
-/

namespace Laguerre

open Polynomial Finset Newton

/-- Product form of the rising factorial used in the coefficient formula. -/
theorem rising_eq_prod {R : Type*} [CommSemiring R] (s : R) (k : ℕ) :
    rising s k = ∏ j ∈ range k, (s + j) := by
  induction k with
  | zero => simp
  | succ k h => simp [rising_succ, prod_range_succ, h]

private theorem parameter_dvd_coeff {n s : ℕ} {j : ℕ} (hj : j < n) :
    (s : ℤ) ∣ (H n (s : ℤ)).coeff j := by
  rw [coeff_H, rising_eq_prod]
  apply dvd_mul_of_dvd_right
  simpa using (Finset.dvd_prod_of_mem (fun i : ℕ => (s : ℤ) + i)
    (Finset.mem_range.mpr (show 0 < n-j by omega)))

private theorem parameter_constant_norm (n s p : ℕ) (hn : 0 < n) [hp : Fact p.Prime]
    (hnp : n ≤ p) (hs : p ∣ s) :
    integerPadic p ((H n (s : ℤ)).coeff 0) = integerPadic p (s : ℤ) := by
  let T := ∏ j ∈ (range n).erase 0, ((s : ℤ) + j)
  have hT : ¬(p : ℤ) ∣ T := by
    apply (Nat.prime_iff_prime_int.mp hp.out).not_dvd_finsetProd
    intro j hj hdiv
    obtain ⟨hj0, hjn⟩ := Finset.mem_erase.mp hj
    have hdr : p ∣ s+j := by exact_mod_cast hdiv
    have hd := (Nat.dvd_add_right hs).mp hdr
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd
    have := mem_range.mp hjn
    omega
  have hT' : integerPadic p T = 1 := by
    change (padicNorm p (T : ℚ) : ℝ) = 1
    exact_mod_cast (padicNorm.int_eq_one_iff (p := p) T).mpr hT
  have hzero : (H n (s : ℤ)).coeff 0 = s*T := by
    simp only [coeff_H, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, rising_eq_prod]
    simpa [T] using (Finset.mul_prod_erase _ (fun j : ℕ => (s : ℤ)+j)
      (Finset.mem_range.mpr hn)).symm
  rw [hzero, map_mul, hT', mul_one]

/-- The full-packet factor-degree restriction at a prime dividing the parameter. -/
theorem factor_degree_dvd_of_parameter_prime {n s p : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hp : p.Prime) (hnp : n ≤ p) (hps : p ∣ s) {f g : ℤ[X]}
    (hf : f.Monic) (hg : g.Monic) (hfg : f*g = H n (s : ℤ)) :
    n ∣ padicValNat p s * f.natDegree := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact Newton.factor_degree_dvd n s p hn hs.ne' (natDegree_H n (s : ℤ))
    (parameter_constant_norm n s p hn hnp hps) (fun _ hj => parameter_dvd_coeff hj)
    hf hg hfg

/-- Joint parameter valuations imply irreducibility over the rational numbers. -/
theorem irreducible_of_parameter_valuations (n s : ℕ) (hn : 0 < n) (hs : 0 < s) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ n ≤ p ∧ p ∣ s)
    (hc : n.Coprime (S.gcd fun p => padicValNat p s)) :
    Irreducible (H n (s : ℚ)) := by
  have hr := irreducible_of_local_degrees S (fun p => padicValNat p s) hn
    (monic_H n (s : ℤ)) (natDegree_H n (s : ℤ)) hc (by
      intro p hS f g hf hg hfg
      obtain ⟨hpp, hnp, hps⟩ := hp p hS
      exact factor_degree_dvd_of_parameter_prime hn hs hpp hnp hps hf hg hfg)
  simpa using hr

end Laguerre
