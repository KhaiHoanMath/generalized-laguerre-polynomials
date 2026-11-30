import Laguerre.AppellIrreducibilityRationalHeights
import Laguerre.AppellIrreducibilitySupport

/-!
# Prime support for rational Appell parameters

The rational four-fiber separation is applied to the centered trace
divided by the denominator.  Homogenization keeps the two selected
nonzero values integral, and their heights give a power of `b*n`.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Finset UniqueFactorizationMonoid

theorem eventually_reducible_rational_prime_support :
    ∃ K N : ℕ, 6 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ exceptionalScales → (c : ℝ) ≤ (n : ℝ)^(1/3472 : ℝ) →
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      ¬Irreducible (scaledFamily n (a : ℚ) b (c : ℚ)) →
      ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧ radical ((a+i*b)*(a+j*b)) ≤ (b*n)^K := by
  obtain ⟨K, N₁, hN₁, hheight⟩ := scaledFiniteFiberValue_polynomial_bound
  obtain ⟨N₂, hseparate⟩ := eventually_four_fibers_explicit_scale
  refine ⟨2*K, max 6 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro n hn c hc hexc hscale a b ha hb hab hred
  have hn6 : 6 ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hn)
  have hcn : c ≤ n := by
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow : (n : ℝ)^(1/3472 : ℝ) ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hnr (show (1/3472 : ℝ) ≤ 1 by norm_num)
    exact_mod_cast hscale.trans hpow
  have hredZ : ¬Irreducible (scaledFamily n (a : ℤ) b c) := by
    intro hi
    apply hred
    simpa using (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (monic_scaledFamily n (a : ℤ) b c).isPrimitive).mp hi
  have hne : scaledFamily n (a : ℤ) b c ≠ 1 := by
    intro he
    have hd := congrArg natDegree he
    simp at hd
    omega
  rw [(monic_scaledFamily n (a : ℤ) b c).irreducible_iff_lt_natDegree_lt hne] at hredZ
  push Not at hredZ
  obtain ⟨f, hf, hdf, hdiv⟩ := hredZ
  simp only [mem_Ioc, natDegree_scaledFamily] at hdf
  have hdpos : 0 < f.natDegree := hdf.1
  have hdlt : f.natDegree < n := by omega
  let A := scaledFamilyCenteredTrace f a c
  have hA : |A| ≤ ((b*n : ℕ) : ℤ)^4 :=
    scaledFamilyCenteredTrace_le_fourth_power (by omega) ha hb hc hcn hf hdiv hdlt.le
  have hnBn : n ≤ b*n := Nat.le_mul_of_pos_left n hb
  have hbBn : b ≤ b*n := Nat.le_mul_of_pos_right b (by omega)
  have hBn1 : (1 : ℤ) ≤ (b*n : ℕ) := by exact_mod_cast (show 1 ≤ b*n by omega)
  have hBn4 : ((b*n : ℕ) : ℤ) ≤ ((b*n : ℕ) : ℤ)^4 := by
    simpa using pow_le_pow_right₀ hBn1 (show 1 ≤ 4 by omega)
  have hn4 : |(n : ℤ)| ≤ ((b*n : ℕ) : ℤ)^4 := by
    rw [abs_of_nonneg (by positivity)]
    exact (show (n : ℤ) ≤ (b*n : ℕ) by exact_mod_cast hnBn).trans hBn4
  have hc4 : |c| ≤ ((b*n : ℕ) : ℤ)^4 := by
    rw [abs_of_nonneg (by omega)]
    exact hcn.trans (by simpa using hn4)
  have hd4 : |(f.natDegree : ℤ)| ≤ ((b*n : ℕ) : ℤ)^4 := by
    rw [abs_of_nonneg (by positivity)]
    exact (show (f.natDegree : ℤ) ≤ n by exact_mod_cast hdlt.le).trans (by simpa using hn4)
  have hb4 : |(b : ℤ)| ≤ ((b*n : ℕ) : ℤ)^4 := by
    rw [abs_of_nonneg (by positivity)]
    exact (show (b : ℤ) ≤ (b*n : ℕ) by exact_mod_cast hbBn).trans hBn4
  obtain ⟨i, j, hij, hj, hiQ, hjQ⟩ := hseparate n hn₂ c hc hexc hscale
    ((A : ℚ)/b) (f.natDegree : ℚ) (by exact_mod_cast hdpos) (by exact_mod_cast hdlt)
  let V (m : ℕ) : ℤ := scaledFiniteFiberValue (n : ℤ) c A f.natDegree b m
  have hbQ : (b : ℚ) ≠ 0 := by positivity
  have hmap (m : ℕ) : (V m : ℚ) = (b : ℚ)^(2^(2*m))*fiberValue n c ((A : ℚ)/b) f.natDegree m := by
    rw [fiberValue_eq_finiteFiberValue]
    have he := map_scaledFiniteFiberValue (Int.castRingHom ℚ) (n : ℤ) c A f.natDegree b m
    have hh := scaledFiniteFiberValue_eq (n : ℚ) c A f.natDegree b m hbQ
    calc
      _ = scaledFiniteFiberValue (n : ℚ) (c : ℚ) (A : ℚ) f.natDegree b m := by
        simpa [V] using he
      _ = _ := hh
  have hi : V i ≠ 0 := by
    have hh : (V i : ℚ) ≠ 0 := by rw [hmap]; exact mul_ne_zero (pow_ne_zero _ hbQ) hiQ
    exact_mod_cast hh
  have hj' : V j ≠ 0 := by
    have hh : (V j : ℚ) ≠ 0 := by rw [hmap]; exact mul_ne_zero (pow_ne_zero _ hbQ) hjQ
    exact_mod_cast hh
  have hrad : radical ((a+i*b)*(a+j*b)) ≤ (V i*V j).natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hi hj'))
    apply radical_dvd_natAbs_of_prime_dvd
    intro p hp hprod
    rcases hp.dvd_mul.mp hprod with hpi | hpj
    · exact dvd_mul_of_dvd_left (prime_dvd_scaledFiniteFiberValue (by omega) hab hp hpi c hf hdiv) _
    · exact dvd_mul_of_dvd_right (prime_dvd_scaledFiniteFiberValue (by omega) hab hp hpj c hf hdiv) _
  have hsize : (V i*V j).natAbs ≤ (b*n)^(2*K) := by
    apply (Nat.cast_le (α := ℤ)).mp
    rw [Int.natCast_natAbs, abs_mul, Nat.cast_pow]
    have hhi := hheight (b*n) (hn₁.trans hnBn) n c A f.natDegree b hn4 hc4 hA hd4 hb4 i (by omega)
    have hhj := hheight (b*n) (hn₁.trans hnBn) n c A f.natDegree b hn4 hc4 hA hd4 hb4 j hj
    change |V i| * |V j| ≤ ((b*n : ℕ) : ℤ)^(2*K)
    calc
      _ ≤ ((b*n : ℕ) : ℤ)^K*((b*n : ℕ) : ℤ)^K := mul_le_mul hhi hhj (abs_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  exact ⟨i, j, hij, hj, hrad.trans hsize⟩

end Laguerre.Appell
