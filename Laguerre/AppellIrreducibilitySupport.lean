import Laguerre.AppellIrreducibilityHeights
import Laguerre.AppellUniformScales
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Radical.NatInt

/-!
# Prime-support bounds from a reducible Appell specialization

The four-fiber separation theorem selects two nonzero integral trace
values.  Their polynomial height bounds and the specialization divisibility
proved separately then bound the radical of two nearby parameter values.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Finset UniqueFactorizationMonoid

/-- Prime divisibility puts the radical into the absolute value of an integer. -/
theorem radical_dvd_natAbs_of_prime_dvd {k : ℕ} (v : ℤ)
    (h : ∀ p : ℕ, p.Prime → p ∣ k → (p : ℤ) ∣ v) :
    radical k ∣ v.natAbs := by
  by_cases hz : v.natAbs = 0
  · rw [hz]
    exact dvd_zero _
  apply (Nat.radical_dvd_iff hz).mpr
  intro p hp
  obtain ⟨hp, hk, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp (h p hp hk), hz⟩

/-- Reducibility gives polynomially small prime support at two distinct
fibers, uniformly in the established range of growing scales. -/
theorem eventually_reducible_prime_support :
    ∃ K N : ℕ, 6 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ exceptionalScales → (c : ℝ) ≤ (n : ℝ)^(1/3472 : ℝ) →
      ∀ s : ℕ, 0 < s → ¬Irreducible (family n (s : ℚ) (c : ℚ)) →
      ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧ radical ((s+i)*(s+j)) ≤ n^K := by
  obtain ⟨K, N₁, hN₁, hheight⟩ := finiteFiberValue_polynomial_bound
  obtain ⟨N₂, hseparate⟩ := eventually_four_fibers_explicit_scale
  refine ⟨2*K, max 6 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro n hn c hc hexc hscale s hs hred
  have hn6 : 6 ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hn)
  have hcn : c ≤ n := by
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow : (n : ℝ)^(1/3472 : ℝ) ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hnr (show (1/3472 : ℝ) ≤ 1 by norm_num)
    exact_mod_cast hscale.trans hpow
  have hredZ : ¬Irreducible (family n (s : ℤ) c) := by
    intro hi
    apply hred
    simpa using (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (monic_family n (s : ℤ) c).isPrimitive).mp hi
  have hne : family n (s : ℤ) c ≠ 1 := by
    intro he
    have hd := congrArg natDegree he
    simp at hd
    omega
  rw [(monic_family n (s : ℤ) c).irreducible_iff_lt_natDegree_lt hne] at hredZ
  push Not at hredZ
  obtain ⟨f, hf, hdf, hdiv⟩ := hredZ
  simp only [mem_Ioc, natDegree_family] at hdf
  have hdpos : 0 < f.natDegree := hdf.1
  have hdlt : f.natDegree < n := by omega
  let A := familyCenteredTrace f s c
  have hA : |A| ≤ (n : ℤ)^4 :=
    familyCenteredTrace_le_fourth_power (by omega) hs hc hcn hf hdiv hdlt.le
  have hn1 : (1 : ℤ) ≤ n := by omega
  have hn4 : (n : ℤ) ≤ (n : ℤ)^4 := by
    simpa using pow_le_pow_right₀ hn1 (show 1 ≤ 4 by omega)
  have hc4 : |c| ≤ (n : ℤ)^4 := by rw [abs_of_nonneg (by omega)]; exact hcn.trans hn4
  have hd4 : |(f.natDegree : ℤ)| ≤ (n : ℤ)^4 := by
    rw [abs_of_nonneg (by positivity)]
    exact (show (f.natDegree : ℤ) ≤ n by exact_mod_cast hdlt.le).trans hn4
  obtain ⟨i, j, hij, hj, hiQ, hjQ⟩ := hseparate n hn₂ c hc hexc hscale
    (A : ℚ) (f.natDegree : ℚ) (by exact_mod_cast hdpos) (by exact_mod_cast hdlt)
  let V (m : ℕ) : ℤ := finiteFiberValue (n : ℤ) c A f.natDegree m
  have hmap (m : ℕ) : (V m : ℚ) = fiberValue n c A f.natDegree m := by
    rw [fiberValue_eq_finiteFiberValue]
    simpa [V] using map_finiteFiberValue (Int.castRingHom ℚ) (n : ℤ) c A f.natDegree m
  have hi : V i ≠ 0 := by intro he; exact hiQ ((hmap i).symm.trans (by simp [he]))
  have hj' : V j ≠ 0 := by intro he; exact hjQ ((hmap j).symm.trans (by simp [he]))
  have hrad : radical ((s+i)*(s+j)) ≤ (V i * V j).natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hi hj'))
    apply radical_dvd_natAbs_of_prime_dvd
    intro p hp hprod
    rcases hp.dvd_mul.mp hprod with hpi | hpj
    · exact dvd_mul_of_dvd_left (prime_dvd_finiteFiberValue (by omega) hp hpi c hf hdiv) _
    · exact dvd_mul_of_dvd_right (prime_dvd_finiteFiberValue (by omega) hp hpj c hf hdiv) _
  have hsize : (V i * V j).natAbs ≤ n^(2*K) := by
    apply (Nat.cast_le (α := ℤ)).mp
    rw [Int.natCast_natAbs, abs_mul, Nat.cast_pow]
    have hhi := hheight n hn₁ c A f.natDegree hc4 hA hd4 i (by omega)
    have hhj := hheight n hn₁ c A f.natDegree hc4 hA hd4 j hj
    change |V i| * |V j| ≤ (n : ℤ)^(2*K)
    calc
      _ ≤ (n : ℤ)^K*(n : ℤ)^K := mul_le_mul hhi hhj (abs_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  exact ⟨i, j, hij, hj, hrad.trans hsize⟩

end Laguerre.Appell
