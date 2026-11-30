import Laguerre.AppellIrreducibilitySupport
import Laguerre.ScalarNaturalCoefficient

/-!
# Large-parameter irreducibility for the two-scale Appell family

The proved scalar logarithm estimate converts the polynomial radical
bound into a subpower bound for the parameter height.  Together with
the convolution root strip and the four-fiber separation theorem, this
gives the integral-parameter Appell application without an additional
analytic or irreducibility hypothesis.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Real UniqueFactorizationMonoid

/-- A positive power of the degree eventually exceeds every fixed positive constant. -/
theorem eventually_rpow_exceeds {t M : ℝ} (ht : 0 < t) (hM : 0 < M) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → M < (n : ℝ)^t := by
  obtain ⟨k, hk⟩ := exists_nat_gt (exp (log M/t))
  refine ⟨max 2 k, le_max_left _ _, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hkn : k ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcut := (Real.lt_log_iff_exp_lt hnpos).mpr (hk.trans_le (by exact_mod_cast hkn))
  have h := (div_lt_iff₀ ht).mp hcut
  rw [Real.rpow_def_of_pos hnpos]
  exact (Real.log_lt_iff_lt_exp hM).mp h

/-- Large positive integral parameters give irreducibility, uniformly in
all nonexceptional integer scales in the established growth range. -/
theorem eventually_irreducible_growing_integral_scales {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ exceptionalScales → (c : ℝ) ≤ (n : ℝ)^(1/3472 : ℝ) →
      ∀ s : ℕ, 0 < s → (n : ℝ)^ε ≤ log s → Irreducible (family n (s : ℚ) (c : ℚ)) := by
  obtain ⟨K, N₀, hN₀, hsupport⟩ := eventually_reducible_prime_support
  let t := ε/2
  let η := t/(2*((K : ℝ)+1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hηK : ((K : ℝ)+1)*(2*η) = t := by dsimp [η]; field_simp
  have htt : t+t = ε := by dsimp [t]; ring
  have hC : (1 : ℝ) ≤ Laguerre.Slab.scalarNaturalCoefficient := by
    exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) Laguerre.Slab.scalarNaturalCoefficient_ge_two)
  obtain ⟨D, hD, hheight⟩ := nearby_height_of_exponential_prime hC
    Laguerre.Slab.exponential_prime_logarithm_estimate_nat hη
  obtain ⟨N₁, hN₁, hcut⟩ := eventually_rpow_exceeds ht (show 0 < 6+D by linarith)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn c hc hexc hscale s hs hlarge
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hN₁.trans hn₁
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let Z := (n : ℝ)^t
  have hZ : 1 ≤ Z := Real.one_le_rpow hn1 ht.le
  have hZpos : 0 < Z := by linarith
  have hZlarge : 6+D < Z := hcut n hn₁
  have hZ2 : (n : ℝ)^ε = Z*Z := by rw [← htt, Real.rpow_add hnpos]
  by_contra hred
  obtain ⟨i, j, hij, hj, hrad⟩ := hsupport n hn₀ c hc hexc hscale s hs hred
  let x := s+i
  let h := j-i
  have hx : 0 < x := by dsimp [x]; omega
  have hh : 0 < h := by dsimp [h]; omega
  have hxy : x+h = s+j := by dsimp [x, h]; omega
  have hh3 : h ≤ 3 := by dsimp [h]; omega
  have hfit := hheight x h hx hh
  rw [hxy] at hfit
  have hlogs : log s ≤ log x := Real.log_le_log (by exact_mod_cast hs)
    (by exact_mod_cast (show s ≤ x by dsimp [x]; omega))
  have hlogh : log h ≤ 2 := by
    have hhlog := Real.log_le_log (show (0 : ℝ) < h by exact_mod_cast hh)
      (show (h : ℝ) ≤ 3 by exact_mod_cast hh3)
    have hlog3 : log (3 : ℝ) ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)]
    exact hhlog.trans hlog3
  have hr : ((radical (x*(s+j)) : ℕ) : ℝ) ≤ (n : ℝ)^((K : ℝ)+1) := by
    rw [Real.rpow_add hnpos, Real.rpow_natCast, Real.rpow_one]
    have hcast : ((radical (x*(s+j)) : ℕ) : ℝ) ≤ (n : ℝ)^K := by exact_mod_cast hrad
    exact hcast.trans (le_mul_of_one_le_right (by positivity) hn1)
  have hrpow := Real.rpow_le_rpow (by positivity) hr (show 0 ≤ 2*η by positivity)
  rw [← Real.rpow_mul hnpos.le, hηK] at hrpow
  have hDbound := mul_le_mul_of_nonneg_left hrpow (show 0 ≤ D by linarith)
  change D*_ ≤ D*Z at hDbound
  have hupper : log s ≤ (6+D)*Z := by linarith
  have hstrict : log s < Z*Z := hupper.trans_lt (mul_lt_mul_of_pos_right hZlarge hZpos)
  exact hstrict.not_ge (hZ2 ▸ hlarge)

/-- The integral-parameter application at scale `2`: every positive
exponent in the parameter-height threshold is permitted. -/
theorem eventually_family_irreducible {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → (n : ℝ)^ε ≤ log s →
      Irreducible (family n (s : ℚ) 2) := by
  obtain ⟨N₀, hN₀⟩ := eventually_irreducible_growing_integral_scales hε
  obtain ⟨N₁, _, hN₁⟩ := eventually_rpow_exceeds (show (0 : ℝ) < 1/3472 by norm_num)
    (show (0 : ℝ) < 2 by norm_num)
  refine ⟨max N₀ N₁, ?_⟩
  intro n s hn hs hlarge
  simpa using hN₀ n ((le_max_left _ _).trans hn) 2 (by decide) two_not_exceptional
    ((hN₁ n ((le_max_right _ _).trans hn)).le) s hs hlarge

end Laguerre.Appell
