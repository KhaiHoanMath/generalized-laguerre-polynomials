import Laguerre.AppellIrreducibilityRationalSupport
import Laguerre.AppellIrreducibility

/-!
# Appell irreducibility with polynomially bounded denominators

The homogeneous finite-fiber values bound the prime support of two nearby
members of the progression `a, a+b, a+2*b, a+3*b`.  The proved scalar
logarithm estimate then excludes every proper factor when the numerator
is sufficiently large.  Scaling the roots back gives irreducibility of
the original Appell family at the rational parameter `a/b`.

The degree thresholds below are existential; no computable cutoff is
claimed by these statements.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Real UniqueFactorizationMonoid

/-- Uniform irreducibility of the integral normalization, with a
polynomial denominator bound and a growing nonexceptional scale. -/
theorem eventually_scaledFamily_irreducible {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ exceptionalScales → (c : ℝ) ≤ (n : ℝ)^(1/3472 : ℝ) →
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (b : ℝ) ≤ (n : ℝ)^B → (n : ℝ)^ε ≤ log a →
      Irreducible (scaledFamily n (a : ℚ) b (c : ℚ)) := by
  obtain ⟨K, N₀, hN₀, hsupport⟩ := eventually_reducible_rational_prime_support
  let d := (B+1)*(K : ℝ)+1
  let t := ε/2
  let η := t/(2*d)
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hη : 0 < η := div_pos ht (by positivity)
  have hdη : d*(2*η) = t := by dsimp [η]; field_simp
  have htt : t+t = ε := by dsimp [t]; ring
  have hC : (1 : ℝ) ≤ Laguerre.Slab.scalarNaturalCoefficient := by
    exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) Laguerre.Slab.scalarNaturalCoefficient_ge_two)
  obtain ⟨D, hD, hheight⟩ := nearby_height_of_exponential_prime hC
    Laguerre.Slab.exponential_prime_logarithm_estimate_nat hη
  let M := 10+2*B/t+D
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨N₁, hN₁, hcut⟩ := eventually_rpow_exceeds ht hM
  refine ⟨max N₀ N₁, hN₁.trans (le_max_right _ _), ?_⟩
  intro n hn c hc hexc hscale a b ha hb hab hden hlarge
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hN₁.trans hn₁
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  let Z := (n : ℝ)^t
  have hZ : 1 ≤ Z := Real.one_le_rpow hn1 ht.le
  have hZpos : 0 < Z := by linarith
  have hZlarge : M < Z := hcut n hn₁
  have hZ2 : (n : ℝ)^ε = Z*Z := by rw [← htt, Real.rpow_add hnpos]
  by_contra hred
  obtain ⟨i, j, hij, hj, hrad⟩ := hsupport n hn₀ c hc hexc hscale a b ha hb hab hred
  let x := a+i*b
  let h := (j-i)*b
  have hdij : 0 < j-i := by omega
  have hx : 0 < x := by dsimp [x]; omega
  have hh : 0 < h := Nat.mul_pos hdij hb
  have hxy : x+h = a+j*b := by
    dsimp [x, h]
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hij.le]
  have hfit := hheight x h hx hh
  rw [hxy] at hfit
  have hala : log a ≤ log x := Real.log_le_log hapos
    (by exact_mod_cast (show a ≤ x from Nat.le_add_right _ _))
  have hhnat : h ≤ 3*b := Nat.mul_le_mul_right b (by omega)
  have hhlog := Real.log_le_log (show (0 : ℝ) < h by exact_mod_cast hh)
    (show (h : ℝ) ≤ 3*b by exact_mod_cast hhnat)
  rw [Real.log_mul (by norm_num) hbpos.ne'] at hhlog
  have hblog := Real.log_le_log hbpos hden
  rw [Real.log_rpow hnpos] at hblog
  have hlog3 : log (3 : ℝ) ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)]
  have hblog' : log h ≤ 2+B*log n := by linarith
  have hr : ((radical (x*(a+j*b)) : ℕ) : ℝ) ≤ (n : ℝ)^d := by
    have hcast : ((radical (x*(a+j*b)) : ℕ) : ℝ) ≤ ((b : ℝ)*n)^K := by
      exact_mod_cast hrad
    calc
      _ ≤ ((b : ℝ)*n)^K := hcast
      _ ≤ ((n : ℝ)^B*n)^K := by gcongr
      _ = (n : ℝ)^((B+1)*(K : ℝ)) := by
        rw [Real.rpow_mul_natCast hnpos.le, Real.rpow_add hnpos, Real.rpow_one]
      _ ≤ (n : ℝ)^d := Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [d]; linarith)
  have hradpow := Real.rpow_le_rpow (by positivity) hr (show 0 ≤ 2*η by positivity)
  rw [← Real.rpow_mul hnpos.le, hdη] at hradpow
  have hdprod := mul_le_mul_of_nonneg_left hradpow (show 0 ≤ D by linarith)
  change D*_ ≤ D*Z at hdprod
  have hln : log n ≤ Z/t := Real.log_le_rpow_div hnpos.le ht
  have hlogh : 2*log h ≤ 4+(2*B/t)*Z := by
    have hscaled := mul_le_mul_of_nonneg_left hln hB
    calc
      2*log h ≤ 4+2*(B*(Z/t)) := by linarith
      _ = _ := by ring
  have hbnd : log a ≤ M*Z := by dsimp only [M]; linarith
  have hcontra : log a < Z*Z := hbnd.trans_lt (mul_lt_mul_of_pos_right hZlarge hZpos)
  exact hcontra.not_ge (hZ2 ▸ hlarge)

/-- A proper monic factor would remain proper after scaling every root. -/
theorem family_irreducible_of_scaledFamily_mul {n : ℕ} (hn : 0 < n)
    (s b c : ℚ) (hi : Irreducible (scaledFamily n (s*b) b c)) :
    Irreducible (family n s c) := by
  have hne : family n s c ≠ 1 := by
    intro he
    have hd := congrArg natDegree he
    simp at hd
    omega
  have hnes : scaledFamily n (s*b) b c ≠ 1 := by
    intro he
    have hd := congrArg natDegree he
    simp at hd
    omega
  rw [(monic_family n s c).irreducible_iff_lt_natDegree_lt hne]
  intro f hf hdf hdiv
  have hdivs := scaleRoots_dvd _ _ (r := b) hdiv
  rw [← scaledFamily_mul] at hdivs
  apply ((monic_scaledFamily n (s*b) b c).irreducible_iff_lt_natDegree_lt hnes).mp hi
    (f.scaleRoots b) ((monic_scaleRoots_iff b).mpr hf) _ hdivs
  simpa using hdf

/-- The rational Appell application: polynomially bounded denominators,
uniformly over all nonexceptional scales up to `n^(1/3472)`. -/
theorem eventually_family_irreducible_rational_scales {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      2 ≤ c → c ∉ exceptionalScales → (c : ℝ) ≤ (n : ℝ)^(1/3472 : ℝ) →
      ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (b : ℝ) ≤ (n : ℝ)^B → (n : ℝ)^ε ≤ log a →
      Irreducible (family n ((a : ℚ)/b) (c : ℚ)) := by
  obtain ⟨N, hN, hirr⟩ := eventually_scaledFamily_irreducible hB hε
  refine ⟨N, ?_⟩
  intro n hn c hc hexc hscale a b ha hb hab hden hlarge
  have hi := hirr n hn c hc hexc hscale a b ha hb hab hden hlarge
  apply family_irreducible_of_scaledFamily_mul (by omega) ((a : ℚ)/b) b c
  simpa only [div_mul_cancel₀ _ (show (b : ℚ) ≠ 0 by positivity)] using hi

/-- The rational-parameter application at the fixed scale `2`. -/
theorem eventually_family_irreducible_rational {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n a b : ℕ, N ≤ n → 0 < a → 0 < b → a.Coprime b →
      (b : ℝ) ≤ (n : ℝ)^B → (n : ℝ)^ε ≤ log a →
      Irreducible (family n ((a : ℚ)/b) 2) := by
  obtain ⟨N₀, hN₀⟩ := eventually_family_irreducible_rational_scales hB hε
  obtain ⟨N₁, _, hN₁⟩ := eventually_rpow_exceeds (show (0 : ℝ) < 1/3472 by norm_num)
    (show (0 : ℝ) < 2 by norm_num)
  refine ⟨max N₀ N₁, ?_⟩
  intro n a b hn ha hb hab hden hlarge
  simpa using hN₀ n ((le_max_left _ _).trans hn) 2 (by decide) two_not_exceptional
    ((hN₁ n ((le_max_right _ _).trans hn)).le) a b ha hb hab hden hlarge

end Laguerre.Appell
