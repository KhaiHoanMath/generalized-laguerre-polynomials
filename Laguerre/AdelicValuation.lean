import Laguerre.AdelicProduct
import Laguerre.GlobalEnergy
import Mathlib.RingTheory.Valuation.Integral

/-!
# Normalized finite-place energy

The normalization `vₚ(p) = 1` converts a chosen extension of a rational prime
norm into an additive valuation. Applying the local layer inequality to roots
of a monic integral polynomial then requires only the stated separation bound.
-/

namespace Laguerre.Adelic

open Finset Energy
open scoped BigOperators

variable {K : Type*} [Field K]

private noncomputable def placeValue (w : K →*₀ ℝ) (D : ℝ) (x : K) : WithTop ℝ := by
  classical
  exact if x = 0 then ⊤ else ((-Real.log (w x) / D : ℝ) : WithTop ℝ)

/-- Additive valuation obtained from a nonarchimedean multiplicative norm.
`D` is a positive scaling constant, ordinarily the logarithm of a prime. -/
noncomputable def logValuation (w : K →*₀ ℝ) (hw : ∀ x, 0 ≤ w x)
    (hna : ∀ x y, w (x+y) ≤ max (w x) (w y)) (D : ℝ) (hD : 0 < D) :
    AddValuation K (WithTop ℝ) := by
  classical
  apply AddValuation.of (placeValue w D)
  · simp [placeValue]
  · simp [placeValue]
  · intro x y
    by_cases hx : x = 0
    · simp [hx, placeValue]
    by_cases hy : y = 0
    · simp [hy, placeValue]
    by_cases hxy : x+y = 0
    · simp [placeValue, hxy]
    have hpos (z : K) (hz : z ≠ 0) : 0 < w z :=
      lt_of_le_of_ne (hw z) ((map_ne_zero w).mpr hz).symm
    simp only [placeValue, if_neg hx, if_neg hy, if_neg hxy, ← WithTop.coe_min,
      WithTop.coe_le_coe]
    rcases le_total (w x) (w y) with h | h
    · apply (min_le_right _ _).trans
      exact div_le_div_of_nonneg_right (neg_le_neg
        (Real.log_le_log (hpos _ hxy) ((hna _ _).trans_eq (max_eq_right h)))) hD.le
    · apply (min_le_left _ _).trans
      exact div_le_div_of_nonneg_right (neg_le_neg
        (Real.log_le_log (hpos _ hxy) ((hna _ _).trans_eq (max_eq_left h)))) hD.le
  · intro x y
    by_cases hx : x = 0
    · simp [hx, placeValue]
    by_cases hy : y = 0
    · simp [hy, placeValue]
    rw [placeValue, if_neg (mul_ne_zero hx hy), placeValue, if_neg hx, placeValue, if_neg hy,
      ← WithTop.coe_add, map_mul, Real.log_mul ((map_ne_zero w).mpr hx) ((map_ne_zero w).mpr hy)]
    congr 1
    ring

theorem logValuation_height {w : K →*₀ ℝ} {hw hna D hD} {x : K} (hx : x ≠ 0) :
    valHeight (logValuation w hw hna D hD) x = -Real.log (w x) / D := by
  simp [logValuation, valHeight, placeValue, hx]

/-- Every additive valuation of a field is nonnegative on algebraic integers. -/
theorem integral_nonneg (v : AddValuation K (WithTop ℝ)) {x : K} (hx : IsIntegral ℤ x) :
    0 ≤ v x := by
  let u := v.toValuation
  have h : IsIntegral u.integer x := hx.tower_top
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp h

variable {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]

private theorem primeNorm_nonneg (p : Nat.Primes) (x : E) : 0 ≤ extendedPrimeNorm E p x := by
  let : Fact p.val.Prime := ⟨p.property⟩
  exact norm_nonneg ((IsAlgClosed.lift : E →ₐ[ℚ] PadicAlgCl p.val) x)

private theorem primeNorm_nonarchimedean (p : Nat.Primes) (x y : E) :
    extendedPrimeNorm E p (x+y) ≤ max (extendedPrimeNorm E p x) (extendedPrimeNorm E p y) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let e : E →ₐ[ℚ] PadicAlgCl p.val := IsAlgClosed.lift
  change ‖e (x+y)‖ ≤ max ‖e x‖ ‖e y‖
  rw [map_add]
  exact PadicAlgCl.isNonarchimedean p.val _ _

private theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log (p.val : ℝ) :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

/-- A normalized additive extension of the p-adic valuation to the number field. -/
noncomputable def normalizedValuation (E : Type*) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (p : Nat.Primes) : AddValuation E (WithTop ℝ) :=
  logValuation (extendedPrimeNorm E p) (primeNorm_nonneg p) (primeNorm_nonarchimedean p)
    (Real.log (p.val : ℝ)) (log_prime_pos p)

theorem normalizedValuation_height (p : Nat.Primes) {x : E} (hx : x ≠ 0) :
    valHeight (normalizedValuation E p) x * Real.log (p.val : ℝ) =
      primeLog (extendedPrimeNorm E) p.val x := by
  rw [normalizedValuation, logValuation_height hx, div_mul_cancel₀ _ (log_prime_pos p).ne']
  rcases p with ⟨p, hp⟩
  simp [primeLog, hp]

theorem normalizedValuation_prime [CharZero E] (p : Nat.Primes) :
    normalizedValuation E p (p.val : E) = 1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have hz : (p.val : E) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hv := extendedPrimeNorm_rat (E:=E) p (p.val : ℚ)
  simp only [map_natCast] at hv
  rw [padicNorm.padicNorm_p_of_prime, Rat.cast_inv, Rat.cast_natCast] at hv
  change placeValue _ _ _ = _
  rw [placeValue, if_neg hz, hv, Real.log_inv, neg_neg, div_self (log_prime_pos p).ne']
  rfl

end Laguerre.Adelic
