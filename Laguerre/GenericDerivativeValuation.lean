import Laguerre.GenericNodeValuation
import Laguerre.GenericInertiaSimpleRoots

/-!
# Derivative valuations at the generic parameter nodes

At the node `S = -j`, put `N = n-j`. Every nonunit root has
valuation `v(x)^N = v(S+j)`. The term of index `N-1` in the
derivative is strictly dominant, giving the exact identity
`v(H'(x)) = v(x)^(N-1)`. This controls the poles of trace-dual
elements without replacing the different by the larger discriminant.
-/

noncomputable section
namespace Laguerre.Newton
open Polynomial Finset IsDedekindDomain WithZero

/-- The derivative at a two-level root has a unique dominant term,
provided all positive integer coefficients are valuation units. -/
theorem valuation_derivative_eval_of_two_levels
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {P : K[X]} {n N : ℕ}
    (hdegree : P.natDegree ≤ n) (hN : 0 < N) (hNn : N ≤ n)
    {m : Γ} (hm : 0 < m)
    (hcoeff : ∀ i ≤ n, v (P.coeff i) = if i < N then m else 1)
    (hnat : ∀ i, 0 < i → i ≤ n → v (i : K) = 1)
    {x : K} (hx : P.IsRoot x) (hvx : v x < 1) :
    v (P.derivative.eval x) = v x ^ (N-1) := by
  have hpow := valuation_root_pow_of_two_levels v hdegree hN hNn hm hcoeff hx hvx
  have hxv : 0 < v x := by
    by_contra h
    have hz : v x = 0 := le_antisymm (le_of_not_gt h) zero_le
    rw [hz, zero_pow hN.ne'] at hpow
    exact hm.ne' hpow.symm
  have ht (i : ℕ) (hi : i < n) :
      v (P.derivative.coeff i * x^i) =
        (if i+1 < N then m else 1) * v x^i := by
    rw [map_mul, map_pow, coeff_derivative, map_mul, ← Nat.cast_add_one,
      hcoeff (i+1) (by omega), hnat (i+1) (by omega) (by omega), mul_one]
  have hsum : P.derivative.eval x =
      ∑ i ∈ range n, P.derivative.coeff i * x^i := by
    exact Polynomial.eval_eq_sum_range' ((natDegree_derivative_le P).trans_lt
      (by omega : P.natDegree - 1 < n)) x
  rw [hsum]
  have hmax := v.map_sum_eq_of_lt (s := range n)
    (f := fun i => P.derivative.coeff i * x^i) (j := N-1)
    (by simp only [mem_range]; omega) (by
      intro i hi
      simp only [mem_sdiff, mem_range, mem_singleton] at hi
      rw [ht i hi.1, ht (N-1) (by omega),
        if_neg (by omega : ¬ N-1+1 < N), one_mul]
      by_cases hiN : i+1 < N
      · rw [if_pos hiN, ← hpow, ← pow_add]
        exact pow_lt_pow_right_of_lt_one₀ hxv hvx (by omega : N-1 < N+i)
      · rw [if_neg hiN, one_mul]
        exact pow_lt_pow_right_of_lt_one₀ hxv hvx (by omega : N-1 < i))
  rw [hmax, ht (N-1) (by omega), if_neg (by omega : ¬ N-1+1 < N), one_mul]

section Extension
variable (F : Type*) [Field F] [CharZero F]
variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L]
  [Algebra F[X] B] [Module.IsTorsionFree F[X] B]
  [Algebra B L] [IsFractionRing B L] [Algebra F[X] L] [IsScalarTower F[X] B L]

omit [CharZero F] in
/-- Every nonzero constant remains a valuation unit above a finite
parameter prime. -/
theorem generic_node_constant_valuation (j : ℕ)
    (w : HeightOneSpectrum B) [w.asIdeal.LiesOver (parameterNodePrime F j).asIdeal]
    {c : F} (hc : c ≠ 0) :
    w.valuation L (algebraMap F[X] L (C c)) = 1 := by
  have h := HeightOneSpectrum.intValuation_liesOver
    (parameterNodePrime F j) w (C c)
  rw [parameterNodePrime_constant F j hc, one_pow] at h
  rw [IsScalarTower.algebraMap_apply F[X] B L,
    HeightOneSpectrum.valuation_of_algebraMap, ← h]

/-- Exact derivative value at every generic root in the zero packet. -/
theorem generic_node_derivative_valuation {n j : ℕ} (hj : j < n)
    (w : HeightOneSpectrum B) [w.asIdeal.LiesOver (parameterNodePrime F j).asIdeal]
    {x : L} (hx : (H n (algebraMap F[X] L X)).IsRoot x)
    (hvx : w.valuation L x < 1) :
    w.valuation L ((H n (algebraMap F[X] L X)).derivative.eval x) =
      w.valuation L x ^ (n-j-1) := by
  apply valuation_derivative_eval_of_two_levels (w.valuation L)
    (by simp) (by omega) (Nat.sub_le n j) WithZero.exp_pos
    (generic_node_coefficient_valuation F hj w) ?_ hx hvx
  intro i hi _
  simpa using generic_node_constant_valuation F j w
    (show (i : F) ≠ 0 by exact_mod_cast hi.ne')

end Extension
end Laguerre.Newton
