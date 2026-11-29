import Laguerre.Trimmed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Coprime.Basic

/-!
# Exact node reductions and valuations of trimmed exponential polynomials

If `p` divides `u+N`, reduction of the actual monic integer polynomial
`E n u` is `X^N` times the zero-parameter polynomial of degree `n-N`.
For a prime `p>n`, that residual polynomial is separable and has nonzero
constant term. The coefficient products also give the exact integer
coefficient valuations: the valuation of `u+N` below degree `N` and zero
from degree `N` through the leading term.
-/

namespace Laguerre.Trimmed
open Polynomial Finset

@[simp] theorem polynomial_zero (u : ℕ) : polynomial 0 u = 1 := by
  simp [polynomial, coefficient]

/-- Adjoining the last endpoint gives the elementary degree recurrence. -/
theorem polynomial_succ (n u : ℕ) :
    polynomial (n+1) u = X^(n+1) + C (u+n+1 : ℤ) * polynomial n u := by
  ext j
  rw [coeff_polynomial, coeff_add, coeff_X_pow, coeff_C_mul, coeff_polynomial]
  by_cases hj : j ≤ n
  · simp only [if_pos hj, if_pos (show j ≤ n+1 by omega),
      if_neg (show j ≠ n+1 by omega), zero_add]
    simp only [coefficient]
    rw [Finset.prod_Ioc_succ_top hj]
    push_cast
    ring
  · by_cases he : j = n+1
    · subst j
      simp [coefficient]
    · simp [hj, he, show ¬j ≤ n+1 by omega]

/-- The exact node factorization holds over any commutative ring in
which the natural integer `u+N` becomes zero. -/
theorem map_polynomial_at_node {R : Type*} [CommRing R]
    (N k u : ℕ) (hnode : ((u+N : ℕ) : R) = 0) :
    (polynomial (N+k) u).map (Int.castRingHom R) =
      X^N * (polynomial k 0).map (Int.castRingHom R) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, polynomial_zero, Polynomial.map_one, mul_one]
    cases N with
    | zero => simp
    | succ N =>
      rw [polynomial_succ, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C]
      have hc : Int.castRingHom R ((u : ℤ)+N+1) = 0 := by
        simpa only [Nat.cast_add, Nat.cast_one, map_add,
          map_natCast, map_one, add_assoc] using hnode
      rw [hc, C_0, zero_mul, add_zero]
  | succ k ih =>
    have hc : Int.castRingHom R ((u : ℤ)+((N+k : ℕ) : ℤ)+1) = (k+1 : R) := by
      simp only [Nat.cast_add] at hnode
      simp only [map_add, map_natCast, map_one, Nat.cast_add]
      linear_combination hnode
    rw [show N+(k+1) = (N+k)+1 by omega, polynomial_succ,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, hc, ih,
      polynomial_succ, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C]
    simp only [map_add, map_natCast, map_one]
    rw [show N+k+1 = N+(k+1) by omega, pow_add]
    ring

/-- Reduction modulo a divisor of an integral node separates the
zero-root factor from the actual residual polynomial. -/
theorem node_reduction (n u N p : ℕ) (hN : N ≤ n) (hnode : p ∣ u+N) :
    (polynomial n u).map (Int.castRingHom (ZMod p)) =
      X^N * (polynomial (n-N) 0).map (Int.castRingHom (ZMod p)) := by
  have hz : ((u+N : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hnode
  simpa only [Nat.add_sub_of_le hN] using
    map_polynomial_at_node (R := ZMod p) N (n-N) u hz

private theorem coefficient_step {n j : ℕ} (hj : j < n) :
    (j+1)*coefficient n 0 (j+1) = coefficient n 0 j := by
  simpa only [coefficient, Nat.Ioc_succ_singleton, prod_singleton, zero_add] using
    (Finset.prod_Ioc_consecutive (fun r : ℕ => r)
      (show j ≤ j+1 by omega) (show j+1 ≤ n by omega))

/-- The residual exponential polynomial satisfies `R-R'=X^n`
integrally, so the identity survives every reduction. -/
theorem zero_parameter_sub_derivative (n : ℕ) :
    polynomial n 0 - (polynomial n 0).derivative = X^n := by
  ext j
  rw [coeff_sub, coeff_derivative, coeff_polynomial, coeff_polynomial, coeff_X_pow]
  by_cases hj : j < n
  · simp only [if_pos (show j ≤ n by omega), if_pos (show j+1 ≤ n by omega),
      if_neg (show j ≠ n by omega)]
    have hh := congrArg (fun z : ℕ => (z : ℤ)) (coefficient_step hj)
    push_cast at hh
    nlinarith only [hh]
  · by_cases he : j = n
    · subst j
      simp [coefficient]
    · simp [show ¬j ≤ n by omega, show ¬j+1 ≤ n by omega, he]

/-- The residual constant coefficient is the factorial of its degree. -/
theorem zero_parameter_constant (n : ℕ) :
    (polynomial n 0).coeff 0 = (n.factorial : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polynomial_succ, coeff_add, coeff_X_pow, coeff_C_mul, ih]
    simp [Nat.factorial_succ, Nat.cast_mul]

/-- Over a field where its factorial is nonzero, the residual is
coprime to `X`. -/
theorem zero_parameter_reduction_coprime_X {K : Type*} [Field K]
    (n : ℕ) (hn : (n.factorial : K) ≠ 0) :
    IsCoprime X ((polynomial n 0).map (Int.castRingHom K)) := by
  apply (Polynomial.irreducible_X.isCoprime_or_dvd _).resolve_right
  rw [X_dvd_iff, coeff_map, zero_parameter_constant]
  simpa using hn

/-- The zero-parameter residual is separable whenever its degree
factorial stays nonzero in the coefficient field. -/
theorem zero_parameter_reduction_separable {K : Type*} [Field K]
    (n : ℕ) (hn : (n.factorial : K) ≠ 0) :
    ((polynomial n 0).map (Int.castRingHom K)).Separable := by
  let R := (polynomial n 0).map (Int.castRingHom K)
  have hid : R-R.derivative = X^n := by
    have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom K))
      (zero_parameter_sub_derivative n)
    simpa only [R, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, derivative_map] using h
  have hcop : IsCoprime R (X^n) :=
    (zero_parameter_reduction_coprime_X n hn).symm.pow_right
  rw [← hid] at hcop
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨a+b, -b, ?_⟩
  linear_combination hab

/-- The exact node reduction has a separable residual coprime to its
zero-root factor, at every prime strictly above the original degree. -/
theorem node_reduction_separable_residual (n u N p : ℕ)
    (hp : p.Prime) (hnp : n < p) (hN : N ≤ n) (hnode : p ∣ u+N) :
    let R := (polynomial (n-N) 0).map (Int.castRingHom (ZMod p))
    (polynomial n u).map (Int.castRingHom (ZMod p)) = X^N*R ∧
      R.Separable ∧ IsCoprime (X^N) R ∧
      R.natDegree = n-N ∧ R.coeff 0 = ((n-N).factorial : ZMod p) ∧
      R.coeff 0 ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  dsimp only
  have hfact : ((n-N).factorial : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hle := hp.dvd_factorial.mp hdiv
    omega
  have hconst : ((polynomial (n-N) 0).map (Int.castRingHom (ZMod p))).coeff 0 =
      ((n-N).factorial : ZMod p) := by
    rw [coeff_map, zero_parameter_constant]
    simp
  refine ⟨node_reduction n u N p hN hnode, ?_, ?_, ?_, hconst, ?_⟩
  · exact zero_parameter_reduction_separable (K := ZMod p) (n-N) hfact
  · exact (zero_parameter_reduction_coprime_X (K := ZMod p) (n-N) hfact).pow_left (m := N)
  · rw [(monic_polynomial (n-N) 0).natDegree_map, natDegree_polynomial]
  · rw [hconst]
    exact hfact

/-- Every coefficient product is strictly positive, including empty products. -/
theorem coefficient_pos (n u j : ℕ) : 0 < coefficient n u j := by
  apply Finset.prod_pos
  intro r hr
  have hr' := (Finset.mem_Ioc.mp hr).1
  omega

private theorem not_dvd_other_node {n u N p r : ℕ}
    (hnp : n < p) (hN : N ≤ n) (hnode : p ∣ u+N)
    (hr : r ≤ n) (hne : r ≠ N) : ¬p ∣ u+r := by
  intro hd
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hv : p ∣ N-r := by
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hnode hd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hv
    omega
  · have hv : p ∣ r-N := by
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hd hnode
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hv
    omega

/-- At a prime greater than the degree, exactly one factor in the
coefficient interval can contribute to the valuation. -/
theorem coefficient_padicValNat (n u N p j : ℕ)
    (hp : p.Prime) (hnp : n < p) (hN : N ≤ n) (hnode : p ∣ u+N) :
    padicValNat p (coefficient n u j) =
      if j < N then padicValNat p (u+N) else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hj : j < N
  · rw [if_pos hj]
    let T := ∏ r ∈ (Finset.Ioc j n).erase N, (u+r)
    have ht : ¬p ∣ T := by
      apply hp.prime.not_dvd_finsetProd
      intro r hr
      have hr' := Finset.mem_erase.mp hr
      exact not_dvd_other_node hnp hN hnode
        (Finset.mem_Ioc.mp hr'.2).2 hr'.1
    have ht0 : T ≠ 0 := by
      intro hz
      rw [hz] at ht
      exact ht (dvd_zero p)
    have hfactor : coefficient n u j = (u+N)*T :=
      (Finset.mul_prod_erase _ _ (Finset.mem_Ioc.mpr ⟨hj, hN⟩)).symm
    rw [hfactor, padicValNat.mul (by omega) ht0,
      padicValNat.eq_zero_of_not_dvd ht, add_zero]
  · rw [if_neg hj]
    apply padicValNat.eq_zero_of_not_dvd
    apply hp.prime.not_dvd_finsetProd
    intro r hr
    have hr' := Finset.mem_Ioc.mp hr
    exact not_dvd_other_node hnp hN hnode hr'.2 (by omega)

/-- The actual integer coefficients have constant valuation below the
node and valuation zero at and above it, up to the degree. -/
theorem node_coefficient_valuation (n u N p j : ℕ)
    (hp : p.Prime) (hnp : n < p) (hN : N ≤ n)
    (hnode : p ∣ u+N) (hj : j ≤ n) :
    padicValInt p ((polynomial n u).coeff j) =
      if j < N then padicValNat p (u+N) else 0 := by
  rw [coeff_polynomial, if_pos hj, padicValInt.of_nat]
  exact coefficient_padicValNat n u N p j hp hnp hN hnode

/-- A positive node gives positive height and nonzero coefficients,
together with their exact two-level valuation data. -/
theorem node_coefficient_data (n u N p : ℕ)
    (hp : p.Prime) (hnp : n < p) (hN0 : 0 < N)
    (hN : N ≤ n) (hnode : p ∣ u+N) :
    0 < padicValNat p (u+N) ∧
      ∀ j ≤ n, 0 < (polynomial n u).coeff j ∧
        padicValInt p ((polynomial n u).coeff j) =
          if j < N then padicValNat p (u+N) else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨one_le_padicValNat_of_dvd (by omega) hnode, ?_⟩
  intro j hj
  refine ⟨?_, node_coefficient_valuation n u N p j hp hnp hN hnode hj⟩
  rw [coeff_polynomial, if_pos hj]
  exact_mod_cast coefficient_pos n u j

end Laguerre.Trimmed
