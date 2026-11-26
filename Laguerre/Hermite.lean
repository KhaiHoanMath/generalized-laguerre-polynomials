import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The limiting Hermite polynomial

This is the normalization with generating function `exp(Tw + w²/2)`.
We prove the differential equation, integrality of the normalized derivatives
at a root, simplicity, and the radius and spacing estimates used in the
construction of holomorphic branches at infinity.
-/

namespace Laguerre.Hermite
open Polynomial

/-- The monic Hermite polynomials defined by the generating series
`exp(Tw + w²/2)`. The plus sign gives the normalization used at infinity. -/
noncomputable def hermite : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => X * hermite n + derivative (hermite n)

@[simp] theorem hermite_zero : hermite 0 = 1 := rfl

theorem hermite_succ (n : ℕ) : hermite (n + 1) = X * hermite n + derivative (hermite n) := rfl

/-- The Appell lowering identity. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = (n + 1 : ℕ) * hermite n := by
  induction n with
  | zero => simp [hermite]
  | succ n ih =>
    rw [hermite_succ (n+1), Polynomial.derivative_add, Polynomial.derivative_mul, ih,
      Polynomial.derivative_natCast_mul, Polynomial.derivative_X, one_mul]
    rw [hermite_succ n]
    push_cast
    ring

/-- The Hermite differential equation as an identity of integral polynomials. -/
theorem hermite_differential_equation (n : ℕ) :
    derivative (derivative (hermite n)) = (n : Polynomial ℤ) * hermite n - X * derivative (hermite n) := by
  have h := derivative_hermite_succ n
  rw [hermite_succ, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
    one_mul] at h
  push_cast at h
  linear_combination h

/-- Differentiating the Hermite differential equation gives a recurrence valid
also beyond the degree. The subtraction is in ℤ. -/
theorem hermite_derivative_recurrence (n k : ℕ) :
    derivative^[k + 2] (hermite n) =
      -X * derivative^[k + 1] (hermite n) +
        ((n : Polynomial ℤ) - (k : Polynomial ℤ)) * derivative^[k] (hermite n) := by
  induction k with
  | zero =>
    simpa [sub_eq_add_neg, mul_comm, add_comm] using hermite_differential_equation n
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply']
    conv_lhs => rw [ih]
    rw [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
      map_neg, Polynomial.derivative_X, map_sub, Polynomial.derivative_natCast,
      Polynomial.derivative_natCast]
    simp only [sub_zero, neg_one_mul, zero_mul, zero_add]
    simp only [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
    ring

/-- Integral representatives for the normalized derivatives at a Hermite root. -/
noncomputable def derivativeQuotient (n : ℕ) : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => -X * derivativeQuotient n (k + 1) +
      ((n : Polynomial ℤ) - (k : Polynomial ℤ)) * derivativeQuotient n k

/-- Evaluation at a root turns every derivative into the first derivative
times a polynomial with integral coefficients. The identity holds over any
commutative ring. -/
theorem aeval_iterate_derivative_hermite {A : Type*} [CommRing A] {z : A} {n : ℕ}
    (hz : aeval z (hermite n) = 0) (k : ℕ) :
    aeval z (derivative^[k] (hermite n)) =
      aeval z (derivative (hermite n)) * aeval z (derivativeQuotient n k) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [derivativeQuotient] using hz
  | one => simp [derivativeQuotient]
  | more k hk hk1 =>
    rw [hermite_derivative_recurrence]
    change _ = _ * (aeval z (-X * derivativeQuotient n (k+1) +
      ((n : Polynomial ℤ) - (k : Polynomial ℤ)) * derivativeQuotient n k))
    simp only [map_add, map_mul, map_neg, map_sub, hk, hk1]
    ring

theorem top_derivative_hermite (n : ℕ) :
    derivative^[n] (hermite n) = (n.factorial : Polynomial ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, derivative_hermite_succ, Polynomial.iterate_derivative_natCast_mul,
      ih, Nat.factorial_succ, Nat.cast_mul]

/-- At a root in a characteristic-zero commutative ring the first derivative is nonzero. -/
theorem derivative_hermite_ne_zero_of_aeval_eq_zero {A : Type*} [CommRing A] [CharZero A]
    {z : A} {n : ℕ} (hz : aeval z (hermite n) = 0) :
    aeval z (derivative (hermite n)) ≠ 0 := by
  intro he
  have h := aeval_iterate_derivative_hermite hz n
  rw [top_derivative_hermite, map_natCast, he, zero_mul] at h
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) h

open ComplexConjugate

/-- Evaluation in ℂ of the integral Hermite polynomial. -/
noncomputable def hermiteValue (z : ℂ) (n : ℕ) : ℂ := aeval z (hermite n)

@[simp] theorem hermiteValue_zero (z : ℂ) : hermiteValue z 0 = 1 := by simp [hermiteValue]
@[simp] theorem hermiteValue_one (z : ℂ) : hermiteValue z 1 = z := by simp [hermiteValue, hermite]

theorem hermiteValue_add_two (z : ℂ) (n : ℕ) :
    hermiteValue z (n + 2) = z * hermiteValue z (n + 1) + (n + 1) * hermiteValue z n := by
  change aeval z (hermite ((n+1)+1)) = _
  rw [hermite_succ, derivative_hermite_succ]
  simp [hermiteValue]

/-- The positive expression obtained by summing the squared entries of the
Hermite eigenvector, with factorial weights. -/
private noncomputable def hermiteWeight (z : ℂ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => Complex.normSq (hermiteValue z (k+1)) + (k+1) * hermiteWeight z k

private theorem hermiteWeight_pos (z : ℂ) (k : ℕ) : 0 < hermiteWeight z k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    change 0 < Complex.normSq _ + ((k : ℝ)+1) * hermiteWeight z k
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mul_pos (by positivity) ih)

private theorem hermite_real_identity (z : ℂ) (k : ℕ) :
    ((hermiteValue z (k+1)) * conj (hermiteValue z k)).re = z.re * hermiteWeight z k := by
  induction k with
  | zero => simp [hermiteWeight]
  | succ k ih =>
    rw [hermiteValue_add_two, add_mul, mul_assoc, Complex.mul_conj, mul_assoc, Complex.add_re]
    have symmRe (x y : ℂ) : (x * conj y).re = (y * conj x).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have h (x : ℂ) : (((k : ℂ)+1)*x).re = ((k : ℝ)+1)*x.re := by
      simp [Complex.mul_re]
    rw [h, symmRe (hermiteValue z k), ih]
    simp [hermiteWeight, Complex.mul_re, mul_add, mul_left_comm]

/-- The limiting Hermite roots lie on the imaginary axis. -/
theorem re_eq_zero_of_hermite_root {z : ℂ} {n : ℕ} (hz : hermiteValue z n = 0) : z.re = 0 := by
  cases n with
  | zero => simp at hz
  | succ k =>
    have h := hermite_real_identity z k
    rw [hz, zero_mul, Complex.zero_re] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hermiteWeight_pos z k).ne'

/-- Outside the disk of radius `2√n`, each step of the Hermite recurrence
increases the modulus by at least the factor `‖z‖/2`. -/
private theorem hermite_growth {z : ℂ} {n : ℕ} (hz : 2 * Real.sqrt n < ‖z‖)
    {k : ℕ} (hk : k < n) :
    0 < ‖hermiteValue z k‖ ∧
    ‖z‖ / 2 * ‖hermiteValue z k‖ ≤ ‖hermiteValue z (k+1)‖ := by
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hz
  have hzsq : 4 * (n : ℝ) < ‖z‖ ^ 2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), sq_nonneg (2 * Real.sqrt n - ‖z‖),
      mul_pos (sub_pos.mpr hz) (show 0 < ‖z‖ + 2 * Real.sqrt n by positivity)]
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hprev, hratio⟩ := ih (by omega)
    have hcur := lt_of_lt_of_le (mul_pos (by positivity : 0 < ‖z‖ / 2) hprev) hratio
    refine ⟨hcur, ?_⟩
    have hfrac : (k+1 : ℝ) * ‖hermiteValue z k‖ ≤ ‖z‖ / 2 * ‖hermiteValue z (k+1)‖ := by
      have hk' : ((k : ℝ)+1) ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
      calc
        _ ≤ (‖z‖ / 2) ^ 2 * ‖hermiteValue z k‖ :=
          mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
        _ ≤ _ := by
          rw [pow_two, mul_assoc]
          exact mul_le_mul_of_nonneg_left hratio (by positivity)
    have ht := norm_sub_le (hermiteValue z (k + 2)) (((k : ℂ)+1) * hermiteValue z k)
    rw [hermiteValue_add_two, add_sub_cancel_right, norm_mul, norm_mul] at ht
    have hkNorm : ‖(k : ℂ)+1‖ = (k : ℝ)+1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    rw [hkNorm] at ht
    rw [hermiteValue_add_two]
    linarith

/-- Every root of the limiting polynomial has modulus at most `2√n`. -/
theorem norm_le_of_hermite_root {z : ℂ} {n : ℕ} (hz : hermiteValue z n = 0) :
    ‖z‖ ≤ 2 * Real.sqrt n := by
  by_contra! h
  cases n with
  | zero => simp at hz
  | succ k =>
    obtain ⟨hprev, hratio⟩ := hermite_growth h (Nat.lt_succ_self k)
    rw [hz, norm_zero] at hratio
    have hzpos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) h
    exact (not_lt_of_ge hratio) (mul_pos (by positivity) hprev)

open Finset
open scoped BigOperators

/-- The degree used in the finite Taylor sums. -/
theorem hermite_monic_and_degree (n : ℕ) : (hermite n).Monic ∧ (hermite n).natDegree = n := by
  induction n with
  | zero => simp [Polynomial.monic_one]
  | succ n ih =>
    have h₁ := Polynomial.degree_derivative_lt ih.1.ne_zero
    have h₂ : (hermite n).degree < (X * hermite n).degree := by
      rw [Polynomial.degree_eq_natDegree ih.1.ne_zero,
        Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero ih.1.ne_zero),
        Polynomial.natDegree_X_mul ih.1.ne_zero]
      norm_cast
      omega
    rw [hermite_succ]
    exact ⟨(Polynomial.monic_X.mul ih.1).add_of_left (h₁.trans h₂),
      by rw [Polynomial.natDegree_add_eq_left_of_degree_lt (h₁.trans h₂),
        Polynomial.natDegree_X_mul ih.1.ne_zero, ih.2]⟩

private theorem derivativeQuotient_norm {n : ℕ} {z : ℂ} (hz : hermiteValue z n = 0) (k : ℕ)
    (hk : k + 1 ≤ n) :
    ‖aeval z (derivativeQuotient n (k+1))‖ ≤ (3 * Real.sqrt n)^k := by
  have hzn := norm_le_of_hermite_root hz
  induction k using Nat.twoStepInduction with
  | zero => simp [derivativeQuotient]
  | one =>
    simp [derivativeQuotient]
    linarith [Real.sqrt_nonneg n]
  | more k hk₀ hk₁ =>
    have hu := hk₀ (by omega)
    have hv := hk₁ (by omega)
    have hn' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
    have hc : ‖(n : ℂ) - ↑(k+1 : ℕ)‖ = (n : ℝ) - ((k : ℝ)+1) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, Nat.cast_succ, abs_of_nonneg (sub_nonneg.mpr hn')]
    change ‖aeval z (-X * derivativeQuotient n (k+2) +
      ((n : Polynomial ℤ) - ((k+1 : ℕ) : Polynomial ℤ)) * derivativeQuotient n (k+1))‖ ≤ _
    rw [map_add, map_mul, map_mul, map_neg, aeval_X, map_sub, map_natCast, map_natCast]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, hc]
    calc
      _ ≤ (2 * Real.sqrt n) * (3 * Real.sqrt n) ^ (k+1) +
          n * (3 * Real.sqrt n)^k :=
        add_le_add (mul_le_mul hzn hv (norm_nonneg _) (by positivity))
          (mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k]) hu (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
        have bound : 2 * Real.sqrt n * (3 * Real.sqrt n) + n ≤ (3 * Real.sqrt n)^2 := by
          nlinarith
        have := mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (3 * Real.sqrt n)^k)
        rw [pow_add (3 * Real.sqrt n) k 2, pow_succ (3 * Real.sqrt n) k]
        calc
          _ = (2 * Real.sqrt n * (3 * Real.sqrt n) + n) * (3 * Real.sqrt n) ^ k := by ring
          _ ≤ (3 * Real.sqrt n) ^ 2 * (3 * Real.sqrt n) ^ k := this
          _ = _ := by ring

private theorem half_geometric_lt_one (m : ℕ) :
    ∑ k ∈ range m, (1 / 2 : ℝ)^(k+1) < 1 := by
  have s : ∑ k ∈ range m, (1 / 2 : ℝ)^(k+1) + (1/2)^m = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, pow_succ (1/2 : ℝ) m]; linarith
  linarith [show 0 < (1/2 : ℝ)^m by positivity]

/-- A finite Taylor estimate for a polynomial with a simple zero at the origin. -/
theorem eval_ne_zero_of_coeff_bound {P : Polynomial ℂ} (h₀ : P.coeff 0 = 0)
    (h₁ : P.coeff 1 ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ k, ‖P.coeff (k+2)‖ ≤ ‖P.coeff 1‖ * A^(k+1))
    {z : ℂ} (hz : z ≠ 0) (hsmall : A * ‖z‖ ≤ 1/2) : P.eval z ≠ 0 := by
  intro he
  rw [P.eval_eq_sum_range' (n := P.natDegree + 2) (by omega) z,
    sum_range_succ', sum_range_succ', pow_zero, pow_one, h₀, zero_mul, add_zero] at he
  have he' : (∑ k ∈ range P.natDegree, P.coeff (k + 2) * z^(k+2)) = -(P.coeff 1 * z) :=
    eq_neg_of_add_eq_zero_left he
  have hsum := norm_sum_le (range P.natDegree) (fun k => P.coeff (k+2) * z^(k+2))
  rw [he', norm_neg, norm_mul] at hsum
  have term (k : ℕ) :
      ‖P.coeff (k+2) * z^(k+2)‖ ≤ (‖P.coeff 1‖ * ‖z‖) * (1/2 : ℝ)^(k+1) := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖P.coeff 1‖ * A^(k+1) * ‖z‖^(k+2) :=
        mul_le_mul_of_nonneg_right (hc k) (by positivity)
      _ = (‖P.coeff 1‖ * ‖z‖) * (A * ‖z‖)^(k+1) := by rw [mul_pow, pow_succ ‖z‖ (k+1)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsmall _) (by positivity)
  have htotal := hsum.trans (Finset.sum_le_sum (s := range P.natDegree) (fun k _ => term k))
  rw [← Finset.mul_sum] at htotal
  have hpos : 0 < ‖P.coeff 1‖ * ‖z‖ := mul_pos (norm_pos_iff.mpr h₁) (norm_pos_iff.mpr hz)
  exact (not_lt_of_ge htotal) (by
    simpa only [mul_one] using (mul_lt_mul_of_pos_left (half_geometric_lt_one P.natDegree) hpos))


/-- Distinct Hermite roots are separated by strictly more than `1/(6√n)`. -/
theorem hermite_root_spacing {n : ℕ} (hn : 0 < n) {z w : ℂ}
    (hz : hermiteValue z n = 0) (hw : hermiteValue w n = 0) (hzw : z ≠ w) :
    1/(6 * Real.sqrt n) < ‖w - z‖ := by
  let p : Polynomial ℂ := (hermite n).map (algebraMap ℤ ℂ)
  let q := taylor z p
  have hp : p.natDegree = n := by
    rw [show p = (hermite n).map (algebraMap ℤ ℂ) from rfl,
      (hermite_monic_and_degree n).1.natDegree_map, (hermite_monic_and_degree n).2]
  have heval (x : ℂ) : p.eval x = hermiteValue x n := Polynomial.eval_map_algebraMap _ _
  have hzero : q.coeff 0 = 0 := by simpa [q, heval] using hz
  have hone : q.coeff 1 = aeval z (derivative (hermite n)) := by
    change ((taylor z p).coeff 1) = _
    rw [Polynomial.taylor_coeff_one, show p = (hermite n).map (algebraMap ℤ ℂ) from rfl,
      Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
  have hsimple : q.coeff 1 ≠ 0 := hone ▸ derivative_hermite_ne_zero_of_aeval_eq_zero hz
  have hc (k : ℕ) : ‖q.coeff (k+2)‖ ≤ ‖q.coeff 1‖ * (3 * Real.sqrt n) ^ (k+1) := by
    by_cases hkn : k + 2 ≤ n
    · have hscaled : ((k+2).factorial : ℂ) * q.coeff (k+2) =
          (q.coeff 1) * aeval z (derivativeQuotient n (k+2)) := by
        calc
          _ = (derivative^[k+2] p).eval z := by
            rw [← Polynomial.factorial_smul_hasseDeriv]
            simp [q, Polynomial.taylor_coeff, nsmul_eq_mul]
          _ = _ := by
            rw [hone, ← aeval_iterate_derivative_hermite hz (k+2)]
            simp only [p, Polynomial.iterate_derivative_map, Polynomial.eval_map_algebraMap]
      have hnorm := congrArg norm hscaled
      simp only [norm_mul, Complex.norm_natCast] at hnorm
      have honeF : 1 ≤ ((k+2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (k+2)
      calc
        _ ≤ ((k+2).factorial : ℝ) * ‖q.coeff (k+2)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) honeF
        _ = _ := hnorm
        _ ≤ _ := mul_le_mul_of_nonneg_left (derivativeQuotient_norm hz (k+1) hkn) (norm_nonneg _)
    · have hdeg : q.natDegree = n := by simp [q, hp]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k+2), norm_zero]
      positivity
  by_contra! hlen
  have hrad : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsmall : (3 * Real.sqrt n) * ‖w-z‖ ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 6 * Real.sqrt n)).mp hlen
    linarith
  have hne := eval_ne_zero_of_coeff_bound hzero hsimple (by positivity) hc
    (sub_ne_zero.mpr hzw.symm) hsmall
  apply hne
  simpa [q, Polynomial.taylor_eval, heval] using hw

end Laguerre.Hermite

namespace Laguerre.Hermite

/-- Negation exchanges opposite Hermite branches. -/
theorem hermiteValue_neg (z : ℂ) (n : ℕ) :
    hermiteValue (-z) n = (-1)^n * hermiteValue z n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k hk hk₁ =>
    rw [hermiteValue_add_two, hermiteValue_add_two, hk, hk₁, pow_succ, pow_succ]
    ring

/-- In even degree, the origin is not a Hermite root. -/
theorem hermiteValue_zero_even_ne (b : ℕ) : hermiteValue 0 (2*b) ≠ 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, hermiteValue_add_two, zero_mul, zero_add]
    exact mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero (2*b))) ih

/-- A positive imaginary node has distance greater than `1/(12√n)` from the origin. -/
theorem lower_bound_positive_node {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u)
    (hroot : hermiteValue ((u : ℂ) * Complex.I) n = 0) :
    1 / (12 * Real.sqrt n) < u := by
  let z : ℂ := (u : ℂ) * Complex.I
  have hz : hermiteValue z n = 0 := hroot
  have hnz : hermiteValue (-z) n = 0 := by rw [hermiteValue_neg, hz, mul_zero]
  have hzi : z ≠ 0 := mul_ne_zero (by exact_mod_cast hu.ne') Complex.I_ne_zero
  have hdiff : -z ≠ z := by
    intro h
    apply hzi
    linear_combination -(h)/2
  have h := hermite_root_spacing hn hnz hz hdiff
  rw [sub_neg_eq_add, ← two_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, show ‖z‖ = u by
    simp [z, Real.norm_eq_abs, abs_of_pos hu]] at h
  have hn' : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  apply (div_lt_iff₀ (by positivity)).mpr
  have h' := (div_lt_iff₀ (by positivity : 0 < 6 * Real.sqrt n)).mp h
  linarith

/-- Distinct positive imaginary nodes have squares separated by more than `1/(36n)`. -/
theorem lower_bound_squared_node_distance {n : ℕ} (hn : 0 < n) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)
    (hru : hermiteValue ((u : ℂ) * Complex.I) n = 0)
    (hrv : hermiteValue ((v : ℂ) * Complex.I) n = 0) :
    1 / (36 * (n : ℝ)) < |u^2 - v^2| := by
  have hn' : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hh := hermite_root_spacing hn hrv hru (fun h => huv (by
    exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero h).symm))
  rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hh
  have hsu := lower_bound_positive_node hn hu hru
  have hsv := lower_bound_positive_node hn hv hrv
  have hs : 1/(6*Real.sqrt n) < u+v := by
    have hu' := (div_lt_iff₀ (by positivity : 0 < 12*Real.sqrt n)).mp hsu
    have hv' := (div_lt_iff₀ (by positivity : 0 < 12*Real.sqrt n)).mp hsv
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos hu hv)]
  calc
    1 / (36 * (n : ℝ)) = (1 / (6 * Real.sqrt n)) * (1 / (6 * Real.sqrt n)) := by
      rw [div_mul_div_comm, one_mul]
      congr 1
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
    _ < _ := mul_lt_mul'' hs hh (by positivity) (by positivity)

end Laguerre.Hermite
