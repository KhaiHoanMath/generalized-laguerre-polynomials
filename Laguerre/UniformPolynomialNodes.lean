import Laguerre.CoprimeNodeModulus
import Laguerre.PolynomialOddNodes
import Laguerre.UniformPolynomialCutoffs

/-!
# Coprime odd nodes with a varying factorial step

The finite cutoff tests permit the modulus `6*a!` to vary with the degree.
One degree threshold works for every exponent with `(6*a!)^4 ≤ log n`;
the exponent and the positive parameter remain inside that threshold.
-/

noncomputable section
namespace Laguerre
open Polynomial Filter Real Asymptotics
open scoped Topology

/-- The step `6*a!` may vary, provided the displayed finite cube tests
hold for the actual progression length `n / (6*a!*c)`. -/
theorem exists_polynomial_odd_node_of_finite_tests
    {n s a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hk1 : 1 ≤ n/((6*a.factorial)*c))
    (h04 : (64000:ℝ) ≤ ((n/((6*a.factorial)*c):ℕ):ℝ)^(2/5:ℝ))
    (h05 : 65536*((6*a.factorial:ℕ):ℝ)^3 <
      ((n/((6*a.factorial)*c):ℕ):ℝ)^(1/2:ℝ))
    (h09 : (2:ℝ) ≤ ((n/((6*a.factorial)*c):ℕ):ℝ)^(9/10:ℝ))
    (hlog : 1000 ≤ Real.log ((n/((6*a.factorial)*c):ℕ):ℝ))
    (hcount : (n.primeCounting:ℝ) ≤ ((n/((6*a.factorial)*c):ℕ):ℝ)/1000)
    (hs : 0 < s) (hstart : (n:ℝ)^(5/2:ℝ) ≤ s)
    (hupper : s+n ≤ n^a) :
    ∃ p j : ℕ, p.Prime ∧ n < p ∧ j < n ∧ p ∣ s+j ∧
      3 ≤ n-j ∧ Odd (n-j) ∧ c*(n-j) ≤ n ∧
      0 < (s+j).factorization p ∧ (s+j).factorization p < a ∧
      Nat.Coprime (n-j) ((s+j).factorization p) := by
  apply exists_coprime_odd_node_of_finite_tests ha hc
    (by have := Nat.factorial_pos a; omega)
    (by exact ⟨3*a.factorial, by ring⟩)
    (fun e he hlt => dvd_mul_of_dvd_right (Nat.dvd_factorial he hlt.le) 6)
    hk1 h04 h05 h09 hlog hcount hs hstart hupper

/-- One degree threshold works for every exponent whose factorial modulus
satisfies the displayed logarithmic bound. The exponent is quantified
inside the eventual assertion. -/
theorem eventually_exists_uniform_polynomial_odd_node (c : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ a s : ℕ, 0 < a →
      ((6*a.factorial:ℕ):ℝ)^4 ≤ Real.log n → 0 < s →
      (n:ℝ)^3/(10*Real.log n) < s → s+n ≤ n^a →
      ∃ p j : ℕ, p.Prime ∧ n < p ∧ j < n ∧ p ∣ s+j ∧
        3 ≤ n-j ∧ Odd (n-j) ∧ c*(n-j) ≤ n ∧
        0 < (s+j).factorization p ∧ (s+j).factorization p < a ∧
        Nat.Coprime (n-j) ((s+j).factorization p) := by
  filter_upwards [eventually_uniform_polynomial_cutoffs c hc,
    eventually_cubic_over_log_ge_six_rpow] with n hcut hgrowth
  intro a s ha hmodulus hs hlarge hupper
  obtain ⟨hk,hlog,h04,h09,h05,hcount⟩ :=
    hcut (6*a.factorial) (by positivity) hmodulus
  have hstart : (n:ℝ)^(5/2:ℝ) ≤ s := by
    have hp := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (5/2:ℝ)
    linarith
  exact exists_polynomial_odd_node_of_finite_tests ha hc hk h04 h05 h09 hlog
    hcount hs hstart hupper

/-- Existential-threshold version, still uniform in the varying exponent. -/
theorem exists_uniform_polynomial_odd_node (c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n s a : ℕ, N ≤ n → 0 < a →
      ((6*a.factorial:ℕ):ℝ)^4 ≤ Real.log n → 0 < s →
      (n:ℝ)^3/(10*Real.log n) < s → s+n ≤ n^a →
      ∃ p j : ℕ, p.Prime ∧ n < p ∧ j < n ∧ p ∣ s+j ∧
        3 ≤ n-j ∧ Odd (n-j) ∧ c*(n-j) ≤ n ∧
        0 < (s+j).factorization p ∧ (s+j).factorization p < a ∧
        Nat.Coprime (n-j) ((s+j).factorization p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (eventually_exists_uniform_polynomial_odd_node c hc)
  exact ⟨N,fun n s a hn ha hmod hs hlarge hupper =>
    hN n hn a s ha hmod hs hlarge hupper⟩


end Laguerre
