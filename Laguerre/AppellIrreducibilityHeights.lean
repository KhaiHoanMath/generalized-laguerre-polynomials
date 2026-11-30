import Laguerre.AppellIrreducibilityFibers
import Laguerre.AppellConvolutionStrip
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomial height bounds for the Appell fiber values

For each of the four fibers, the annihilator value is a fixed integral
polynomial in the degree, scale, centered trace, and factor degree.
This observation gives one polynomial height bound for all four values,
without enumerating the roots of the degree-six residual.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Finset

/-- A fixed integral polynomial has a uniform power bound on every box. -/
theorem integerMvPolynomial_growth_bound {ι : Type*} (P : MvPolynomial ι ℤ) :
    ∃ C : ℤ, 0 < C ∧ ∃ K : ℕ, ∀ x : ℤ, 1 ≤ x → ∀ v : ι → ℤ,
      (∀ i, |v i| ≤ x) → |MvPolynomial.eval v P| ≤ C*x^K := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|a|+1, by linarith [abs_nonneg a], 0, ?_⟩
    intro x hx v hv
    simp
  | add p q hp hq =>
    obtain ⟨C, hC, K, hp⟩ := hp
    obtain ⟨D, hD, L, hq⟩ := hq
    refine ⟨C+D, by omega, K+L, ?_⟩
    intro x hx v hv
    calc
      |MvPolynomial.eval v (p+q)| ≤ |MvPolynomial.eval v p|+|MvPolynomial.eval v q| := by
        rw [map_add]
        exact abs_add_le _ _
      _ ≤ C*x^K+D*x^L := add_le_add (hp x hx v hv) (hq x hx v hv)
      _ ≤ C*x^(K+L)+D*x^(K+L) := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) hC.le)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) hD.le)
      _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨C, hC, K, hp⟩ := hp
    refine ⟨C, hC, K+1, ?_⟩
    intro x hx v hv
    rw [map_mul, MvPolynomial.eval_X, abs_mul]
    calc
      _ ≤ (C*x^K)*x := mul_le_mul (hp x hx v hv) (hv i) (abs_nonneg _)
        (mul_nonneg hC.le (pow_nonneg (by omega) _))
      _ = _ := by rw [pow_succ]; ring

private def finiteFiberPolynomial (m : ℕ) : MvPolynomial (Fin 4) ℤ :=
  finiteFiberValue (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3) m

private theorem finiteFiberPolynomial_eval (m : ℕ) (N c z d : ℤ) :
    MvPolynomial.eval ![N,c,z,d] (finiteFiberPolynomial m) = finiteFiberValue N c z d m := by
  simpa [finiteFiberPolynomial] using
    map_finiteFiberValue (MvPolynomial.eval ![N,c,z,d])
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) m

/-- One eventual power of the degree bounds every fiber value whenever
the three other integral variables are bounded by the fourth power. -/
theorem finiteFiberValue_polynomial_bound :
    ∃ K N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ c z d : ℤ,
      |c| ≤ (n : ℤ)^4 → |z| ≤ (n : ℤ)^4 → |d| ≤ (n : ℤ)^4 →
      ∀ m : ℕ, m ≤ 3 → |finiteFiberValue (n : ℤ) c z d m| ≤ (n : ℤ)^K := by
  choose C hC K hK using fun i : Fin 4 => integerMvPolynomial_growth_bound (finiteFiberPolynomial i)
  let E := ∑ i, K i
  let D := ∑ i, C i
  refine ⟨4*E+1, max 2 D.natAbs, le_max_left _ _, ?_⟩
  intro n hn c z d hc hz hd m hm
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℤ) ≤ n := by omega
  have hn4 : (n : ℤ) ≤ (n : ℤ)^4 := by
    simpa using pow_le_pow_right₀ hn1 (show 1 ≤ 4 by omega)
  have hn4pos : (1 : ℤ) ≤ (n : ℤ)^4 := one_le_pow₀ hn1
  let i : Fin 4 := ⟨m, by omega⟩
  have hiC : C i ≤ (n : ℤ) := by
    have hsum : C i ≤ D := single_le_sum (fun j _ => (hC j).le) (mem_univ i)
    have hDn : D.natAbs ≤ n := (le_max_right _ _).trans hn
    exact hsum.trans ((Int.le_natAbs (a := D)).trans (by exact_mod_cast hDn))
  have hiK : K i ≤ E := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
  have hv : ∀ j : Fin 4, |(![(n : ℤ),c,z,d] j)| ≤ (n : ℤ)^4 := by
    intro j
    fin_cases j
    · simpa using hn4
    · simpa using hc
    · simpa using hz
    · simpa using hd
  have h := hK i ((n : ℤ)^4) hn4pos ![(n : ℤ),c,z,d] hv
  rw [finiteFiberPolynomial_eval] at h
  change |finiteFiberValue (n : ℤ) c z d m| ≤ _ at h
  calc
    _ ≤ C i*((n : ℤ)^4)^(K i) := h
    _ ≤ (n : ℤ)*((n : ℤ)^4)^E := mul_le_mul hiC
      (pow_le_pow_right₀ hn4pos hiK) (pow_nonneg (by positivity) _) (by omega)
    _ = _ := by rw [← pow_mul, pow_succ]; ring

/-- The analytic strip gives a fourth-power budget for the integral
centered trace, uniformly for scales between `2` and the degree. -/
theorem familyCenteredTrace_le_fourth_power {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    {c : ℤ} (hc : 2 ≤ c) (hcn : c ≤ n) {f : ℤ[X]} (hf : f.Monic)
    (hdiv : f ∣ family n (s : ℤ) c) (hdeg : f.natDegree ≤ n) :
    |familyCenteredTrace f s c| ≤ (n : ℤ)^4 := by
  let φ := Int.castRingHom ℚ
  have hdivQ : f.map φ ∣ family n (s : ℚ) (c : ℚ) := by
    simpa using map_dvd φ hdiv
  have h := family_centered_factor_trace_rat n hn (s : ℚ) (c : ℚ)
    (by exact_mod_cast hs) (by exact_mod_cast (show 0 < c by omega)) (hf.map φ) hdivQ
  rw [nextCoeff_map_of_monic φ hf, hf.natDegree_map φ] at h
  have hZ : |familyCenteredTrace f s c| ≤ (f.natDegree : ℤ)*(1+c)*((n : ℤ)-1) := by
    dsimp [φ] at h
    unfold familyCenteredTrace
    exact_mod_cast h
  have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hdZ : (f.natDegree : ℤ) ≤ n := by exact_mod_cast hdeg
  calc
    _ ≤ (f.natDegree : ℤ)*(1+c)*((n : ℤ)-1) := hZ
    _ ≤ (n : ℤ)*(1+(n : ℤ))*((n : ℤ)-1) := by
      gcongr
      omega
    _ ≤ (n : ℤ)^4 := by nlinarith [sq_nonneg ((n : ℤ)-1)]

end Laguerre.Appell
