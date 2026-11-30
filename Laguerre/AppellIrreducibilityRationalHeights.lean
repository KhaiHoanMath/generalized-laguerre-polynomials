import Laguerre.AppellIrreducibilityRationalFibers
import Laguerre.AppellIrreducibilityHeights

/-!
# Polynomial heights after clearing the parameter denominator

The homogeneous fiber value is a fixed integral polynomial in five
variables.  The base `b*n` bounds all of them, including the centered
trace, uniformly in the numerator of the parameter.
-/

noncomputable section
namespace Laguerre.Appell
open Polynomial Finset

private def scaledFiniteFiberPolynomial (m : ℕ) : MvPolynomial (Fin 5) ℤ :=
  scaledFiniteFiberValue (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) m

private theorem scaledFiniteFiberPolynomial_eval (m : ℕ) (N c z d b : ℤ) :
    MvPolynomial.eval ![N,c,z,d,b] (scaledFiniteFiberPolynomial m) =
      scaledFiniteFiberValue N c z d b m := by
  simpa [scaledFiniteFiberPolynomial] using
    map_scaledFiniteFiberValue (MvPolynomial.eval ![N,c,z,d,b])
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
      (MvPolynomial.X 3) (MvPolynomial.X 4) m

/-- One power bound works for all four homogeneous fiber values. -/
theorem scaledFiniteFiberValue_polynomial_bound :
    ∃ K M : ℕ, 2 ≤ M ∧ ∀ x : ℕ, M ≤ x → ∀ N c z d b : ℤ,
      |N| ≤ (x : ℤ)^4 → |c| ≤ (x : ℤ)^4 → |z| ≤ (x : ℤ)^4 →
      |d| ≤ (x : ℤ)^4 → |b| ≤ (x : ℤ)^4 → ∀ m : ℕ, m ≤ 3 →
      |scaledFiniteFiberValue N c z d b m| ≤ (x : ℤ)^K := by
  choose C hC K hK using fun i : Fin 4 =>
    integerMvPolynomial_growth_bound (scaledFiniteFiberPolynomial i)
  let E := ∑ i, K i
  let D := ∑ i, C i
  refine ⟨4*E+1, max 2 D.natAbs, le_max_left _ _, ?_⟩
  intro x hx N c z d b hN hc hz hd hb m hm
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx1 : (1 : ℤ) ≤ x := by omega
  have hx4 : (1 : ℤ) ≤ (x : ℤ)^4 := one_le_pow₀ hx1
  let i : Fin 4 := ⟨m, by omega⟩
  have hiC : C i ≤ (x : ℤ) := by
    have hsum : C i ≤ D := single_le_sum (fun j _ => (hC j).le) (mem_univ i)
    have hDx : D.natAbs ≤ x := (le_max_right _ _).trans hx
    exact hsum.trans ((Int.le_natAbs (a := D)).trans (by exact_mod_cast hDx))
  have hiK : K i ≤ E := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
  have hv : ∀ j : Fin 5, |(![N,c,z,d,b] j)| ≤ (x : ℤ)^4 := by
    intro j
    fin_cases j <;> simp_all
  have h := hK i ((x : ℤ)^4) hx4 ![N,c,z,d,b] hv
  rw [scaledFiniteFiberPolynomial_eval] at h
  change |scaledFiniteFiberValue N c z d b m| ≤ _ at h
  calc
    _ ≤ C i*((x : ℤ)^4)^(K i) := h
    _ ≤ (x : ℤ)*((x : ℤ)^4)^E := mul_le_mul hiC
      (pow_le_pow_right₀ hx4 hiK) (pow_nonneg (by positivity) _) (by omega)
    _ = _ := by rw [← pow_mul, pow_succ]; ring

/-- The centered integral factor trace lies in the same fourth-power box
as the other variables when the base is `b*n`. -/
theorem scaledFamilyCenteredTrace_le_fourth_power {n a b : ℕ} (hn : 2 ≤ n)
    (ha : 0 < a) (hb : 0 < b) {c : ℤ} (hc : 2 ≤ c) (hcn : c ≤ n)
    {f : ℤ[X]} (hf : f.Monic) (hdiv : f ∣ scaledFamily n (a : ℤ) b c)
    (hdeg : f.natDegree ≤ n) :
    |scaledFamilyCenteredTrace f a c| ≤ ((b*n : ℕ) : ℤ)^4 := by
  have htrace := scaledFamilyCenteredTrace_bound hn ha hb (show 0 < c by omega) hf hdiv
  have hnZ : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hdZ : (f.natDegree : ℤ) ≤ n := by exact_mod_cast hdeg
  have hdegree : (f.natDegree : ℤ)*(1+c)*((n : ℤ)-1) ≤ (n : ℤ)^4 := by
    calc
      _ ≤ (n : ℤ)*(1+(n : ℤ))*((n : ℤ)-1) := by gcongr; omega
      _ ≤ (n : ℤ)^4 := by nlinarith [sq_nonneg ((n : ℤ)-1)]
  have hb4 : (b : ℤ) ≤ (b : ℤ)^4 := by
    simpa using pow_le_pow_right₀ hbZ (show 1 ≤ 4 by omega)
  calc
    _ ≤ (b : ℤ)*((f.natDegree : ℤ)*(1+c)*((n : ℤ)-1)) := by simpa [mul_assoc] using htrace
    _ ≤ (b : ℤ)*(n : ℤ)^4 := mul_le_mul_of_nonneg_left hdegree (by omega)
    _ ≤ (b : ℤ)^4*(n : ℤ)^4 := mul_le_mul_of_nonneg_right hb4 (by positivity)
    _ = _ := by simp [mul_pow]

end Laguerre.Appell
