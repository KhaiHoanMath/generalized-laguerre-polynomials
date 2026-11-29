import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform root separation for growing integral scales

An integral polynomial in two variables has uniformly bounded specialized
coefficients of the form C*c^K. A nonzero specialization has leading
coefficient of absolute value at least one, so Cauchy's root bound applies
uniformly even when its degree drops. Choosing a small positive exponent
eta gives nonvanishing at every sufficiently large n and every
1 <= c <= n^eta whose specialization is not identically zero.

The exponent is constructed from a finite coefficient-degree budget.
A supplied positive bound K gives the exact exponent 1/(2K); the Appell
application proves K=1736 in its separate reciprocity argument.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset
open scoped NNReal

private theorem abs_eval_le_coefficient_sum (P : ℤ[X]) {c : ℤ} (hc : 1 ≤ c) :
    |P.eval c| ≤ (∑ i ∈ range (P.natDegree+1), |P.coeff i|)*c^P.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range (P.natDegree+1), |P.coeff i*c^i| := abs_sum_le_sum_abs ..
    _ = ∑ i ∈ range (P.natDegree+1), |P.coeff i| *c^i := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by omega : 0 ≤ c)]
    _ ≤ ∑ i ∈ range (P.natDegree+1), |P.coeff i| *c^P.natDegree := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hc (by have := mem_range.mp hi; omega)) (abs_nonneg _)
    _ = _ := by rw [sum_mul]

/-- A fixed parameter-degree bound gives one coefficient budget for every
specialization, including degree drops. -/
theorem exists_specialization_coefficient_bound_of_degree
    (P : ℤ[X][X]) (K : ℕ) (hdegree : ∀ i, (P.coeff i).natDegree ≤ K) :
    ∃ C : ℤ, 0 < C ∧ ∀ c : ℤ, 1 ≤ c → ∀ i : ℕ,
      |((P.map (evalRingHom c)).coeff i)| ≤ C*c^K := by
  let M (j : ℕ) := ∑ i ∈ range ((P.coeff j).natDegree+1), |(P.coeff j).coeff i|
  let C := 1+∑ j ∈ range (P.natDegree+1), M j
  have hM (j : ℕ) : 0 ≤ M j := sum_nonneg (fun _ _ => abs_nonneg _)
  have hC : 0 < C := by
    dsimp only [C]
    have := sum_nonneg (s := range (P.natDegree+1)) (fun j _ => hM j)
    omega
  refine ⟨C,hC,?_⟩
  intro c hc i
  simp only [coeff_map, coe_evalRingHom]
  by_cases hi : i ≤ P.natDegree
  · have himem : i ∈ range (P.natDegree+1) := mem_range.mpr (by omega)
    have hiC : M i ≤ C := by
      have := single_le_sum (fun j _ => hM j) himem
      dsimp only [C]
      omega
    exact (abs_eval_le_coefficient_sum (P.coeff i) hc).trans
      (mul_le_mul hiC (pow_le_pow_right₀ hc (hdegree i))
        (pow_nonneg (by omega) _) (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), eval_zero, abs_zero]
    exact mul_nonneg hC.le (pow_nonneg (by omega) _)

/-- Every integral bivariate polynomial admits finite degree and coefficient budgets. -/
theorem exists_specialization_coefficient_bound (P : ℤ[X][X]) :
    ∃ K : ℕ, ∃ C : ℤ, 0 < C ∧ ∀ c : ℤ, 1 ≤ c → ∀ i : ℕ,
      |((P.map (evalRingHom c)).coeff i)| ≤ C*c^K := by
  let K := ∑ j ∈ range (P.natDegree+1), (P.coeff j).natDegree
  have hdegree (i : ℕ) : (P.coeff i).natDegree ≤ K := by
    by_cases hi : i ≤ P.natDegree
    · exact single_le_sum (f := fun j => (P.coeff j).natDegree)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨C,hC,hcoeff⟩ := exists_specialization_coefficient_bound_of_degree P K hdegree
  exact ⟨K,C,hC,hcoeff⟩

/-- An integral leading coefficient costs no denominator in Cauchy's root bound. -/
theorem int_root_lt_of_coeff_bound (P : ℤ[X]) (hP : P ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i : ℕ, |(P.coeff i : ℝ)| ≤ C)
    {n : ℤ} (hn : P.eval n = 0) : |(n : ℝ)| < C+1 := by
  let Q := P.map (Int.castRingHom ℝ)
  let Cn : ℝ≥0 := ⟨C,hC⟩
  have hQ : Q ≠ 0 := by
    dsimp [Q]
    exact (Polynomial.map_ne_zero_iff (Int.cast_injective)).mpr hP
  have hr : Q.IsRoot (n : ℝ) := by
    rw [IsRoot.def]
    dsimp [Q]
    change (P.map (Int.castRingHom ℝ)).eval ((Int.castRingHom ℝ) n) = 0
    rw [eval_map_apply, hn, map_zero]
  have hl : (1 : ℝ≥0) ≤ ‖Q.leadingCoeff‖₊ := by
    have h := Int.one_le_abs (leadingCoeff_ne_zero.mpr hP)
    have hm : Q.leadingCoeff = (P.leadingCoeff : ℝ) :=
      Polynomial.leadingCoeff_map_of_injective Int.cast_injective P
    rw [hm]
    change (1 : ℝ) ≤ ‖(P.leadingCoeff : ℝ)‖
    rw [Real.norm_eq_abs]
    exact_mod_cast h
  have hs : (range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) ≤ Cn := by
    apply Finset.sup_le
    intro i _
    change ‖Q.coeff i‖ ≤ C
    simp only [Q, coeff_map, Real.norm_eq_abs]
    exact hb i
  have hbound : Q.cauchyBound ≤ Cn+1 := by
    unfold Polynomial.cauchyBound
    have hdiv : (range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) / ‖Q.leadingCoeff‖₊ ≤
        Cn := by
      calc
        _ ≤ Cn / 1 := by gcongr
        _ = _ := div_one _
    exact add_le_add hdiv le_rfl
  have h := (hr.norm_lt_cauchyBound hQ).trans_le hbound
  change ‖(n : ℝ)‖ < C+1 at h
  simpa only [Real.norm_eq_abs] using h

/-- Any coefficient budget and exponent with `η*K≤1/2` give a uniform
threshold for nonzero specializations. -/
theorem exists_uniform_scale_nonvanishing_of_coefficient_bound
    (P : ℤ[X][X]) (K : ℕ) (C : ℤ) (hC : 0 < C)
    (hcoeff : ∀ c : ℤ, 1 ≤ c → ∀ i : ℕ,
      |((P.map (evalRingHom c)).coeff i)| ≤ C*c^K)
    (η : ℝ) (hηK : η*(K : ℝ) ≤ 1/2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      1 ≤ c → (c : ℝ) ≤ (n : ℝ)^η → P.map (evalRingHom c) ≠ 0 →
      (P.map (evalRingHom c)).eval (n : ℤ) ≠ 0 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (((C : ℝ)+2)^2)
  refine ⟨max M 2,?_⟩
  intro n hn c hc hcn hnonzero heval
  have hnM : M ≤ n := (le_max_left ..).trans hn
  have hn2 : 2 ≤ n := (le_max_right ..).trans hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hc0 : (0 : ℝ) ≤ c := by exact_mod_cast (show 0 ≤ c by omega)
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hlarge : ((C : ℝ)+2)^2 < n :=
    hM.trans_le (by exact_mod_cast hnM)
  have hsqrt : (C : ℝ)+2 < Real.sqrt n := by
    have hsq := Real.sq_sqrt hn0
    have hnonneg := Real.sqrt_nonneg (n : ℝ)
    nlinarith
  have hpower : (c : ℝ)^K ≤ Real.sqrt n := by
    calc
      _ ≤ ((n : ℝ)^η)^K := pow_le_pow_left₀ hc0 hcn K
      _ = (n : ℝ)^(η*(K : ℝ)) := by rw [Real.rpow_mul_natCast hn0]
      _ ≤ (n : ℝ)^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hηK
      _ = _ := (Real.sqrt_eq_rpow _).symm
  have hbounded (i : ℕ) :
      |(((P.map (evalRingHom c)).coeff i : ℤ) : ℝ)| ≤ (C : ℝ)*Real.sqrt n := by
    have h := hcoeff c hc i
    have hcast : |(((P.map (evalRingHom c)).coeff i : ℤ) : ℝ)| ≤
        (C : ℝ)*(c : ℝ)^K := by exact_mod_cast h
    exact hcast.trans (mul_le_mul_of_nonneg_left hpower hC0.le)
  have hroot := int_root_lt_of_coeff_bound (P.map (evalRingHom c)) hnonzero
    (mul_nonneg hC0.le (Real.sqrt_nonneg _)) hbounded heval
  have hroot' : (n : ℝ) < (C : ℝ)*Real.sqrt n+1 := by
    simpa only [Int.cast_natCast, abs_of_nonneg hn0] using hroot
  nlinarith [Real.sq_sqrt hn0, Real.sqrt_nonneg (n : ℝ)]

/-- A positive coefficient-degree bound `K` permits the exact exponent
`1/(2K)`, without an additional one in the denominator. -/
theorem exists_uniform_scale_nonvanishing_of_degree_bound
    (P : ℤ[X][X]) (K : ℕ) (hK : 0 < K)
    (hdegree : ∀ i, (P.coeff i).natDegree ≤ K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      1 ≤ c → (c : ℝ) ≤ (n : ℝ)^(1/(2*(K : ℝ))) →
      P.map (evalRingHom c) ≠ 0 →
      (P.map (evalRingHom c)).eval (n : ℤ) ≠ 0 := by
  obtain ⟨C,hC,hcoeff⟩ := exists_specialization_coefficient_bound_of_degree P K hdegree
  apply exists_uniform_scale_nonvanishing_of_coefficient_bound P K C hC hcoeff
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have heq : 1/(2*(K : ℝ))*(K : ℝ) = 1/2 := by field_simp
  exact heq.le

/-- One positive exponent and one degree threshold work for every growing
integral scale whose specialization is nonzero. -/
theorem exists_uniform_small_scale_nonvanishing (P : ℤ[X][X]) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
      1 ≤ c → (c : ℝ) ≤ (n : ℝ)^η → P.map (evalRingHom c) ≠ 0 →
      (P.map (evalRingHom c)).eval (n : ℤ) ≠ 0 := by
  obtain ⟨K,C,hC,hcoeff⟩ := exists_specialization_coefficient_bound P
  let η : ℝ := 1/(2*((K : ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηeq : η*(2*((K : ℝ)+1)) = 1 := by
    dsimp [η]
    field_simp
  have hηK : η*(K : ℝ) ≤ 1/2 := by nlinarith
  exact ⟨η,hη,exists_uniform_scale_nonvanishing_of_coefficient_bound P K C hC hcoeff η hηK⟩

end Laguerre
