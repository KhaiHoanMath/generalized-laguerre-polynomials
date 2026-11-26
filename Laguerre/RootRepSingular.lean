import Laguerre.RootRepContinuation
import Laguerre.FourFibers
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Analytic root germs at the singular parameter fibers

At `s = -m`, put `N = n-m`.  Substituting `s = ρ^N-m` and `X = ρ w`
and removing the common factor `ρ^N` gives a polynomial family regular
at `ρ=0`. Its limiting polynomial has a nonzero constant term and a
single nonconstant term of degree `N`, so every limiting root is simple.
The analytic implicit function theorem gives the actual ramified root
germs, including their local uniqueness, at every singular parameter.
-/

noncomputable section
namespace Laguerre
open Polynomial Finset Set Filter Complex
open scoped Topology

private theorem rising_eq_prod (s : ℂ) (k : ℕ) :
    rising s k = ∏ j ∈ range k, (s+j) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [rising_succ, prod_range_succ, ih]

/-- The product remaining after removing the vanishing factor at `-m`. -/
def crossingCofactor (m k : ℕ) (t : ℂ) : ℂ :=
  ∏ j ∈ (range k).erase m, (t+(j:ℂ)-(m:ℂ))

theorem rising_eq_crossingCofactor {m k : ℕ} (hm : m < k) (t : ℂ) :
    rising (t-(m:ℂ)) k = t * crossingCofactor m k t := by
  rw [rising_eq_prod]
  have hp := (range k).mul_prod_erase (fun j : ℕ => t+(j:ℂ)-(m:ℂ))
    (mem_range.mpr hm)
  simpa only [add_sub_cancel_right, crossingCofactor,
    sub_add_eq_add_sub] using hp.symm

theorem crossingCofactor_zero_ne (m k : ℕ) : crossingCofactor m k 0 ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hne : j ≠ m := (mem_erase.mp hj).1
  simp only [zero_add, ne_eq, sub_eq_zero]
  exact_mod_cast hne

/-- The exact first-order constant at each singular parameter. -/
theorem crossingCofactor_zero {n m : ℕ} (hm : m < n) :
    crossingCofactor m n 0 = (-1:ℂ)^m * m.factorial * (n-m-1).factorial := by
  have hbase : crossingCofactor m (m+1) 0 = rising (-(m:ℂ)) m := by
    rw [crossingCofactor, range_add_one, erase_insert notMem_range_self, rising_eq_prod]
    simp only [zero_add]
    apply Finset.prod_congr rfl
    intro j hj
    ring
  have hstep (k : ℕ) (hk : m < k) :
      crossingCofactor m (k+1) 0 = crossingCofactor m k 0 * ((k:ℂ)-m) := by
    simp only [crossingCofactor, range_add_one]
    rw [erase_insert_of_ne (by omega : k ≠ m)]
    rw [prod_insert (by simp)]
    simp only [zero_add]
    ring
  induction n, Nat.succ_le_of_lt hm using Nat.le_induction with
  | base =>
    rw [hbase, rising_neg_nat, Nat.descFactorial_self]
    simp
  | succ k hk ih =>
    rw [hstep k (by omega), ih (by omega)]
    have he : k+1-m-1 = (k-m-1)+1 := by omega
    rw [he, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hc : ((k-m-1:ℕ):ℂ)+1 = (k:ℂ)-m := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      ring
    rw [hc]
    ring

/-- The polynomial family obtained by resolving the `n-m` roots that
coalesce at the origin in the parameter fiber `-m`. -/
def crossingScaling (n m : ℕ) (ρ : ℂ) : ℂ[X] :=
  ∑ j ∈ range (n+1), monomial j ((n.choose j : ℂ) *
    if j < n-m then crossingCofactor m (n-j) (ρ^(n-m)) * ρ^j
    else rising (ρ^(n-m)-(m:ℂ)) (n-j) * ρ^(j-(n-m)))

@[simp] theorem coeff_crossingScaling (n m j : ℕ) (ρ : ℂ) :
    (crossingScaling n m ρ).coeff j = (n.choose j : ℂ) *
      if j < n-m then crossingCofactor m (n-j) (ρ^(n-m)) * ρ^j
      else rising (ρ^(n-m)-(m:ℂ)) (n-j) * ρ^(j-(n-m)) := by
  classical
  by_cases hj : j < n+1
  · simp [crossingScaling, coeff_monomial, mem_range.mpr hj]
  · simp [crossingScaling, coeff_monomial, hj,
      Nat.choose_eq_zero_of_lt (show n < j by omega)]

theorem crossingScaling_eval (n m : ℕ) (ρ w : ℂ) :
    ρ^(n-m) * (crossingScaling n m ρ).eval w =
      (H n (ρ^(n-m)-(m:ℂ))).eval (ρ*w) := by
  simp only [crossingScaling, eval_finsetSum, eval_monomial,
    eval_H, Finset.mul_sum, mul_pow]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hlow : j < n-m
  · rw [if_pos hlow, rising_eq_crossingCofactor (by omega : m < n-j)]
    ring
  · rw [if_neg hlow]
    have hjN : n-m ≤ j := by omega
    have he : ρ^(n-m) * ρ^(j-(n-m)) = ρ^j := by
      rw [← pow_add, Nat.add_sub_of_le hjN]
    calc
      _ = (n.choose j:ℂ) * rising (ρ^(n-m)-(m:ℂ)) (n-j) *
          (ρ^(n-m)*ρ^(j-(n-m))) * w^j := by ring
      _ = _ := by rw [he]; ring

/-- The two nonzero coefficients in the limiting crossing polynomial. -/
theorem crossingScaling_zero {n m : ℕ} (hm : m < n) :
    crossingScaling n m 0 = C (crossingCofactor m n 0) +
      C ((H n (-(m:ℂ))).coeff (n-m)) * X^(n-m) := by
  have hN : n-m ≠ 0 := by omega
  rw [C_mul_X_pow_eq_monomial]
  ext j
  simp only [coeff_crossingScaling, coeff_add, coeff_C, coeff_monomial]
  by_cases hj0 : j = 0
  · subst j
    simp [hN, show 0 < n-m by omega]
  · by_cases hjN : j = n-m
    · subst j
      simp [hN]
    · by_cases hj : j < n-m
      · simp [hj, hN, hj0, Ne.symm hjN]
      · have he : j-(n-m) ≠ 0 := by omega
        simp [hj, hN, hj0, Ne.symm hjN, he]

theorem crossing_leadingCoeff_ne {n m : ℕ} (hm : m ≤ n) :
    (H n (-(m:ℂ))).coeff (n-m) ≠ 0 := by
  rw [coeff_H_neg_at_order n m hm]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
    (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))

/-- The positive crossing constant, written without a quotient of three
factorials. It equals `m! (n-m-1)! (n-m)! / n!`. -/
def crossingConstant (n m : ℕ) : ℝ :=
  ((n-m-1).factorial:ℝ)/(n.choose m)

theorem crossingConstant_pos {n m : ℕ} (hm : m ≤ n) : 0 < crossingConstant n m :=
  div_pos (by positivity) (by exact_mod_cast Nat.choose_pos hm)

theorem crossingConstant_factorial {n m : ℕ} (hm : m ≤ n) :
    crossingConstant n m =
      (m.factorial:ℝ)*(n-m-1).factorial*(n-m).factorial/n.factorial := by
  rw [crossingConstant, ← Nat.choose_mul_factorial_mul_factorial hm]
  push_cast
  field_simp

theorem crossingCofactor_eq_leading_mul_constant {n m : ℕ} (hm : m < n) :
    crossingCofactor m n 0 =
      (H n (-(m:ℂ))).coeff (n-m) * (crossingConstant n m:ℂ) := by
  rw [crossingCofactor_zero hm, coeff_H_neg_at_order n m hm.le, crossingConstant]
  push_cast
  have hchoose : (n.choose m:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hm.le).ne'
  field_simp

theorem crossingScaling_zero_factorization {n m : ℕ} (hm : m < n) :
    crossingScaling n m 0 = C ((H n (-(m:ℂ))).coeff (n-m)) *
      (X^(n-m) + C (crossingConstant n m:ℂ)) := by
  rw [crossingScaling_zero hm, crossingCofactor_eq_leading_mul_constant hm, C_mul]
  ring

/-- The exact limiting equation `w^(n-m) = -c_m` from Appendix A. -/
theorem crossingScaling_zero_isRoot_iff {n m : ℕ} (hm : m < n) (w : ℂ) :
    (crossingScaling n m 0).IsRoot w ↔ w^(n-m) = -(crossingConstant n m:ℂ) := by
  rw [IsRoot.def, crossingScaling_zero_factorization hm]
  simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X,
    mul_eq_zero, crossing_leadingCoeff_ne hm.le, false_or]
  exact add_eq_zero_iff_eq_neg

theorem crossingScaling_zero_natDegree {n m : ℕ} (hm : m < n) :
    (crossingScaling n m 0).natDegree = n-m := by
  rw [crossingScaling_zero_factorization hm,
    natDegree_C_mul (crossing_leadingCoeff_ne hm.le), natDegree_X_pow_add_C]

theorem crossingScaling_zero_separable {n m : ℕ} (hm : m < n) :
    (crossingScaling n m 0).Separable := by
  rw [crossingScaling_zero_factorization hm]
  apply Separable.unit_mul
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (crossing_leadingCoeff_ne hm.le)))
  simpa only [C_neg, sub_neg_eq_add] using
    separable_X_pow_sub_C (-(crossingConstant n m:ℂ))
      (Nat.cast_ne_zero.mpr (by omega : n-m ≠ 0))
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (crossingConstant_pos hm.le).ne'))

/-- Exactly `n-m` distinct nonzero germs resolve the vanishing cluster. -/
theorem crossingScaling_zero_roots {n m : ℕ} (hm : m < n) :
    (crossingScaling n m 0).roots.Nodup ∧
      (crossingScaling n m 0).roots.card = n-m := by
  refine ⟨Polynomial.nodup_roots (crossingScaling_zero_separable hm), ?_⟩
  simpa only [crossingScaling_zero_natDegree hm] using
    (IsAlgClosed.splits (crossingScaling n m 0)).natDegree_eq_card_roots.symm

private theorem analyticAt_crossingCofactor (m k n : ℕ) (a : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => crossingCofactor m k (w.1^n)) a := by
  apply Finset.analyticAt_fun_prod
  intro j hj
  exact ((analyticAt_fst.pow n).add analyticAt_const).sub analyticAt_const

private theorem analyticAt_rising_crossing (m k n : ℕ) (a : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => rising (w.1^n-(m:ℂ)) k) a := by
  induction k with
  | zero => simpa using (analyticAt_const :
      AnalyticAt ℂ (fun _ : ℂ × ℂ => (1:ℂ)) a)
  | succ k ih =>
    simp only [rising_succ]
    exact ih.mul (((analyticAt_fst.pow n).sub analyticAt_const).add analyticAt_const)

theorem analyticAt_crossingScaling_eval (n m : ℕ) (a : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => (crossingScaling n m w.1).eval w.2) a := by
  simp only [crossingScaling, eval_finsetSum, eval_monomial]
  apply Finset.analyticAt_fun_sum
  intro j hj
  by_cases hlow : j < n-m
  · simp only [if_pos hlow]
    exact (analyticAt_const.mul ((analyticAt_crossingCofactor m (n-j) (n-m) a).mul
      (analyticAt_fst.pow j))).mul (analyticAt_snd.pow j)
  · simp only [if_neg hlow]
    exact (analyticAt_const.mul ((analyticAt_rising_crossing m (n-j) (n-m) a).mul
      (analyticAt_fst.pow (j-(n-m))))).mul (analyticAt_snd.pow j)

/-- Every limiting crossing root is nonzero and simple. -/
theorem crossingScaling_zero_root_simple {n m : ℕ} (hm : m < n) {w : ℂ}
    (hw : (crossingScaling n m 0).IsRoot w) :
    w ≠ 0 ∧ (derivative (crossingScaling n m 0)).eval w ≠ 0 := by
  have hN : n-m ≠ 0 := by omega
  have hw0 : w ≠ 0 := by
    rintro rfl
    have he := hw.eq_zero
    rw [crossingScaling_zero hm] at he
    apply crossingCofactor_zero_ne m n
    simpa [hN] using he
  refine ⟨hw0, ?_⟩
  rw [crossingScaling_zero hm]
  simp only [derivative_add, derivative_C, derivative_mul, derivative_X_pow,
    zero_mul, zero_add, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_ne_zero (crossing_leadingCoeff_ne hm.le)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hN) (pow_ne_zero _ hw0))

/-- Actual analytic crossing germs, in the ramified coordinate `ρ`.
The last clause records the local uniqueness supplied by the implicit
function theorem, before returning to the original root coordinate. -/
theorem exists_analytic_singular_root_germ {n m : ℕ} (hm : m < n) {w : ℂ}
    (hw : (crossingScaling n m 0).IsRoot w) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = w ∧ w ≠ 0 ∧
      (∀ᶠ ρ in 𝓝 (0:ℂ), (H n (ρ^(n-m)-(m:ℂ))).IsRoot (ρ*f ρ)) ∧
      (∀ᶠ a : ℂ × ℂ in 𝓝 ((0:ℂ),w),
        (crossingScaling n m a.1).IsRoot a.2 ↔ a.2 = f a.1) := by
  obtain ⟨hw0, hwd⟩ := crossingScaling_zero_root_simple hm hw
  obtain ⟨f, hfa, hf0, hfr, hfu⟩ := analytic_polynomial_root_branch
    (analyticAt_crossingScaling_eval n m (0,w)) hw hwd
  refine ⟨f, hfa, hf0, hw0, ?_, hfu⟩
  filter_upwards [hfr] with ρ hρ
  change (H n (ρ^(n-m)-(m:ℂ))).eval (ρ*f ρ) = 0
  rw [← crossingScaling_eval, hρ.eq_zero, mul_zero]

/-- In the original root coordinate the germ has leading term `ρ*w`.
The limit is complex and hence applies uniformly along approaches from
any angular sector in the ramified coordinate. -/
theorem exists_singular_root_asymptotics {n m : ℕ} (hm : m < n) {w : ℂ}
    (hw : w^(n-m) = -(crossingConstant n m:ℂ)) :
    ∃ α : ℂ → ℂ, AnalyticAt ℂ α 0 ∧ α 0 = 0 ∧
      (∀ᶠ ρ in 𝓝 (0:ℂ), (H n (ρ^(n-m)-(m:ℂ))).IsRoot (α ρ)) ∧
      Tendsto (fun ρ => α ρ / ρ) (𝓝[≠] (0:ℂ)) (𝓝 w) := by
  obtain ⟨f, hfa, hf0, _, hfr, _⟩ := exists_analytic_singular_root_germ hm
    ((crossingScaling_zero_isRoot_iff hm w).mpr hw)
  refine ⟨fun ρ => ρ*f ρ, analyticAt_id.mul hfa, by simp, hfr, ?_⟩
  have ht : Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 w) := by
    rw [← hf0]
    exact hfa.continuousAt.tendsto.mono_left inf_le_left
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ0 : ρ ≠ 0 := hρ
  simp [hρ0]

end Laguerre
