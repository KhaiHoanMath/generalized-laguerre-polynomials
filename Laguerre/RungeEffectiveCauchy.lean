import Laguerre.RungeEffectiveElimination
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Quantitative decay after cancelling a Runge principal part

Cauchy's estimate turns exact vanishing of the first `N+1` Taylor
coefficients into a numerical estimate for the normalized auxiliary.
Dividing by `v^N` leaves a factor `|v|`. An integer with absolute value
less than one is zero; resultant elimination then bounds the parameter.

The hypotheses describe holomorphy, a boundary norm bound and a finite
vanishing jet. None is an integral-point boundedness hypothesis.
-/

namespace Laguerre.RungeEffective

open Complex Metric Polynomial

/-- Cauchy's estimate with a fully vanishing finite Taylor jet. -/
theorem norm_le_of_zero_jet {f : ℂ → ℂ} {ρ M : ℝ} {v : ℂ} (N : ℕ)
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hv : ‖v‖ ≤ ρ / 2)
    (hf : DiffContOnCl ℂ f (ball 0 ρ))
    (hbd : ∀ z ∈ sphere (0 : ℂ) ρ, ‖f z‖ ≤ M)
    (hjet : ∀ j ≤ N, iteratedDeriv j f 0 = 0) :
    ‖f v‖ ≤ 2 * M * (‖v‖ / ρ) ^ (N + 1) := by
  let t : ℝ := ‖v‖ / ρ
  have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hρ.le
  have ht : t ≤ 1 / 2 := (div_le_iff₀ hρ).mpr (by linarith)
  have ht1 : t < 1 := by linarith
  have hin : v ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_iff_norm, sub_zero]
    linarith
  let a (j : ℕ) := (j.factorial : ℂ)⁻¹ * v ^ j * iteratedDeriv j f 0
  have hseries : HasSum a (f v) := by
    simpa only [a, sub_zero, smul_eq_mul, mul_assoc] using
      Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hin
  have hcoef (j : ℕ) : ‖a j‖ ≤ M * t ^ j := by
    have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ hf hbd
    have hj : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    dsimp [a]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    calc
      _ ≤ (j.factorial : ℝ)⁻¹ * ‖v‖ ^ j * (j.factorial * M / ρ ^ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by dsimp [t]; rw [div_pow]; field_simp
  have hsum : ∑ j ∈ Finset.range (N + 1), a j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [a, hjet j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)]
  have htail := norm_sub_le_of_geometric_bound_of_hasSum ht1 hcoef hseries (N + 1)
  rw [hsum, zero_sub, norm_neg] at htail
  apply htail.trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - t)).mpr
  have hpos : 0 ≤ M * t ^ (N + 1) := by positivity
  nlinarith [mul_nonneg hpos (sub_nonneg.mpr ht)]

/-- Clearing a pole of order `N` and cancelling through degree `N`
gives an explicit linear decay estimate. -/
theorem norm_div_pow_le_of_zero_jet {f : ℂ → ℂ} {ρ M : ℝ} {v : ℂ} (N : ℕ)
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hv0 : v ≠ 0) (hv : ‖v‖ ≤ ρ / 2)
    (hf : DiffContOnCl ℂ f (ball 0 ρ))
    (hbd : ∀ z ∈ sphere (0 : ℂ) ρ, ‖f z‖ ≤ M)
    (hjet : ∀ j ≤ N, iteratedDeriv j f 0 = 0) :
    ‖f v / v ^ N‖ ≤ (2 * M / ρ ^ (N + 1)) * ‖v‖ := by
  rw [norm_div, norm_pow]
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv0) _)).mpr
  have h := norm_le_of_zero_jet N hρ hM hv hf hbd hjet
  convert h using 1 <;> try rfl
  rw [div_pow, pow_succ]
  field_simp
  ring

/-- The arithmetic conclusion from a small normalized auxiliary. -/
theorem integer_eq_zero_of_zero_jet {f : ℂ → ℂ} {ρ M : ℝ} {v : ℂ}
    (N : ℕ) (a : ℤ) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hv0 : v ≠ 0) (hv : ‖v‖ ≤ ρ / 2)
    (hf : DiffContOnCl ℂ f (ball 0 ρ))
    (hbd : ∀ z ∈ sphere (0 : ℂ) ρ, ‖f z‖ ≤ M)
    (hjet : ∀ j ≤ N, iteratedDeriv j f 0 = 0)
    (ha : (a : ℂ) = f v / v ^ N)
    (hsmall : (2 * M / ρ ^ (N + 1)) * ‖v‖ < 1) : a = 0 := by
  have hnorm : ‖(a : ℂ)‖ < 1 := by
    rw [ha]
    exact (norm_div_pow_le_of_zero_jet N hρ hM hv0 hv hf hbd hjet).trans_lt hsmall
  have habs : (a.natAbs : ℝ) < 1 := by simpa using hnorm
  have hlt : a.natAbs < 1 := by exact_mod_cast habs
  have hz : a.natAbs = 0 := by omega
  exact Int.natAbs_eq_zero.mp hz

/-- An integral cutoff using a disk of radius `1/R`, boundary bound `M`,
pole order `N` and parameter ramification index `e`. -/
def cauchyParameterBound (R M N e : ℕ) : ℕ :=
  (2 * R + 2 * M * R ^ (N + 1) + 1) ^ e

/-- Beyond the explicit cutoff, an integral auxiliary with the indicated
local expansion must vanish. -/
theorem integer_eq_zero_above_cauchyParameterBound {f : ℂ → ℂ} {v : ℂ}
    (R M N e t : ℕ) (a : ℤ) (hR : 0 < R) (he : 0 < e)
    (hparam : ‖v‖ ^ e * (t : ℝ) = 1)
    (hf : DiffContOnCl ℂ f (ball 0 (1 / (R : ℝ))))
    (hbd : ∀ z ∈ sphere (0 : ℂ) (1 / (R : ℝ)), ‖f z‖ ≤ M)
    (hjet : ∀ j ≤ N, iteratedDeriv j f 0 = 0)
    (ha : (a : ℂ) = f v / v ^ N)
    (ht : cauchyParameterBound R M N e < t) : a = 0 := by
  let C := 2 * R + 2 * M * R ^ (N + 1) + 1
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hv0 : v ≠ 0 := by
    intro hv
    simp [hv, ne_of_gt he] at hparam
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have htC : (C : ℝ) ^ e < (t : ℝ) := by exact_mod_cast ht
  have hvC : ‖v‖ * C < 1 := by
    by_contra! hge
    have hlo : 1 ≤ (‖v‖ * C) ^ e := one_le_pow₀ hge
    have hhi : (‖v‖ * C) ^ e < 1 := by
      rw [mul_pow]
      calc
        ‖v‖ ^ e * C ^ e < ‖v‖ ^ e * t :=
          mul_lt_mul_of_pos_left htC (pow_pos hvpos e)
        _ = 1 := hparam
    exact (not_lt_of_ge hlo) hhi
  have hCR : (2 : ℝ) * R ≤ C := by
    dsimp [C]
    push_cast
    have hnonneg : 0 ≤ (2 : ℝ) * M * (R : ℝ) ^ (N + 1) := by positivity
    linarith
  have hvR : ‖v‖ * (2 * R) < 1 :=
    (mul_le_mul_of_nonneg_left hCR hvpos.le).trans_lt hvC
  have hv : ‖v‖ ≤ (1 / (R : ℝ)) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (le_div_iff₀ hR').mpr
    nlinarith
  have hCM : (2 : ℝ) * M * (R : ℝ) ^ (N + 1) ≤ C := by
    dsimp [C]
    push_cast
    linarith
  have hsmall : (2 * (M : ℝ) / (1 / (R : ℝ)) ^ (N + 1)) * ‖v‖ < 1 := by
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
    exact (mul_le_mul_of_nonneg_right hCM hvpos.le).trans_lt (by simpa [mul_comm] using hvC)
  exact integer_eq_zero_of_zero_jet N a (by positivity) (by positivity)
    hv0 hv hf hbd hjet ha hsmall

/-- A finite height bound derived from local analytic data and an actual
nonzero resultant. This is the quantitative final step of Runge's method
on a specified branch. -/
theorem parameter_bound_from_branch (F P : ℤ[X][X])
    (hdegree : F.natDegree ≠ 0 ∨ P.natDegree ≠ 0)
    (hresultant : F.resultant P ≠ 0)
    (R M N e t : ℕ) (y : ℤ) (hR : 0 < R) (he : 0 < e)
    (hF : F.evalEval (t : ℤ) y = 0) {f : ℂ → ℂ} {v : ℂ}
    (hparam : ‖v‖ ^ e * (t : ℝ) = 1)
    (hf : DiffContOnCl ℂ f (ball 0 (1 / (R : ℝ))))
    (hbd : ∀ z ∈ sphere (0 : ℂ) (1 / (R : ℝ)), ‖f z‖ ≤ M)
    (hjet : ∀ j ≤ N, iteratedDeriv j f 0 = 0)
    (heval : ((P.evalEval (t : ℤ) y : ℤ) : ℂ) = f v / v ^ N) :
    t ≤ max (cauchyParameterBound R M N e) (integerRootBound (F.resultant P)) := by
  by_cases ht : t ≤ cauchyParameterBound R M N e
  · exact ht.trans (le_max_left _ _)
  have hP : P.evalEval (t : ℤ) y = 0 :=
    integer_eq_zero_above_cauchyParameterBound R M N e t (P.evalEval (t : ℤ) y)
      hR he hparam hf hbd hjet heval (by omega)
  have hb := parameter_bound_of_resultant F P hdegree hresultant (t : ℤ) y hF hP
  have hb' : t ≤ integerRootBound (F.resultant P) := by simpa using hb
  exact hb'.trans (le_max_right _ _)

end Laguerre.RungeEffective
