import Laguerre.PrimeIntervals
import Laguerre.EffectiveLogThresholds

/-! Explicit shrinking-prime-interval bounds conditional on one numerical
Chebyshev estimate. This module does not prove or assume that estimate in
any unconditional endpoint. -/

namespace Laguerre.EffectiveCutoff
open Real Finset

/-- The common numerical input, stated for Mathlib's actual theta function.
Its sole parameter is a natural logarithmic starting point. The final
application supplies it at `2000000` using `ExplicitPNT.theta_error`. -/
def ThetaLogSquareBound (T : ℕ) : Prop :=
  ∀ x : ℝ, Real.exp (T : ℝ)≤x →
    |Chebyshev.theta x-x|≤5*x/(Real.log x)^2

/-- A power of three supplies a specified logarithmic lower bound. -/
theorem log_ge_of_three_pow {K n : ℕ} (hn : 3^K≤n) : (K : ℝ)≤Real.log n := by
  have hpow : (3 : ℝ)^K≤n := by exact_mod_cast hn
  have hlog3 : (1 : ℝ)≤Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
  calc
    (K : ℝ) ≤ (K : ℝ)*Real.log 3 := by
      simpa using mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg K)
    _ = Real.log ((3 : ℝ)^K) := (Real.log_pow 3 K).symm
    _ ≤ Real.log n := Real.log_le_log (by positivity) hpow

/-- Interval comparison when the two theta errors have coefficient five. -/
theorem prime_interval_lower_of_theta_bounds_five {n d : ℕ} {C : ℝ}
    (hn : 2 ≤ n) (hC : 0 < C) (hu : 2 ≤ Real.log (n:ℝ))
    (hcut : 125*C ≤ Real.log (n:ℝ)) (hd : 2*d ≤ n)
    (hdegree : (n:ℝ)/(C*Real.log n) < d)
    (hθn : |Chebyshev.theta n-(n:ℝ)| ≤ 5*(n:ℝ)/(Real.log n)^2)
    (hθm : |Chebyshev.theta ((n-d:ℕ):ℝ)-((n-d:ℕ):ℝ)| ≤
      5*((n-d:ℕ):ℝ)/(Real.log ((n-d:ℕ):ℝ))^2) :
    4*(d:ℝ)/(5*Real.log n) < ((n.primeCounting-(n-d).primeCounting:ℕ):ℝ) := by
  let u := Real.log (n:ℝ)
  let m := n-d
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hmn : m ≤ n := Nat.sub_le ..
  have hnm : (n:ℝ) ≤ (m:ℝ)*2 := by
    exact_mod_cast (show n ≤ m*2 by dsimp [m]; omega)
  have hsum : (m:ℝ)+(d:ℝ) = n := by
    exact_mod_cast (Nat.sub_add_cancel (show d ≤ n by omega))
  change 2 ≤ u at hu
  change 125*C ≤ u at hcut
  change (n:ℝ)/(C*u) < d at hdegree
  change |Chebyshev.theta n-(n:ℝ)| ≤ 5*(n:ℝ)/u^2 at hθn
  change |Chebyshev.theta m-(m:ℝ)| ≤ 5*(m:ℝ)/(Real.log m)^2 at hθm
  have hup : 0 < u := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := Real.log_le_log hnpos hnm
  rw [Real.log_mul hmpos.ne' (by norm_num)] at hl
  have hmlog : u/2 ≤ Real.log m := by dsimp [u]; linarith
  have hmlogpos : 0 < Real.log (m:ℝ) := by linarith
  have hsquares : u^2 ≤ 4*(Real.log (m:ℝ))^2 := by nlinarith
  have hθm' : |Chebyshev.theta m-(m:ℝ)| ≤ 20*(n:ℝ)/u^2 := by
    refine hθm.trans ((div_le_div_iff₀ (sq_pos_of_pos hmlogpos)
      (sq_pos_of_pos hup)).mpr ?_)
    calc
      5*(m:ℝ)*u^2 ≤ 5*(n:ℝ)*u^2 := by gcongr
      _ ≤ 20*(n:ℝ)*(Real.log (m:ℝ))^2 := by
        nlinarith [mul_le_mul_of_nonneg_left hsquares hnpos.le]
  have hnlt : (n:ℝ) < (d:ℝ)*(C*u) :=
    (div_lt_iff₀ (mul_pos hC hup)).mp hdegree
  have hnu : 125*(n:ℝ) < (d:ℝ)*u^2 := by
    have hmul := mul_le_mul_of_nonneg_left hcut
      (show 0 ≤ (d:ℝ)*u by positivity)
    nlinarith
  have hsave : 25*(n:ℝ)/u^2 < (d:ℝ)/5 :=
    (div_lt_div_iff₀ (sq_pos_of_pos hup) (by norm_num)).mpr (by nlinarith)
  have hlow := (abs_le.mp hθn).1
  have hupp := (abs_le.mp hθm').2
  simp only [mul_div_assoc] at hlow hupp hsave
  have htheta : 4*(d:ℝ)/5 < Chebyshev.theta n-Chebyshev.theta m := by
    linarith
  have hcount := theta_sub_le_primeCounting_sub_mul_log hmn
  have hlt := htheta.trans_le hcount
  apply (div_lt_iff₀ (show 0 < 5*Real.log (n:ℝ) by change 0 < 5*u; positivity)).mpr
  change 4*(d:ℝ) < ((n.primeCounting-m.primeCounting:ℕ):ℝ)*(5*u)
  change 4*(d:ℝ)/5 < ((n.primeCounting-m.primeCounting:ℕ):ℝ)*u at hlt
  nlinarith

/-- A natural threshold that places both interval endpoints above the
analytic starting point and makes their errors small relative to its width. -/
def primeIntervalCutoff (T C : ℕ) : ℕ := 3^(max (T+1) (125*C+2))

/-- Explicit prime count in `(n-d,n]`, conditional only on the displayed
numerical theta estimate. -/
theorem prime_interval_lower_explicit {T C n d : ℕ}
    (hθ : ThetaLogSquareBound T) (hC : 0<C)
    (hn : primeIntervalCutoff T C≤n) (hd : 2*d≤n)
    (hdegree : (n : ℝ)/((C : ℝ)*Real.log n)<d) :
    4*(d : ℝ)/(5*Real.log n)<((n.primeCounting-(n-d).primeCounting : ℕ) : ℝ) := by
  have hlog := log_ge_of_three_pow hn
  have hTlog : (T : ℝ)+1≤Real.log n := by
    have hle : (T+1 : ℕ)≤max (T+1) (125*C+2) := le_max_left _ _
    have hle' : (T : ℝ)+1≤(max (T+1) (125*C+2) : ℕ) := by exact_mod_cast hle
    exact hle'.trans hlog
  have hClog : 125*(C : ℝ)+2≤Real.log n := by
    have hle : (125*C+2 : ℕ)≤max (T+1) (125*C+2) := le_max_right _ _
    have hle' : 125*(C : ℝ)+2≤(max (T+1) (125*C+2) : ℕ) := by exact_mod_cast hle
    exact hle'.trans hlog
  have hn0 : 0<n := (pow_pos (by decide : 0<3) _).trans_le hn
  have hn2 : 2≤n := by
    by_contra! h
    have heq : n=1 := by omega
    simp only [heq,Nat.cast_one,Real.log_one] at hClog
    have hC0 : (0 : ℝ)≤C := by positivity
    linarith
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn0
  have hmr : (0 : ℝ)<((n-d : ℕ) : ℝ) := by exact_mod_cast (show 0<n-d by omega)
  have hnm : (n : ℝ)≤((n-d : ℕ) : ℝ)*2 := by
    exact_mod_cast (show n≤(n-d)*2 by omega)
  have hlogm := Real.log_le_log hnr hnm
  rw [Real.log_mul hmr.ne' (by norm_num)] at hlogm
  have hlog2 : Real.log 2≤1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  have hmT : (T : ℝ)≤Real.log ((n-d : ℕ) : ℝ) := by linarith
  have hnT : (T : ℝ)≤Real.log n := by linarith
  exact prime_interval_lower_of_theta_bounds_five hn2 (by exact_mod_cast hC)
    (by linarith [Nat.cast_nonneg (α:=ℝ) C]) (by linarith) hd hdegree
    (hθ n ((Real.le_log_iff_exp_le hnr).mp hnT))
    (hθ ((n-d : ℕ) : ℝ) ((Real.le_log_iff_exp_le hmr).mp hmT))

end Laguerre.EffectiveCutoff
