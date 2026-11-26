import Laguerre.Hermite
import Laguerre.RootRepContinuation

/-!
# The polynomial family at the Hermite limit

The change of variables `s=v⁻²`, `X=z/v-v⁻²` turns the Laguerre
recurrence into a polynomial recurrence regular at `v=0`. Its special fiber
is the Hermite polynomial. This supplies the actual analytic family for
the root asymptotics, without presupposing a root expansion.
-/

noncomputable section
namespace Laguerre
open Polynomial

/-- The centered, scaled Laguerre family, extended polynomially to zero. -/
def hermiteScaling : ℕ → ℂ → ℂ[X]
  | 0, _ => 1
  | 1, _ => X
  | n+2, v => (X + C ((n+1:ℕ)*v)) * hermiteScaling (n+1) v +
      C ((n+1:ℕ):ℂ) * (1 - C v * X) * hermiteScaling n v

@[simp] theorem hermiteScaling_zero_degree (v : ℂ) : hermiteScaling 0 v = 1 := rfl
@[simp] theorem hermiteScaling_one_degree (v : ℂ) : hermiteScaling 1 v = X := rfl

theorem hermiteScaling_add_two (n : ℕ) (v : ℂ) :
    hermiteScaling (n+2) v =
      (X + C ((n+1:ℕ)*v)) * hermiteScaling (n+1) v +
      C ((n+1:ℕ):ℂ) * (1-C v*X) * hermiteScaling n v := rfl

/-- The limiting fiber has precisely the manuscript's Hermite normalization. -/
theorem hermiteScaling_zero (n : ℕ) :
    hermiteScaling n 0 = (Hermite.hermite n).map (Int.castRingHom ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Hermite.hermite]
  | one => simp [Hermite.hermite]
  | more n ih ih' =>
    rw [hermiteScaling_add_two, ih, ih']
    rw [Hermite.hermite_succ (n+1), Hermite.derivative_hermite_succ n]
    simp

/-- Joint analyticity of the actual polynomial family at every parameter
and every root coordinate, including the Hermite fiber. -/
theorem analyticAt_hermiteScaling_eval (n : ℕ) (w : ℂ × ℂ) :
    AnalyticAt ℂ (fun a : ℂ × ℂ => (hermiteScaling n a.1).eval a.2) w := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ => (1:ℂ)) w)
  | one => simpa using (analyticAt_snd : AnalyticAt ℂ (fun a : ℂ × ℂ => a.2) w)
  | more n ih ih' =>
    simp only [hermiteScaling_add_two, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, eval_one]
    exact ((analyticAt_snd.add (analyticAt_const.mul analyticAt_fst)).mul ih').add
      ((analyticAt_const.mul (analyticAt_const.sub (analyticAt_fst.mul analyticAt_snd))).mul ih)

/-- The regular family agrees with the original Laguerre specialization
after the scaling change of variables away from zero. -/
theorem hermiteScaling_eval (n : ℕ) {v : ℂ} (hv : v ≠ 0) (z : ℂ) :
    (hermiteScaling n v).eval z =
      v^n * (H n ((v⁻¹)^2)).eval (z/v-(v⁻¹)^2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp [H_one]
    field_simp
  | more n ih ih' =>
    rw [hermiteScaling_add_two, recurrence_H]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one]
    rw [ih, ih']
    simp only [pow_succ]
    field_simp
    push_cast
    ring

end Laguerre
