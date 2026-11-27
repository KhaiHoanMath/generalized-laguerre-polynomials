import Laguerre.Hermite
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coefficient bounds from values at separated complex nodes

The bounds in this file turn estimates for values at all Hermite roots
into bounds for coefficients of their unique polynomial representative
of degree below the Hermite degree. A deliberately coarse Vandermonde
determinant estimate suffices for polynomial height control. No rank
claim about the different Laurent-jet interpolation map is made here.
-/

noncomputable section
namespace Laguerre.Interpolation
open Polynomial Matrix Finset

private theorem norm_adjugate_entry_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {R : ℝ}
    (hR : 1 ≤ R) (hA : ∀ i j, ‖A i j‖ ≤ R) (i j : Fin n) :
    ‖A.adjugate i j‖ ≤ (n.factorial : ℝ)*R^n := by
  let C := A.updateRow j (Pi.single i 1)
  have hC (k l) : ‖C k l‖ ≤ R := by
    by_cases hk : k = j
    · subst k
      by_cases hl : l = i
      · subst l; simpa [C] using hR
      · simpa [C, Pi.single_apply, hl] using zero_le_one.trans hR
    · simpa [C, Matrix.updateRow_ne hk] using hA k l
  have h := Matrix.det_le (A := C)
    (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) hC
  rw [Matrix.adjugate_apply]
  simpa only [IsAbsoluteValue.toAbsoluteValue_apply, Fintype.card_fin,
    nsmul_eq_mul] using h

/-- A uniform separation lower bound gives a coarse lower bound for
the Vandermonde determinant, without any unproved matrix invertibility
assumption. The exponent `n²` intentionally overestimates the number of
pairwise differences. -/
theorem pow_sq_le_norm_det_vandermonde {n : ℕ} (z : Fin n → ℂ)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hsep : ∀ i j, i ≠ j → d ≤ ‖z j-z i‖) :
    d^(n^2) ≤ ‖(Matrix.vandermonde z).det‖ := by
  rw [Matrix.det_vandermonde, norm_prod]
  have hrow (i : Fin n) : d^n ≤ ‖∏ j ∈ Ioi i, (z j-z i)‖ := by
    rw [norm_prod]
    have hcard : (Ioi i).card ≤ n := by
      simpa using (Finset.card_le_univ (s := Ioi i))
    calc
      d^n ≤ d^(Ioi i).card := pow_le_pow_of_le_one hd hd1 hcard
      _ ≤ ∏ j ∈ Ioi i, ‖z j-z i‖ := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => hd)
          (fun j hj => hsep i j (Finset.mem_Ioi.mp hj).ne)
  have h := Finset.prod_le_prod (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
    pow_nonneg hd n) (fun i _ => hrow i)
  simpa [pow_mul, pow_two] using h

/-- Coefficient control for a polynomial from its values at separated
nodes. This is the finite numerical bridge needed after rational descent
of the actual Hermite Taylor coefficients. -/
theorem coefficient_bound_of_separated_values {n : ℕ}
    (z : Fin n → ℂ) (P : ℂ[X]) (hdegree : P.natDegree < n)
    {R d M : ℝ} (hR : 1 ≤ R) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hz : ∀ i, ‖z i‖ ≤ R)
    (hsep : ∀ i j, i ≠ j → d ≤ ‖z j-z i‖)
    (hvalues : ∀ i, ‖P.eval (z i)‖ ≤ M) (k : Fin n) :
    ‖P.coeff k.val‖*d^(n^2) ≤ (n : ℝ)*n.factorial*R^(n^2)*M := by
  let V := Matrix.vandermonde z
  let c : Fin n → ℂ := fun i => P.coeff i.val
  let y : Fin n → ℂ := fun i => P.eval (z i)
  have heval : V.mulVec c = y := by
    funext i
    change V.mulVec c i = P.eval (z i)
    rw [Polynomial.eval_eq_sum_range' hdegree]
    simp only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, c]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hV (i j : Fin n) : ‖V i j‖ ≤ R^n := by
    rw [show V i j = z i^j.val from rfl, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hz i) _).trans
      (pow_le_pow_right₀ hR j.isLt.le)
  have hAdj := norm_adjugate_entry_le V (one_le_pow₀ hR)
    hV
  have hid : V.det*c k = (V.adjugate.mulVec y) k := by
    rw [← heval, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    simp [Matrix.smul_mulVec]
  have hupper : ‖V.det‖*‖c k‖ ≤ (n : ℝ)*n.factorial*R^(n^2)*M := by
    rw [← norm_mul, hid, Matrix.mulVec, dotProduct]
    calc
      ‖∑ j, V.adjugate k j*y j‖ ≤ ∑ j, ‖V.adjugate k j*y j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (n.factorial : ℝ)*(R^n)^n*M := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (hAdj k j) (hvalues j) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (pow_nonneg hR0 _) _))
      _ = _ := by simp [pow_mul, pow_two]; ring
  have hlower := mul_le_mul_of_nonneg_left
    (pow_sq_le_norm_det_vandermonde z hd hd1 hsep) (norm_nonneg (c k))
  exact hlower.trans (by simpa [V, c, mul_comm] using hupper)

/-- Values at all distinct Hermite roots bound each coefficient of a
polynomial of degree below `n`. The loss is a completely explicit
factor of size `exp(O(n² log n))`. -/
theorem coefficient_bound_of_hermite_values {n : ℕ} (hn : 1 ≤ n)
    (z : Fin n → ℂ) (hinj : Function.Injective z)
    (hz : ∀ i, Laguerre.Hermite.hermiteValue (z i) n = 0)
    (P : ℂ[X]) (hdegree : P.natDegree < n) {M : ℝ}
    (hvalues : ∀ i, ‖P.eval (z i)‖ ≤ M) (k : Fin n) :
    ‖P.coeff k.val‖ ≤ (n : ℝ)*n.factorial*(12*(n : ℝ))^(n^2)*M := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt hnR
  have hsqrt0 : 0 < Real.sqrt n := by linarith
  have hd : 0 < 1/(6*Real.sqrt n) := by positivity
  have hd1 : 1/(6*Real.sqrt n) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h := coefficient_bound_of_separated_values z P hdegree
    (R := 2*Real.sqrt n) (d := 1/(6*Real.sqrt n))
    (by linarith) hd.le hd1
    (fun i => Laguerre.Hermite.norm_le_of_hermite_root (hz i))
    (fun i j hij => (Laguerre.Hermite.hermite_root_spacing (by omega)
      (hz i) (hz j) (fun he => hij (hinj he))).le) hvalues k
  have he : (12*(n : ℝ))*(1/(6*Real.sqrt n)) = 2*Real.sqrt n := by
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
  have hp := congrArg (fun x : ℝ => x^(n^2)) he
  rw [mul_pow] at hp
  apply (mul_le_mul_iff_left₀ (pow_pos hd (n^2))).mp
  calc
    _ ≤ (n : ℝ)*n.factorial*(2*Real.sqrt n)^(n^2)*M := h
    _ = _ := by rw [← hp]; ring

/-- The elementary size of the preceding coefficient loss. -/
theorem hermite_interpolation_factor_le_exp {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ)*n.factorial*(12*(n : ℝ))^(n^2) ≤
      Real.exp (4*(n : ℝ)^2*Real.log n) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hfact : (n.factorial : ℝ) ≤ (n : ℝ)^n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hbase : 12*(n : ℝ) ≤ (n : ℝ)^3 := by
    nlinarith [sq_nonneg ((n : ℝ)-4)]
  have hexponent : n+1+3*n^2 ≤ 4*n^2 := by nlinarith
  calc
    _ ≤ (n : ℝ)*(n : ℝ)^n*((n : ℝ)^3)^(n^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfact hn0.le)
        (pow_le_pow_left₀ (by positivity) hbase _) (by positivity) (by positivity)
    _ = (n : ℝ)^(n+1+3*n^2) := by rw [pow_add, pow_add, pow_mul]; ring
    _ ≤ (n : ℝ)^(4*n^2) := pow_le_pow_right₀ hn1 hexponent
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn0]
      congr 1
      push_cast
      ring

/-- A convenient exponential coefficient bound for later integral
Taylor representatives. -/
theorem coefficient_bound_of_hermite_values_exp {n : ℕ} (hn : 4 ≤ n)
    (z : Fin n → ℂ) (hinj : Function.Injective z)
    (hz : ∀ i, Laguerre.Hermite.hermiteValue (z i) n = 0)
    (P : ℂ[X]) (hdegree : P.natDegree < n) {M : ℝ} (hM : 0 ≤ M)
    (hvalues : ∀ i, ‖P.eval (z i)‖ ≤ M) (k : Fin n) :
    ‖P.coeff k.val‖ ≤ Real.exp (4*(n : ℝ)^2*Real.log n)*M :=
  (coefficient_bound_of_hermite_values (by omega) z hinj hz P hdegree hvalues k).trans
    (mul_le_mul_of_nonneg_right (hermite_interpolation_factor_le_exp hn) hM)

end Laguerre.Interpolation
