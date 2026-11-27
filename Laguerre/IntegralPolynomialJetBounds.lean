import Laguerre.IntegralPolynomialJets

/-!
# Analytic bounds from integral polynomial coefficients

The common Hermite disk and its proved root bound turn a coefficient-height
bound into the uniform bound used in the imaginary quadratic argument.
The sharper matrix-perturbation estimate is unnecessary for this step:
`|t(v)| < n^(2n+1)` still leaves enough room in the stated exponential
budget because the degree in the root coordinate is less than `n`.
-/

noncomputable section
namespace Laguerre.Interpolation
open Polynomial Finset Set Complex
open scoped Topology

namespace WeightedJetPolynomial
variable {n D : ℕ} (P : WeightedJetPolynomial n D)

theorem norm_cleared_le {f : ℂ → ℂ} {v : ℂ} {H T : ℝ}
    (hH : 0≤H) (hT : 1≤T) (hcoeff : ∀ i j, |(P.coefficient i j:ℝ)|≤H)
    (hv : ‖v‖≤1) (hf : ‖f v‖≤T) :
    ‖P.cleared f v‖ ≤ (n:ℝ)*((D:ℝ)+1)*H*T^n := by
  have hterm (i : Fin n) (j : Fin (D+1)) :
      ‖(P.coefficient i j:ℂ)*(f v)^i.val*v^(D-(i.val+2*j.val))‖ ≤ H*T^n := by
    simp only [norm_mul, norm_pow, Complex.norm_intCast]
    have hpow : ‖f v‖^i.val ≤ T^n :=
      (pow_le_pow_left₀ (norm_nonneg _) hf _).trans
        (pow_le_pow_right₀ hT (Nat.le_of_lt i.isLt))
    have hvpow : ‖v‖^(D-(i.val+2*j.val))≤1 := pow_le_one₀ (norm_nonneg _) hv
    calc
      _ ≤ (H*T^n)*1 := mul_le_mul
        (mul_le_mul (hcoeff i j) hpow (by positivity) hH)
        hvpow (by positivity) (by positivity)
      _ = _ := mul_one _
  unfold cleared
  calc
    _ ≤ ∑ i, ‖∑ j, (P.coefficient i j:ℂ)*(f v)^i.val*v^(D-(i.val+2*j.val))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin (D+1), H*T^n := by
      apply sum_le_sum
      intro i hi
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j hj => hterm i j))
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]; ring

theorem norm_clearedOdd_le {f : ℂ → ℂ} {v : ℂ} {H T : ℝ}
    (hH : 0≤H) (hT : 1≤T) (hcoeff : ∀ i j, |(P.coefficient i j:ℝ)|≤H)
    (hv : ‖v‖≤1) (hf : ‖f v‖≤T) (hfn : ‖f (-v)‖≤T) :
    ‖P.clearedOdd f v‖ ≤ (n:ℝ)*((D:ℝ)+1)*H*T^n := by
  have h₁ := P.norm_cleared_le hH hT hcoeff hv hf
  have h₂ := P.norm_cleared_le hH hT hcoeff (by simpa using hv) hfn
  rw [clearedOdd, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have h := norm_sub_le (P.cleared f v) (P.cleared f (-v))
  linarith

/-- A bound for the actual odd part on a parameter circle. No cancellation
is needed on the circle, since the parameter is nonzero there. -/
theorem norm_oddPart_le {f : ℂ → ℂ} {v : ℂ} {H T ρ : ℝ}
    (hH : 0≤H) (hT : 1≤T) (hcoeff : ∀ i j, |(P.coefficient i j:ℝ)|≤H)
    (hρ : 0<ρ) (hρ1 : ρ≤1) (hv : ‖v‖=ρ)
    (hf : ‖f v‖≤T) (hfn : ‖f (-v)‖≤T) :
    ‖P.oddPart f v‖ ≤ (n:ℝ)*((D:ℝ)+1)*H*T^n*(ρ⁻¹)^D := by
  have hv0 : v≠0 := by intro hz; simp [hz] at hv; linarith
  rw [oddPart, regularizedOddQuotient_of_ne _ _ hv0, norm_div, norm_pow, hv]
  calc
    _ ≤ ((n:ℝ)*((D:ℝ)+1)*H*T^n)/ρ^D :=
      div_le_div_of_nonneg_right (P.norm_clearedOdd_le hH hT hcoeff (hv ▸ hρ1) hf hfn)
        (by positivity)
    _ = _ := by rw [div_eq_mul_inv, inv_pow]

end WeightedJetPolynomial

/-- The coarse numerical bound that results from the proved Hermite root
estimate and a weighted degree of `2*n^2`. -/
def integralOddPartBound (n : ℕ) (H : ℝ) : ℝ :=
  3*(n:ℝ)^3*H*(n:ℝ)^((2*n+1)*n)*((oddPartRadius n)⁻¹)^(2*n^2)

theorem integralOddPartBound_le {n : ℕ} (hn : 4≤n) {H : ℝ} (hH0 : 0≤H)
    (hH : H≤Real.exp (80*(n:ℝ)^4*Real.log n)) :
    integralOddPartBound n H≤Real.exp (90*(n:ℝ)^4*Real.log n) := by
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hn1 : (1:ℝ)≤n := by linarith
  have hlog : 0≤Real.log n := Real.log_nonneg hn1
  have hrad : (oddPartRadius n)⁻¹≤(n:ℝ)^8 := by
    have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) hn' 6
    norm_num at h6
    unfold oddPartRadius
    rw [inv_inv, show (8:ℕ)=2+6 from rfl, pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg (n:ℝ))]
  have hcount : 3*(n:ℝ)^3≤(n:ℝ)^4 := by
    nlinarith [mul_nonneg (pow_nonneg hn0.le 3) (show 0≤(n:ℝ)-3 by linarith)]
  have hρ0 : 0≤(oddPartRadius n)⁻¹ := by unfold oddPartRadius; positivity
  have hmajor : integralOddPartBound n H ≤
      Real.exp (80*(n:ℝ)^4*Real.log n)*(n:ℝ)^(4+(2*n+1)*n+8*(2*n^2)) := by
    unfold integralOddPartBound
    have hh₁ := mul_le_mul hcount hH hH0 (show 0≤(n:ℝ)^4 by positivity)
    have hh₂ := mul_le_mul_of_nonneg_right hh₁
      (show 0≤(n:ℝ)^((2*n+1)*n) by positivity)
    have hh₃ := mul_le_mul hh₂ (pow_le_pow_left₀ hρ0 hrad (2*n^2))
      (pow_nonneg hρ0 _) (show 0≤(n:ℝ)^4*Real.exp
        (80*(n:ℝ)^4*Real.log n)*(n:ℝ)^((2*n+1)*n) by positivity)
    convert! hh₃ using 1
    simp only [pow_add, pow_mul]
    ring
  apply hmajor.trans
  have hpow : (n:ℝ)^(4+(2*n+1)*n+8*(2*n^2)) =
      Real.exp ((4+(2*n+1)*n+8*(2*n^2):ℕ)*Real.log n) := by
    rw [Real.exp_nat_mul, Real.exp_log hn0]
  rw [hpow, ←Real.exp_add, Real.exp_le_exp]
  have hnum : (4+(2*n+1)*n+8*(2*n^2):ℕ) ≤ 10*n^4 := by
    have hsq : 16≤n^2 := by nlinarith
    have hlin : n≤n^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (n^2) hsq]
  have hnum' : ((4+(2*n+1)*n+8*(2*n^2):ℕ):ℝ)≤10*(n:ℝ)^4 := by
    exact_mod_cast hnum
  nlinarith [mul_le_mul_of_nonneg_right hnum' hlog]

namespace WeightedJetPolynomial
variable {n : ℕ} (P : WeightedJetPolynomial n (2*n^2))

/-- Actual Hermite branches and integral coefficient heights imply the
uniform circle bound required by the imaginary quadratic norm argument. -/
theorem actual_oddPart_bound (hn : 4≤n) {z : ℂ} (f : HermiteDiskBranch n z)
    {H : ℝ} (hH0 : 0≤H) (hH : H≤Real.exp (80*(n:ℝ)^4*Real.log n))
    (hcoeff : ∀ i j, |(P.coefficient i j:ℝ)|≤H)
    {v : ℂ} (hv : v ∈ Metric.sphere (0:ℂ) (oddPartRadius n)) :
    ‖P.oddPart f.value v‖≤Real.exp (90*(n:ℝ)^4*Real.log n) := by
  have hn2 : 2≤n := by omega
  have hρ : 0<oddPartRadius n := by unfold oddPartRadius; positivity
  have hρD := oddPartRadius_lt_hermite_disk hn2
  have hvnorm : ‖v‖=oddPartRadius n := by simpa using hv
  have hρ1 : oddPartRadius n≤1 := by
    have hden : 1/((n:ℝ)+1)≤1 := by apply (div_le_iff₀ (by positivity)).mpr; simp
    exact hρD.le.trans hden
  have hvD : v ∈ hermiteBranchDisk n := mem_hermiteBranchDisk_iff.mpr (hvnorm ▸ hρD)
  have hT : 1≤(n:ℝ)^(2*n+1) := one_le_pow₀ (by exact_mod_cast (show 1≤n by omega))
  have hf := (hermiteScaling_root_norm_lt_power hn2 (hvnorm ▸ hρ1) (f.isRoot v hvD)).le
  have hfn := (hermiteScaling_root_norm_lt_power hn2 (by simpa using hvnorm ▸ hρ1)
    (f.isRoot (-v) (neg_mem_hermiteBranchDisk hvD))).le
  have hraw := P.norm_oddPart_le hH0 hT hcoeff hρ hρ1 hvnorm hf hfn
  have hcount : (n:ℝ)*((2*n^2:ℕ)+1)≤3*(n:ℝ)^3 := by
    push_cast
    have hn' : (4:ℝ)≤n := by exact_mod_cast hn
    nlinarith [mul_nonneg (show (0:ℝ)≤n by positivity)
      (show 0≤(n:ℝ)^2-1 by nlinarith)]
  apply hraw.trans
  apply le_trans _ (integralOddPartBound_le hn hH0 hH)
  unfold integralOddPartBound
  rw [←pow_mul]
  gcongr

end WeightedJetPolynomial
end Laguerre.Interpolation
