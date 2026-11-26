import Laguerre.Pade
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# A finite exponential Padé remainder

Truncation at degree `n+r` suffices. The resulting tail vanishes through degree
`n+r`, and each coefficient at `j` becomes an integer after multiplication by
`j!`. Evaluation at a root is therefore a finite identity.
-/

namespace Laguerre

open Polynomial Finset

/-- The integral-coefficient condition for an exponential generating function. -/
def FactorialIntegral (F : ℚ[X]) : Prop :=
  ∀ j, ∃ z : ℤ, (z : ℚ) = (j.factorial : ℚ) * F.coeff j

private theorem factorialIntegral_mul {F G : ℚ[X]} (hF : FactorialIntegral F)
    (hG : FactorialIntegral G) : FactorialIntegral (F*G) := by
  classical
  choose f hf using hF
  choose g hg using hG
  intro j
  refine ⟨∑ ij ∈ antidiagonal j, ((j.choose ij.2 : ℕ) : ℤ) * f ij.1 * g ij.2, ?_⟩
  push_cast
  rw [coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,k⟩ hik
  obtain rfl : i+k = j := mem_antidiagonal.mp hik
  have hc := congrArg (fun l : ℕ => (l : ℚ)) (Nat.add_choose_mul_factorial_mul_factorial i k)
  push_cast at hc
  rw [hf, hg, ← hc]; ring

private theorem factorialIntegral_sub {F G : ℚ[X]} (hF : FactorialIntegral F)
    (hG : FactorialIntegral G) : FactorialIntegral (F-G) := by
  intro j
  obtain ⟨a,ha⟩ := hF j
  obtain ⟨b,hb⟩ := hG j
  exact ⟨a-b, by push_cast; rw [coeff_sub,mul_sub,ha,hb]⟩

private theorem expTaylor_coeff (k j : ℕ) :
    (expTaylor ℚ k).coeff j = if j ≤ k then (j.factorial : ℚ)⁻¹ else 0 := by
  by_cases h : j ≤ k
  · simp [expTaylor, coeff_monomial, h, show j < k+1 by omega]
  · simp [expTaylor, coeff_monomial, h, show ¬j < k+1 by omega]

private theorem expTaylor_factorialIntegral (k : ℕ) : FactorialIntegral (expTaylor ℚ k) := by
  intro j
  by_cases h : j ≤ k
  · exact ⟨1, by simp [expTaylor_coeff,h,Nat.factorial_ne_zero]⟩
  · exact ⟨0, by simp [expTaylor_coeff,h]⟩

private theorem rising_natCast (s k : ℕ) :
    rising (s : ℚ) k = (s.ascFactorial k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, Nat.ascFactorial_succ, ih]
    push_cast; ring

private theorem normalized_H_coeff (n r j : ℕ) (hj : j ≤ n) :
    (j.factorial : ℚ) * (C (n.factorial : ℚ)⁻¹ * H n ((r:ℚ)+1)).coeff j =
      ((r+(n-j)).choose (n-j) : ℚ) := by
  rw [coeff_C_mul, coeff_H]
  rw [show (r:ℚ)+1 = ((r+1 : ℕ) : ℚ) by push_cast; rfl, rising_natCast,
    Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast
  have hf := congrArg (fun a : ℕ => (a : ℚ)) (Nat.choose_mul_factorial_mul_factorial hj)
  push_cast at hf
  field_simp
  linear_combination ((r+(n-j)).choose (n-j) : ℚ) * hf

/-- Normalize the unreflected member by its degree factorial. -/
private noncomputable def normalizedH (n r : ℕ) : ℚ[X] := C (n.factorial : ℚ)⁻¹ * H n ((r:ℚ)+1)

private theorem normalizedH_factorialIntegral (n r : ℕ) : FactorialIntegral (normalizedH n r) := by
  intro j
  by_cases hj : j ≤ n
  · exact ⟨(r+(n-j)).choose (n-j), by simpa only [Int.cast_natCast, normalizedH] using (normalized_H_coeff n r j hj).symm⟩
  · exact ⟨0, by simp [normalizedH, coeff_C_mul, Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]⟩

private theorem reflect_coeff (F : ℚ[X]) (j : ℕ) :
    (F.comp (-X)).coeff j = (-1 : ℚ)^j * F.coeff j := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => simp [add_comp, coeff_add, hf, hg, mul_add]
  | monomial n a =>
    have he : (-X : ℚ[X])^n = C ((-1 : ℚ)^n)*X^n := by
      rw [map_pow, ← mul_pow]; simp
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, he,
      ← mul_assoc, ← map_mul]
    simp only [coeff_C_mul_X_pow]
    by_cases hj : j = n
    · subst j; simp [mul_comm]
    · simp only [if_neg hj, mul_zero]

private theorem factorialIntegral_reflect {F : ℚ[X]} (hF : FactorialIntegral F) :
    FactorialIntegral (F.comp (-X)) := by
  intro j
  obtain ⟨z,hz⟩ := hF j
  exact ⟨(-1)^j*z, by push_cast; rw [reflect_coeff, hz]; ring⟩

/-- A finite remainder for the Padé pair. The low Taylor coefficients vanish. -/
noncomputable def padeResidual (n r : ℕ) : ℚ[X] :=
  (normalizedH n r).comp (-X) * expTaylor ℚ (n+r) - normalizedH r n

theorem padeResidual_factorialIntegral (n r : ℕ) : FactorialIntegral (padeResidual n r) :=
  factorialIntegral_sub (factorialIntegral_mul (factorialIntegral_reflect
    (normalizedH_factorialIntegral n r)) (expTaylor_factorialIntegral (n+r)))
    (normalizedH_factorialIntegral r n)

private theorem jet_from_first_order (A U T : ℚ[X]) (k : ℕ) (hA : A.coeff 0 ≠ 0)
    (hzero : T.coeff 0 = 0) (hd : X^k ∣ A * derivative T - U*T) : X^(k+1) ∣ T := by
  induction k with
  | zero => simpa [X_dvd_iff] using hzero
  | succ k ih =>
    have hT : X^(k+1) ∣ T := ih ((pow_dvd_pow X (by omega : k ≤ k+1)).trans hd)
    have hprod : X^(k+1) ∣ A*derivative T := by
      simpa only [sub_add_cancel] using dvd_add hd (dvd_mul_of_dvd_right hT U)
    have hc : IsCoprime (X^(k+1)) A :=
      (irreducible_X.coprime_iff_not_dvd.mpr (fun h => hA (X_dvd_iff.mp h))).pow_left
    have hder : X^(k+1) ∣ derivative T := hc.dvd_of_dvd_mul_left hprod
    apply X_pow_dvd_iff.mpr; intro j hj
    cases j with
    | zero => exact hzero
    | succ j =>
      have h := X_pow_dvd_iff.mp hder j (by omega)
      rw [coeff_derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (by positivity)

private theorem expTaylor_derivative_error (k : ℕ) :
    X^k ∣ derivative (expTaylor ℚ k) - expTaylor ℚ k := by
  apply X_pow_dvd_iff.mpr; intro j hj
  simp only [coeff_sub, coeff_derivative, expTaylor_coeff, if_pos (by omega : j+1 ≤ k),
    if_pos hj.le, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  field_simp; ring

private theorem normalizedH_const (n r : ℕ) :
    (normalizedH n r).coeff 0 = ((r+n).choose n : ℚ) := by
  simpa only [normalizedH, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero] using
    normalized_H_coeff n r 0 (Nat.zero_le _)

/-- Order of vanishing `n+r+1` without extending the truncated exponential
to an infinite power series. -/
theorem padeResidual_jet (n r : ℕ) : X^(n+r+1) ∣ padeResidual n r := by
  let P := (padeP n r).map (Int.castRingHom ℚ)
  let Q := (padeQ n r).map (Int.castRingHom ℚ)
  let A := (normalizedH n r).comp (-X)
  let B := normalizedH r n
  let T := expTaylor ℚ (n+r)
  have hA : A = C (n.factorial : ℚ)⁻¹ * P := by
    simp [A,P,normalizedH,padeP, Polynomial.map_comp,mul_comp]
  have hB : B = C (r.factorial : ℚ)⁻¹ * Q := by
    simp [B,Q,normalizedH,padeQ]
  have hw := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) (pade_wronskian n r)
  change (padeWronskian n r).map _ = (C ((-1 : ℤ)^(n+1)) * X^(n+r)).map _ at hw
  simp only [padeWronskian, Polynomial.map_sub, Polynomial.map_mul, ← derivative_map,
    Polynomial.map_pow, map_C, map_X] at hw
  have hW : X^(n+r) ∣ A * derivative B - derivative A * B - A*B := by
    refine ⟨C (n.factorial : ℚ)⁻¹ * C (r.factorial : ℚ)⁻¹ *
        C ((Int.castRingHom ℚ) ((-1 : ℤ)^(n+1))), ?_⟩
    rw [hA,hB]; simp only [derivative_mul, derivative_C, zero_mul, zero_add]
    dsimp only [P,Q]
    linear_combination C (n.factorial : ℚ)⁻¹ * C (r.factorial : ℚ)⁻¹ * hw
  have hA0 : A.coeff 0 = ((r+n).choose n : ℚ) := by simp [A,reflect_coeff,normalizedH_const]
  have hB0 : B.coeff 0 = ((r+n).choose n : ℚ) := by
    rw [show B = normalizedH r n from rfl, normalizedH_const]
    norm_cast
    rw [Nat.add_comm]
    exact Nat.choose_symm_add
  change X^(n+r+1) ∣ A*T-B
  apply jet_from_first_order A (derivative A + A) _ (n+r)
    (by rw [hA0]; exact_mod_cast (Nat.choose_pos (by omega : n ≤ r+n)).ne')
  · simp [coeff_sub, mul_coeff_zero, T, expTaylor_coeff, hA0, hB0]
  · have hrel : A*derivative (A*T-B) - (derivative A+A)*(A*T-B) =
        A^2*(derivative T-T) - (A*derivative B-derivative A*B-A*B) := by
      simp only [derivative_sub, derivative_mul]; ring
    rw [hrel]
    exact dvd_sub (dvd_mul_of_dvd_right (expTaylor_derivative_error _) _) hW

section LocalTail
variable {K : Type*} [Field K] [CharZero K]

private theorem factorial_coeff_norm {F : ℚ[X]} (hF : FactorialIntegral F)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (j : ℕ) :
    v (algebraMap ℚ K (F.coeff j)) ≤ (v (j.factorial : K))⁻¹ := by
  obtain ⟨z,hz⟩ := hF j
  have hz' := congrArg (algebraMap ℚ K) hz
  simp only [map_intCast, map_mul, map_natCast] at hz'
  have hh : v (j.factorial : K) * v (algebraMap ℚ K (F.coeff j)) ≤ 1 := by
    rw [← map_mul, ← hz']
    exact hv.apply_intCast_le_one
  have hn : 0 < v (j.factorial : K) := v.pos_iff.mpr (by exact_mod_cast Nat.factorial_ne_zero j)
  rw [← one_div]
  apply (le_div_iff₀ hn).mpr
  simpa [mul_comm] using hh

private theorem nonarch_aeval_bound (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (F : ℚ[X]) (x : K) {M : ℝ}
    (h : ∀ j ≤ F.natDegree, v (algebraMap ℚ K (F.coeff j))*(v x)^j ≤ M) :
    v (aeval x F) ≤ M := by
  rw [aeval_eq_sum_range]
  simp only [Algebra.smul_def]
  obtain ⟨j,hj,hmax⟩ := hv.finset_image_add_of_nonempty
    (fun j => algebraMap ℚ K (F.coeff j) * x^j) (nonempty_range_add_one (n := F.natDegree))
  apply hmax.trans
  rw [map_mul,map_pow]
  exact h j (by simpa using hj)

/-- In the small disk a residual vanishing through degree `L` is bounded by
its first possible order. The factorial estimate can be supplied by Legendre's
formula for a normalized `p`-adic absolute value. -/
theorem factorialIntegral_tail_bound (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {c : ℝ} (hc : 0 ≤ c) (hfac : ∀ j : ℕ, 0 < j → (v (j.factorial : K))⁻¹ ≤ c^(j-1))
    {F : ℚ[X]} (hF : FactorialIntegral F) (L : ℕ) (hjet : X^(L+1) ∣ F)
    (x : K) (hx : c * v x ≤ 1) :
    v (aeval x F) ≤ (v x)^(L+1)*c^L := by
  apply nonarch_aeval_bound v hv
  intro j _
  by_cases hj : j < L+1
  · rw [X_pow_dvd_iff.mp hjet j hj, map_zero,map_zero,zero_mul]
    exact mul_nonneg (pow_nonneg (v.nonneg _) _) (pow_nonneg hc _)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
    have he : L+1+k-1 = L+k := by omega
    have hcoeff := (factorial_coeff_norm hF v hv (L+1+k)).trans
      (hfac _ (by omega))
    rw [he] at hcoeff
    calc
      _ ≤ c^(L+k) * (v x)^(L+1+k) := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (v.nonneg _) _)
      _ = ((v x)^(L+1)*c^L)*(c*v x)^k := by rw [pow_add, pow_add, mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (pow_nonneg (v.nonneg _) _) (pow_nonneg hc _))
        (pow_le_one₀ (mul_nonneg hc (v.nonneg _)) hx)

/-- The complementary disk estimate for a degree-`r` polynomial integral in
the divided-power basis. -/
theorem factorialIntegral_disk_bound (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {c : ℝ} (hc : 1 ≤ c) (hfac : ∀ j : ℕ, 0 < j → (v (j.factorial : K))⁻¹ ≤ c^(j-1))
    {F : ℚ[X]} (hF : FactorialIntegral F) {r : ℕ} (hr : F.natDegree ≤ r)
    (x : K) (hx : 1 ≤ c * v x) :
    v (aeval x F) ≤ (c*v x)^r := by
  apply nonarch_aeval_bound v hv
  intro j hj
  have hcoeff : v (algebraMap ℚ K (F.coeff j)) ≤ c^j := by
    have hh := factorial_coeff_norm hF v hv j
    rcases eq_or_ne j 0 with rfl | hj'
    · simpa using hh
    · exact (hh.trans (hfac j (Nat.pos_of_ne_zero hj'))).trans
        (pow_le_pow_right₀ hc (by omega))
  calc
    _ ≤ c^j*(v x)^j := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (v.nonneg _) _)
    _ = _ := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hx (hj.trans hr)

private theorem factor_out_Q (r n : ℕ) (x : K) :
    aeval x ((padeQ n r).map (Int.castRingHom ℚ)) =
      (r.factorial : K)*aeval x (normalizedH r n) := by
  simp [padeQ, normalizedH, Nat.factorial_ne_zero]

/-- The small-disk Padé bound at a root of `P`, obtained by evaluating the
finite tail and clearing the denominator `r!`. -/
theorem pade_local_small_disk (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {c : ℝ} (hc : 0 ≤ c) (hfac : ∀ j : ℕ, 0 < j → (v (j.factorial : K))⁻¹ ≤ c^(j-1))
    (n r : ℕ) (x : K) (hroot : aeval x ((padeP n r).map (Int.castRingHom ℚ)) = 0)
    (hx : c * v x ≤ 1) :
    v (aeval x ((padeQ n r).map (Int.castRingHom ℚ))) ≤
      v (r.factorial : K) * ((v x)^(n+r+1)*c^(n+r)) := by
  have hT := factorialIntegral_tail_bound v hv hc hfac (padeResidual_factorialIntegral n r)
    (n+r) (padeResidual_jet n r) x hx
  have hA : aeval x ((normalizedH n r).comp (-X)) = 0 := by
    have hnorm : (normalizedH n r).comp (-X) =
        C (n.factorial : ℚ)⁻¹ * (padeP n r).map (Int.castRingHom ℚ) := by
      simp [normalizedH, padeP, Polynomial.map_comp,mul_comp]
    rw [hnorm, map_mul, hroot, mul_zero]
  simp only [padeResidual, map_sub, map_mul, hA, zero_mul, zero_sub, AbsoluteValue.map_neg] at hT
  rw [factor_out_Q, map_mul]
  exact mul_le_mul_of_nonneg_left hT (v.nonneg _)

/-- On the complementary disk the finite polynomial `Q` itself supplies the
bound. Its divided-power coefficients are integral after normalization. -/
theorem pade_local_large_disk (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {c : ℝ} (hc : 1 ≤ c) (hfac : ∀ j : ℕ, 0 < j → (v (j.factorial : K))⁻¹ ≤ c^(j-1))
    (n r : ℕ) (x : K) (hx : 1 ≤ c*v x) :
    v (aeval x ((padeQ n r).map (Int.castRingHom ℚ))) ≤
      v (r.factorial : K)*(c*v x)^r := by
  rw [factor_out_Q, map_mul]
  apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
  apply factorialIntegral_disk_bound v hv hc hfac (normalizedH_factorialIntegral r n) _ x hx
  simp [normalizedH, natDegree_C_mul, Nat.factorial_ne_zero]

/-- The reciprocal of the convergence radius for the normalized exponential. -/
noncomputable def padeRadiusInv (p : ℕ) : ℝ := (p : ℝ) ^ (1/((p:ℝ)-1) : ℝ)

private theorem padeRadiusInv_one_le {p : ℕ} (hp : 1 < p) : 1 ≤ padeRadiusInv p := by
  have hpR : 1 < (p : ℝ) := by exact_mod_cast hp
  exact Real.one_le_rpow hpR.le (by positivity)

private theorem padeRadiusInv_pow {p : ℕ} (hp : 1 < p) : (padeRadiusInv p)^(p-1) = (p:ℝ) := by
  have hpR : 1 < (p : ℝ) := by exact_mod_cast hp
  rw [padeRadiusInv, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one, one_div_mul_cancel (by linarith : (p:ℝ)-1 ≠ 0), Real.rpow_one]

private theorem inv_factorial_norm {p : ℕ} (hp : p.Prime) (v : AbsoluteValue K ℝ)
    (hres : ∀ q : ℚ, v (algebraMap ℚ K q) = (padicNorm p q : ℝ)) (j : ℕ) :
    (v (j.factorial : K))⁻¹ = (p:ℝ)^(j.factorial.factorization p) := by
  let : Fact p.Prime := ⟨hp⟩
  have habs := hres (j.factorial : ℚ)
  rw [map_natCast] at habs
  rw [habs, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast Nat.factorial_ne_zero _),
    Rat.cast_zpow, Rat.cast_natCast, padicValRat.of_nat, zpow_neg, inv_inv,
    zpow_natCast, Nat.factorization_def _ hp]

/-- The factorial bound in the preceding local estimates for an absolute value
whose restriction to ℚ is the normalized `p`-adic absolute value. -/
theorem padic_factorial_inv_bound {p : ℕ} (hp : p.Prime) (v : AbsoluteValue K ℝ)
    (hres : ∀ q : ℚ, v (algebraMap ℚ K q) = (padicNorm p q : ℝ))
    {j : ℕ} (hj : 0 < j) :
    (v (j.factorial : K))⁻¹ ≤ (padeRadiusInv p)^(j-1) := by
  have hmem {a : ℕ} {L : List ℕ} (ha : a ∈ L) : a ≤ L.sum := by
    induction L with
    | nil => simp at ha
    | cons d L ih =>
      simp only [List.mem_cons] at ha
      rw [List.sum_cons]
      rcases ha with rfl | h <;> first | omega | exact (ih h).trans (by omega)
  have hdne := Nat.digits_ne_nil_iff_ne_zero (b := p) |>.mpr hj.ne'
  have hlast := Nat.getLast_digit_ne_zero p hj.ne'
  have hSum := hmem ((p.digits j).getLast_mem hdne)
  have hleg : (p-1)*(j.factorial.factorization p) ≤ j-1 := by
    rw [Nat.sub_one_mul_factorization_factorial hp]
    omega
  rw [inv_factorial_norm hp v hres, ← padeRadiusInv_pow hp.one_lt, ← pow_mul]
  exact pow_le_pow_right₀ (padeRadiusInv_one_le hp.one_lt) hleg

private theorem factorial_digit_identity {p : ℕ} (hp : p.Prime) (v : AbsoluteValue K ℝ)
    (hres : ∀ q : ℚ, v (algebraMap ℚ K q) = (padicNorm p q : ℝ)) (r : ℕ) :
    v (r.factorial : K)*(padeRadiusInv p)^r = (padeRadiusInv p)^(p.digits r).sum := by
  have hsum := Nat.digit_sum_le p r
  have he := inv_factorial_norm hp v hres r
  rw [← padeRadiusInv_pow hp.one_lt, ← pow_mul, Nat.sub_one_mul_factorization_factorial hp] at he
  have hn : 0 < v (r.factorial : K) := v.pos_iff.mpr (by exact_mod_cast Nat.factorial_ne_zero _)
  calc
    _ = v (r.factorial : K) * ((padeRadiusInv p)^(r-(p.digits r).sum) *
        (padeRadiusInv p)^(p.digits r).sum) := by rw [← pow_add, Nat.sub_add_cancel hsum]
    _ = _ := by rw [← he, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

/-- The elementary digit estimate. It holds for all integer bases of size at least two. -/
theorem pade_digit_bound {p : ℕ} (hp : 1 < p) (r : ℕ) :
    (padeRadiusInv p)^(p.digits r).sum ≤ (r:ℝ)+1 := by
  have hpR : 1 < (p:ℝ) := by exact_mod_cast hp
  have hrad : 0 ≤ padeRadiusInv p := (zero_le_one.trans (padeRadiusInv_one_le hp))
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    let a := r%p
    let q := r/p
    have ha : a < p := Nat.mod_lt _ (by omega)
    have haq : a+p*q = r := Nat.mod_add_div _ _
    have hai : (a:ℝ)+1 ≤ p := by exact_mod_cast ha
    have he : 0 ≤ (a:ℝ)/((p:ℝ)-1) := by positivity
    have hf : (a:ℝ)/((p:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hd : (padeRadiusInv p)^a ≤ (a:ℝ)+1 := by
      have hh := rpow_one_add_le_one_add_mul_self (s := (p:ℝ)-1) (by linarith) he hf
      rw [show 1+((p:ℝ)-1) = p by ring, div_mul_cancel₀ _ (by linarith : (p:ℝ)-1 ≠ 0)] at hh
      rw [padeRadiusInv, ← Real.rpow_mul_natCast (by positivity), one_div_mul_eq_div]
      linarith
    have hq := ih q (Nat.div_lt_self (Nat.pos_of_ne_zero hr) hp)
    rw [Nat.digits_eq_cons_digits_div hp hr, List.sum_cons, pow_add]
    change (padeRadiusInv p)^a * (padeRadiusInv p)^(p.digits q).sum ≤ _
    apply (mul_le_mul hd hq (pow_nonneg hrad _) (by positivity)).trans
    have har : (a:ℝ)+(p:ℝ)*q = r := by exact_mod_cast haq
    nlinarith [mul_le_mul_of_nonneg_right hai (Nat.cast_nonneg q : 0 ≤ (q:ℝ))]

/-- The local Padé estimate in absolute-value form, retaining the exact
digit-sum factor in both disks. -/
theorem pade_local_bound {p : ℕ} (hp : p.Prime) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v)
    (hres : ∀ q : ℚ, v (algebraMap ℚ K q) = (padicNorm p q : ℝ)) (n r : ℕ) (x : K)
    (hroot : aeval x ((padeP n r).map (Int.castRingHom ℚ)) = 0) :
    v (aeval x ((padeQ n r).map (Int.castRingHom ℚ))) ≤
      (v x)^r * (min 1 ((padeRadiusInv p)*v x))^(n+1) * (padeRadiusInv p)^(p.digits r).sum := by
  let c := padeRadiusInv p
  have hc : 1 ≤ c := padeRadiusInv_one_le hp.one_lt
  have hf : ∀ j : ℕ, 0 < j → (v (j.factorial : K))⁻¹ ≤ c^(j-1) :=
    fun _ hj => padic_factorial_inv_bound hp v hres hj
  have hd : v (r.factorial : K)*c^r = c^(p.digits r).sum := factorial_digit_identity hp v hres r
  rcases le_total (c*v x) 1 with h | h
  · rw [min_eq_right h, ← hd]
    have hb := pade_local_small_disk v hv (by positivity : 0 ≤ c) hf n r x hroot h
    apply hb.trans
    have hc' : c^n ≤ c^(n+1) := pow_le_pow_right₀ hc (by omega)
    rw [show n+r+1 = r+(n+1) by omega, pow_add, pow_add, mul_pow]
    calc
      _ = (v (r.factorial : K) * ((v x)^r*(v x)^(n+1))*c^r) * c^n := by ring
      _ ≤ (v (r.factorial : K) * ((v x)^r*(v x)^(n+1))*c^r) * c^(n+1) := by
        gcongr
      _ = _ := by ring
  · rw [min_eq_left h, one_pow, mul_one, ← hd]
    have hb := pade_local_large_disk v hv hc hf n r x h
    rw [mul_pow] at hb
    exact hb.trans_eq (by ring)

end LocalTail
end Laguerre
