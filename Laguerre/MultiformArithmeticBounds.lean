import Laguerre.MultiformAnalyticBounds

/-!
# Arithmetic bounds for multiform auxiliary polynomials

Invariant differentiation is defined over an arbitrary coefficient ring and
commutes with coefficient maps. Integer polynomials evaluated at rational
coordinates have an explicit common denominator determined by coordinate
degrees. This yields a quantitative lower bound for every nonzero evaluation,
including the mixed derivatives used in the general zero estimate.
-/

noncomputable section
namespace Laguerre
open scoped BigOperators

/-- Invariant derivation over an arbitrary coefficient semiring. -/
def invariantDerivOver {R : Type*} [CommSemiring R] {r : ℕ}
    (v : Fin (r + 1) → R) (P : MvPolynomial (Fin (r + 1)) R) :
    MvPolynomial (Fin (r + 1)) R :=
  MvPolynomial.C (v 0) * MvPolynomial.pderiv 0 P +
    ∑ i : Fin r, MvPolynomial.C (v i.succ) * MvPolynomial.X i.succ *
      MvPolynomial.pderiv i.succ P

/-- Mixed invariant differentiation over an arbitrary coefficient semiring. -/
def applyInvariantDerivsOver {R : Type*} [CommSemiring R] {r q : ℕ}
    (w : Fin q → Fin (r + 1) → R) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) R) : MvPolynomial (Fin (r + 1)) R :=
  (List.finRange q).foldr (fun k Q => (invariantDerivOver (w k))^[t k] Q) P

@[simp] theorem invariantDerivOver_complex {r : ℕ}
    (v : Fin (r + 1) → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ) :
    invariantDerivOver v P = Work.BW.derC v P := rfl

@[simp] theorem applyInvariantDerivsOver_complex {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℂ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) :
    applyInvariantDerivsOver w t P = Work.BW.applyW w t P := rfl

/-- Coefficient maps commute with invariant differentiation. -/
theorem map_invariantDerivOver {R S : Type*} [CommSemiring R] [CommSemiring S]
    {r : ℕ} (f : R →+* S) (v : Fin (r + 1) → R)
    (P : MvPolynomial (Fin (r + 1)) R) :
    MvPolynomial.map f (invariantDerivOver v P) =
      invariantDerivOver (fun i => f (v i)) (MvPolynomial.map f P) := by
  classical
  simp only [invariantDerivOver, map_add, map_mul,
    map_sum, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.pderiv_map]

/-- Coefficient maps commute with every mixed invariant derivative. -/
theorem map_applyInvariantDerivsOver {R S : Type*} [CommSemiring R] [CommSemiring S]
    {r q : ℕ} (f : R →+* S) (w : Fin q → Fin (r + 1) → R) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) R) :
    MvPolynomial.map f (applyInvariantDerivsOver w t P) =
      applyInvariantDerivsOver (fun k i => f (w k i)) t (MvPolynomial.map f P) := by
  have hit (v : Fin (r + 1) → R) (m : ℕ) (Q : MvPolynomial (Fin (r + 1)) R) :
      MvPolynomial.map f ((invariantDerivOver v)^[m] Q) =
        (invariantDerivOver (fun i => f (v i)))^[m] (MvPolynomial.map f Q) := by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_invariantDerivOver, ih]
  unfold applyInvariantDerivsOver
  induction List.finRange q with
  | nil => rfl
  | cons k L ih => simp only [List.foldr_cons, hit, ih]

/-- Clearing each rational coordinate denominator to the corresponding degree
clears the value of an integer polynomial. -/
theorem denominator_mul_eval₂_eq_intCast
    {σ K : Type*} [Fintype σ] [Field K] [CharZero K]
    (P : MvPolynomial σ ℤ) (D : σ → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (a : σ → ℤ) (b : σ → ℕ) (hb : ∀ i, 0 < b i) :
    (∏ i, (b i : K) ^ D i) *
      MvPolynomial.eval₂ (Int.castRingHom K) (fun i => (a i : K) / (b i : K)) P =
      ((∑ d ∈ P.support, P.coeff d * ∏ i, a i ^ d i * (b i : ℤ) ^ (D i - d i) : ℤ) : K) := by
  classical
  rw [MvPolynomial.eval₂_eq', Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have heq : (∏ i, (b i : K) ^ D i) * (∏ i, ((a i : K) / (b i : K)) ^ d i) =
      ∏ i, (a i : K) ^ d i * (b i : K) ^ (D i - d i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hdi : d i ≤ D i := (MvPolynomial.monomial_le_degreeOf i hd).trans (hdeg i)
    have hbnz : (b i : K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hb i))
    have hp : (b i : K) ^ D i = (b i : K) ^ d i * (b i : K) ^ (D i - d i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [div_pow, hp]
    field_simp
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
  change (∏ i, (b i : K) ^ D i) *
    (((P.coeff d : ℤ) : K) * ∏ i, ((a i : K) / (b i : K)) ^ d i) = _
  calc
    _ = ((P.coeff d : ℤ) : K) *
        ((∏ i, (b i : K) ^ D i) * (∏ i, ((a i : K) / (b i : K)) ^ d i)) := by ring
    _ = _ := by rw [heq]

/-- An explicit positive common denominator gives a reciprocal lower bound
for a nonzero rational evaluation of an integer polynomial. -/
theorem norm_eval₂_rat_ge_inv_denominator
    {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℤ) (D : σ → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (a : σ → ℤ) (b : σ → ℕ) (hb : ∀ i, 0 < b i)
    (hne : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (a i : ℂ) / (b i : ℂ)) P ≠ 0) :
    (∏ i, (b i : ℝ) ^ D i)⁻¹ ≤
      ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (a i : ℂ) / (b i : ℂ)) P‖ := by
  classical
  let c : ℤ := ∑ d ∈ P.support, P.coeff d * ∏ i, a i ^ d i * (b i : ℤ) ^ (D i - d i)
  have hc := denominator_mul_eval₂_eq_intCast (K := ℂ) P D hdeg a b hb
  have hpos : 0 < ∏ i, (b i : ℝ) ^ D i := by
    exact Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast hb i) _)
  have hden : (∏ i, (b i : ℂ) ^ D i) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt (hb i))))
  have hcz : c ≠ 0 := by
    intro h
    have hc0 : (c : ℂ) = 0 := by simp [h]
    exact (mul_ne_zero hden hne) (hc.trans hc0)
  have hc1 : (1 : ℝ) ≤ ‖(c : ℂ)‖ := by
    have hz : (1 : ℤ) ≤ |c| := Int.one_le_abs hcz
    simpa only [Complex.norm_intCast] using (show (1 : ℝ) ≤ |(c : ℝ)| by exact_mod_cast hz)
  have hn : 1 ≤ (∏ i, (b i : ℝ) ^ D i) *
      ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (a i : ℂ) / (b i : ℂ)) P‖ := by
    have := congrArg norm hc
    simp only [norm_mul, norm_prod, norm_pow, norm_natCast] at this
    exact this.symm ▸ hc1
  rw [← one_div]
  exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hn)

/-- A positive rational number raised to an arbitrary integer power has a
uniform denominator `(a*b)^|s|`. -/
theorem rational_zpow_eq_intCast_div {K : Type*} [Field K] [CharZero K]
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (s : ℤ) :
    ∃ c : ℤ, ((a : K) / (b : K)) ^ s = (c : K) / ((a * b : ℕ) : K) ^ s.natAbs := by
  have ha0 : (a : K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hb0 : (b : K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  cases s with
  | ofNat n =>
      refine ⟨(a ^ (n + n) : ℕ), ?_⟩
      simp only [Int.natAbs_natCast, Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast,
        Int.cast_pow, Int.cast_mul, Nat.cast_pow, Nat.cast_mul, mul_pow, div_pow, pow_add]
      field_simp
  | negSucc n =>
      refine ⟨(b ^ ((n + 1) + (n + 1)) : ℕ), ?_⟩
      simp only [Int.natAbs_negSucc, zpow_negSucc, Int.cast_natCast, Int.cast_pow, Int.cast_mul, Nat.cast_pow,
        Nat.cast_mul, mul_pow, div_pow, pow_add, pow_one]
      field_simp
      simp only [pow_succ]
      ring

/-- A signed integer orbit in the additive/multiplicative coordinate group. -/
def rationalOrbitPoint {K : Type*} [Field K] {r : ℕ}
    (a b : Fin r → ℕ) (s : ℤ) : Fin (r + 1) → K :=
  Fin.cons (s : K) (fun i => ((a i : K) / (b i : K)) ^ s)

/-- A common denominator at a signed orbit point, for the given coordinate degrees. -/
def rationalOrbitDenominator {r : ℕ} (a b : Fin r → ℕ) (s : ℤ)
    (D : Fin (r + 1) → ℕ) : ℕ :=
  ∏ i, (a i * b i) ^ (s.natAbs * D i.succ)

/-- Every integer-polynomial evaluation at a signed rational orbit point has
the stated explicit common denominator. -/
theorem denominator_mul_eval₂_rationalOrbit_intCast
    {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (P : MvPolynomial (Fin (r + 1)) ℤ) (D : Fin (r + 1) → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (s : ℤ) :
    ∃ c : ℤ, (rationalOrbitDenominator a b s D : K) *
      MvPolynomial.eval₂ (Int.castRingHom K) (rationalOrbitPoint a b s) P = (c : K) := by
  classical
  choose c hc using fun i => rational_zpow_eq_intCast_div (K := K) (a i) (b i) (ha i) (hb i) s
  let num : Fin (r + 1) → ℤ := Fin.cons s c
  let den : Fin (r + 1) → ℕ := Fin.cons 1 (fun i => (a i * b i) ^ s.natAbs)
  have hden (i) : 0 < den i := by
    refine Fin.cases (by norm_num [den]) (fun j => ?_) i
    exact pow_pos (Nat.mul_pos (ha j) (hb j)) _
  have hpoint : (fun i => (num i : K) / (den i : K)) = rationalOrbitPoint a b s := by
    funext i
    refine Fin.cases (by simp [num, den, rationalOrbitPoint]) (fun j => ?_) i
    simpa only [num, den, rationalOrbitPoint, Fin.cons_succ, Nat.cast_pow] using (hc j).symm
  have hdeneq : (∏ i, (den i : K) ^ D i) = (rationalOrbitDenominator a b s D : K) := by
    rw [Fin.prod_univ_succ]
    simp only [den, Fin.cons_zero, Fin.cons_succ, Nat.cast_one, one_pow, one_mul,
      rationalOrbitDenominator, Nat.cast_prod, Nat.cast_pow, pow_mul]
  refine ⟨∑ d ∈ P.support, P.coeff d * ∏ i, num i ^ d i * (den i : ℤ) ^ (D i - d i), ?_⟩
  simpa only [hpoint, hdeneq] using denominator_mul_eval₂_eq_intCast (K := K) P D hdeg num den hden

/-- The explicit orbit denominator is positive. -/
theorem rationalOrbitDenominator_pos {r : ℕ} (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (s : ℤ) (D : Fin (r + 1) → ℕ) :
    0 < rationalOrbitDenominator a b s D := by
  exact Finset.prod_pos (fun i _ => pow_pos (Nat.mul_pos (ha i) (hb i)) _)

/-- Every nonzero evaluation at a signed rational orbit point is separated from
zero by the reciprocal of its explicit common denominator. -/
theorem norm_eval₂_rationalOrbit_ge_inv_denominator {r : ℕ}
    (P : MvPolynomial (Fin (r + 1)) ℤ) (D : Fin (r + 1) → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (s : ℤ)
    (hne : MvPolynomial.eval₂ (Int.castRingHom ℂ) (rationalOrbitPoint a b s) P ≠ 0) :
    (rationalOrbitDenominator a b s D : ℝ)⁻¹ ≤
      ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (rationalOrbitPoint a b s) P‖ := by
  obtain ⟨c, hc⟩ := denominator_mul_eval₂_rationalOrbit_intCast (K := ℂ) P D hdeg a b ha hb s
  have hpos : (0 : ℝ) < rationalOrbitDenominator a b s D := by
    exact_mod_cast rationalOrbitDenominator_pos a b ha hb s D
  have hden : (rationalOrbitDenominator a b s D : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (rationalOrbitDenominator_pos a b ha hb s D))
  have hcz : c ≠ 0 := by
    intro h
    have hc0 : (c : ℂ) = 0 := by simp [h]
    exact (mul_ne_zero hden hne) (hc.trans hc0)
  have hc1 : (1 : ℝ) ≤ ‖(c : ℂ)‖ := by
    simpa only [Complex.norm_intCast] using
      (show (1 : ℝ) ≤ |(c : ℝ)| by exact_mod_cast Int.one_le_abs hcz)
  have hn : 1 ≤ (rationalOrbitDenominator a b s D : ℝ) *
      ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (rationalOrbitPoint a b s) P‖ := by
    have := congrArg norm hc
    simp only [norm_mul, norm_natCast] at this
    exact this.symm ▸ hc1
  rw [← one_div]
  exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hn)

/-- Bounded integer entries bound the projective logarithmic height of a row. -/
theorem int_vector_logHeight_le_log_bound {ι : Type*} [Fintype ι]
    (z : ι → ℤ) {C : ℝ} (hC : 1 ≤ C) (hz : ∀ i, |(z i : ℝ)| ≤ C) :
    Height.logHeight (fun i => (z i : ℚ)) ≤ Real.log C := by
  let x : ι → NumberField.RingOfIntegers ℚ := fun i => Rat.ringOfIntegersEquiv.symm (z i)
  have hx (i) (v : NumberField.InfinitePlace ℚ) : v (x i : ℚ) ≤ C := by
    simpa only [x, Rat.ringOfIntegersEquiv_symm_apply_coe, Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_intCast]
      using hz i
  simpa only [x, Rat.ringOfIntegersEquiv_symm_apply_coe, Module.finrank_self, Nat.cast_one, one_mul]
    using Work.BW.logHeight_le_of_place_le x hC hx

/-- A common denominator may be discarded when bounding a rational row's
projective height by its cleared integer entries. -/
theorem rational_logHeight_le_of_cleared_coefficients {ι : Type*} [Fintype ι]
    (x : ι → ℚ) (Q : ℚ) (hQ : Q ≠ 0) (z : ι → ℤ)
    (hclear : ∀ i, Q * x i = (z i : ℚ))
    {C : ℝ} (hC : 1 ≤ C) (hz : ∀ i, |(z i : ℝ)| ≤ C) :
    Height.logHeight x ≤ Real.log C := by
  have heq : Q • x = fun i => (z i : ℚ) := funext hclear
  rw [← Height.logHeight_smul_eq_logHeight x hQ, heq]
  exact int_vector_logHeight_le_log_bound z hC hz

/-- Exponential form of the common-denominator projective row-height bound. -/
theorem rational_logHeight_le_of_cleared_coefficients_exp {ι : Type*} [Fintype ι]
    (x : ι → ℚ) (Q : ℚ) (hQ : Q ≠ 0) (z : ι → ℤ)
    (hclear : ∀ i, Q * x i = (z i : ℚ))
    {H : ℝ} (hH : 0 ≤ H) (hz : ∀ i, |(z i : ℝ)| ≤ Real.exp H) :
    Height.logHeight x ≤ H := by
  simpa only [Real.log_exp] using rational_logHeight_le_of_cleared_coefficients x Q hQ z hclear
    (Real.one_le_exp_iff.mpr hH) hz

/-- Injective integer coefficient casting preserves coordinate degree. -/
theorem degreeOf_map_intCast_complex {σ : Type*} (P : MvPolynomial σ ℤ) (i : σ) :
    (MvPolynomial.map (Int.castRingHom ℂ) P).degreeOf i = P.degreeOf i := by
  classical
  unfold MvPolynomial.degreeOf
  rw [MvPolynomial.degrees_map_of_injective P Int.cast_injective]

/-- Integer mixed invariant derivatives preserve coordinate degree bounds. -/
theorem degreeOf_applyInvariantDerivsOver_int_le {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℤ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℤ) (i : Fin (r + 1)) :
    (applyInvariantDerivsOver w t P).degreeOf i ≤ P.degreeOf i := by
  calc
    _ = (MvPolynomial.map (Int.castRingHom ℂ) (applyInvariantDerivsOver w t P)).degreeOf i :=
      (degreeOf_map_intCast_complex _ _).symm
    _ = (Work.BW.applyW (fun k j => (w k j : ℂ)) t
          (MvPolynomial.map (Int.castRingHom ℂ) P)).degreeOf i := by
      rw [map_applyInvariantDerivsOver, applyInvariantDerivsOver_complex]
      rfl
    _ ≤ (MvPolynomial.map (Int.castRingHom ℂ) P).degreeOf i :=
      (applyW_degree_and_coefficientMass_le _ _ _
        (fun j => (MvPolynomial.map (Int.castRingHom ℂ) P).degreeOf j) (fun _ => le_rfl)).1 i
    _ = _ := degreeOf_map_intCast_complex _ _

/-- Mixed integer invariant derivatives retain the same common denominator
at every signed rational orbit point. -/
theorem denominator_mul_applyW_rationalOrbit_intCast {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℤ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℤ) (D : Fin (r + 1) → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (s : ℤ) :
    ∃ c : ℤ, (rationalOrbitDenominator a b s D : ℂ) *
      MvPolynomial.eval (rationalOrbitPoint a b s)
        (Work.BW.applyW (fun k i => (w k i : ℂ)) t
          (MvPolynomial.map (Int.castRingHom ℂ) P)) = (c : ℂ) := by
  have h := denominator_mul_eval₂_rationalOrbit_intCast (K := ℂ)
    (applyInvariantDerivsOver w t P) D
    (fun i => (degreeOf_applyInvariantDerivsOver_int_le w t P i).trans (hdeg i)) a b ha hb s
  have hf (n : ℤ) : (Int.castRingHom ℂ) n = (n : ℂ) := rfl
  simpa only [MvPolynomial.eval₂_eq_eval_map, map_applyInvariantDerivsOver,
    applyInvariantDerivsOver_complex, hf] using h

/-- A nonzero mixed integer invariant derivative at a signed rational orbit
point has the same reciprocal-denominator lower bound as the original polynomial. -/
theorem norm_applyW_rationalOrbit_ge_inv_denominator {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℤ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℤ) (D : Fin (r + 1) → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (s : ℤ)
    (hne : MvPolynomial.eval (rationalOrbitPoint a b s)
      (Work.BW.applyW (fun k i => (w k i : ℂ)) t
        (MvPolynomial.map (Int.castRingHom ℂ) P)) ≠ 0) :
    (rationalOrbitDenominator a b s D : ℝ)⁻¹ ≤
      ‖MvPolynomial.eval (rationalOrbitPoint a b s)
        (Work.BW.applyW (fun k i => (w k i : ℂ)) t
          (MvPolynomial.map (Int.castRingHom ℂ) P))‖ := by
  have heq : MvPolynomial.eval₂ (Int.castRingHom ℂ) (rationalOrbitPoint a b s)
      (applyInvariantDerivsOver w t P) =
      MvPolynomial.eval (rationalOrbitPoint a b s)
        (Work.BW.applyW (fun k i => (w k i : ℂ)) t
          (MvPolynomial.map (Int.castRingHom ℂ) P)) := by
    rw [MvPolynomial.eval₂_eq_eval_map, map_applyInvariantDerivsOver,
      applyInvariantDerivsOver_complex]
    rfl
  have h := norm_eval₂_rationalOrbit_ge_inv_denominator
    (applyInvariantDerivsOver w t P) D
    (fun i => (degreeOf_applyInvariantDerivsOver_int_le w t P i).trans (hdeg i)) a b ha hb s
    (by rw [heq]; exact hne)
  simpa only [heq] using h

/-- Logarithm of the uniform denominator at a signed rational orbit point. -/
theorem log_rationalOrbitDenominator {r : ℕ}
    (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (s : ℤ) (D : Fin (r + 1) → ℕ) :
    Real.log (rationalOrbitDenominator a b s D : ℝ) =
      (s.natAbs : ℝ) * ∑ i : Fin r, (D i.succ : ℝ) * Real.log ((a i * b i : ℕ) : ℝ) := by
  classical
  simp only [rationalOrbitDenominator, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by
    exact_mod_cast (Nat.ne_of_gt (Nat.mul_pos (ha i) (hb i)))))]
  simp only [Real.log_pow, Nat.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Exponential form of the signed-orbit mixed-derivative discreteness bound. -/
theorem norm_applyW_rationalOrbit_ge_exp {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℤ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℤ) (D : Fin (r + 1) → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (s : ℤ)
    (hne : MvPolynomial.eval (rationalOrbitPoint a b s)
      (Work.BW.applyW (fun k i => (w k i : ℂ)) t
        (MvPolynomial.map (Int.castRingHom ℂ) P)) ≠ 0) :
    Real.exp (-((s.natAbs : ℝ) *
        ∑ i : Fin r, (D i.succ : ℝ) * Real.log ((a i * b i : ℕ) : ℝ))) ≤
      ‖MvPolynomial.eval (rationalOrbitPoint a b s)
        (Work.BW.applyW (fun k i => (w k i : ℂ)) t
          (MvPolynomial.map (Int.castRingHom ℂ) P))‖ := by
  rw [← log_rationalOrbitDenominator a b ha hb s D, Real.exp_neg,
    Real.exp_log (by exact_mod_cast rationalOrbitDenominator_pos a b ha hb s D)]
  exact norm_applyW_rationalOrbit_ge_inv_denominator w t P D hdeg a b ha hb s hne

/-- Height-majorant form of rational mixed-derivative discreteness, with a
factor two to allow positive and negative interpolation centers uniformly. -/
theorem norm_applyW_rationalOrbit_ge_exp_of_log_le {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℤ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℤ) (D : Fin (r + 1) → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) (a b : Fin r → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (s : ℤ)
    (A : Fin r → ℝ) (haA : ∀ i, Real.log (a i : ℝ) ≤ A i)
    (hbA : ∀ i, Real.log (b i : ℝ) ≤ A i)
    (hne : MvPolynomial.eval (rationalOrbitPoint a b s)
      (Work.BW.applyW (fun k i => (w k i : ℂ)) t
        (MvPolynomial.map (Int.castRingHom ℂ) P)) ≠ 0) :
    Real.exp (-(2 * (s.natAbs : ℝ) * ∑ i : Fin r, (D i.succ : ℝ) * A i)) ≤
      ‖MvPolynomial.eval (rationalOrbitPoint a b s)
        (Work.BW.applyW (fun k i => (w k i : ℂ)) t
          (MvPolynomial.map (Int.castRingHom ℂ) P))‖ := by
  apply le_trans _ (norm_applyW_rationalOrbit_ge_exp w t P D hdeg a b ha hb s hne)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hsum : (∑ i : Fin r, (D i.succ : ℝ) * Real.log ((a i * b i : ℕ) : ℝ)) ≤
      2 * ∑ i : Fin r, (D i.succ : ℝ) * A i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (Nat.ne_of_gt (ha i)))
      (by exact_mod_cast (Nat.ne_of_gt (hb i)))]
    nlinarith [mul_nonneg (Nat.cast_nonneg (D i.succ)) (sub_nonneg.mpr (haA i)),
      mul_nonneg (Nat.cast_nonneg (D i.succ)) (sub_nonneg.mpr (hbA i))]
  have h := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg s.natAbs)
  nlinarith

end Laguerre
