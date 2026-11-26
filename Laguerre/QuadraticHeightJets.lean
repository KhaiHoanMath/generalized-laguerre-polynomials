import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Laguerre.Interpolation

/-!
# Integral interpolation with a common leading coefficient

In the imaginary quadratic obstruction the reduced jet map has many more
columns than rows. A surjection over the rationals admits integral lifts of
all coordinate directions with the *same* nonzero output multiplier. The
size estimate below keeps the factorial loss in the number of rows.
-/

namespace Laguerre.Interpolation

open Matrix Finset

/-- A surjective rectangular matrix has a nonsingular square minor using
all rows. The embedding records the chosen columns in their chosen order. -/
theorem exists_nonsingular_columns {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℚ)
    (hJ : Function.Surjective J.mulVec) :
    ∃ p : Fin r ↪ Fin m, (J.submatrix id p).det ≠ 0 := by
  classical
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' ℚ J.col
  let _ : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hs : Submodule.span ℚ (Set.range J.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hJ
  let B := Module.Basis.mk hli (by rw [hspan,hs])
  have hc : Fintype.card κ = r := by
    simpa only [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis B).symm
  let e := (Fintype.equivFinOfCardEq hc).symm
  let p : Fin r ↪ Fin m := e.toEmbedding.trans ⟨a,ha⟩
  have hind : LinearIndependent ℚ (J.submatrix id p).col := hli.comp e e.injective
  exact ⟨p, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hind)).ne_zero⟩

private theorem adjugate_bound {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) {H : ℝ}
    (hH : 1 ≤ H) (hB : ∀ i j, |(B i j : ℝ)| ≤ H) (i j) :
    |(B.adjugate i j : ℝ)| ≤ (r.factorial : ℝ)*H^r := by
  classical
  let C := B.updateRow j (Pi.single i 1)
  let M := (Int.castRingHom ℝ).mapMatrix C
  have hM (k l) : |M k l| ≤ H := by
    by_cases hk : k = j
    · subst k
      by_cases hl : l = i
      · subst l
        simpa [M,C] using hH
      · simpa [M,C,Pi.single_apply,hl] using zero_le_one.trans hH
    · simpa [M,C,Matrix.updateRow_ne hk] using hB k l
  have h := Matrix.det_le (abv := (AbsoluteValue.abs : AbsoluteValue ℝ ℝ)) (A := M) hM
  change |M.det| ≤ (Fintype.card (Fin r)).factorial • H^(Fintype.card (Fin r)) at h
  rw [Matrix.adjugate_apply]
  change |(C.det : ℝ)| ≤ _
  rw [show (C.det : ℝ) = M.det from (Int.castRingHom ℝ).map_det C]
  simpa only [Fintype.card_fin,nsmul_eq_mul] using h

/-- Quantitative integral lifts for a surjective rational matrix. Here
`A = qJ` is integral. The entries of each lift are multiples of `q`, so the
same denominator can be used in the subsequent triangular reconstruction. -/
theorem bounded_integral_jet_lifts {r m : ℕ} (J : Matrix (Fin r) (Fin m) ℚ)
    (A : Matrix (Fin r) (Fin m) ℤ) (q : ℤ) (hq : q ≠ 0)
    (hJ : Function.Surjective J.mulVec) (hscale : ∀ i j, (A i j : ℚ) = q*J i j)
    {H : ℝ} (hH : 1 ≤ H) (hA : ∀ i j, |(A i j : ℝ)| ≤ H) :
    ∃ (p : Fin r ↪ Fin m) (c : ℤ) (E : Matrix (Fin r) (Fin r) ℤ),
      c ≠ 0 ∧ (∀ i j, q ∣ E i j ∧ |(E i j : ℝ)| ≤ |(q : ℝ)| * (r.factorial : ℝ) * H^r) ∧
      ∀ i j, (∑ k, J i (p k)*(E k j : ℚ)) = if i=j then (c:ℚ) else 0 := by
  classical
  obtain ⟨p,hp⟩ := exists_nonsingular_columns J hJ
  let B := A.submatrix id p
  have hmap : (Int.castRingHom ℚ).mapMatrix B = (q:ℚ) • J.submatrix id p :=
    Matrix.ext (fun i j => hscale i (p j))
  have hd : B.det ≠ 0 := by
    intro h
    have hd' := (Int.castRingHom ℚ).map_det B
    rw [h,map_zero,hmap, Matrix.det_smul] at hd'
    have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq
    exact (mul_ne_zero (pow_ne_zero _ hq') hp) hd'.symm
  let E : Matrix (Fin r) (Fin r) ℤ := fun k j => q*B.adjugate k j
  refine ⟨p,B.det,E,hd,?_,?_⟩
  · intro i j
    refine ⟨⟨B.adjugate i j,rfl⟩,?_⟩
    have h := adjugate_bound B hH (fun k l => hA k (p l)) i j
    simpa only [E,Int.cast_mul,abs_mul,mul_assoc] using
      mul_le_mul_of_nonneg_left h (abs_nonneg (q:ℝ))
  · intro i j
    calc
      _ = ∑ k, (B i k : ℚ)*(B.adjugate k j : ℚ) := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [E,B]
        rw [Int.cast_mul,hscale]
        ring
      _ = (((B*B.adjugate) i j : ℤ):ℚ) := by
        simp only [Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
      _ = if i = j then (B.det:ℚ) else 0 := by
        rw [Matrix.mul_adjugate]
        by_cases hij : i = j <;> simp [hij]

/-- The numerical coefficient bound for the even lifts in Proposition 4.27.
It follows already from the elementary Leibniz determinant estimate. -/
theorem integral_jet_lift_height {n r : ℕ} (hn : 4 ≤ n) (hr : r ≤ n^2)
    {q H : ℝ} (hq : |q| ≤ Real.exp (36*(n:ℝ)^2*Real.log n))
    (hH : 0 ≤ H) (hh : H ≤ Real.exp (60*(n:ℝ)^2*Real.log n)) :
    |q| * (r.factorial : ℝ)*H^r ≤ Real.exp (70*(n:ℝ)^4*Real.log n) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hlog := Real.log_nonneg hn1
  have hrf : r.factorial ≤ (n^2)^r :=
    r.factorial_le_pow.trans (Nat.pow_le_pow_left hr r)
  have hfac : (r.factorial:ℝ) ≤ (Real.exp (2*Real.log n))^r := by
    rw [two_mul,Real.exp_add,Real.exp_log hnpos, ←pow_two]
    exact_mod_cast hrf
  have hint := mul_le_mul (mul_le_mul hq hfac (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (pow_le_pow_left₀ hH hh r) (pow_nonneg hH r) (by positivity)
  apply hint.trans
  rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have hr' : (r:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hr
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hnum : 36*(n:ℝ)^2 + (r:ℝ)*2 + (r:ℝ)*(60*(n:ℝ)^2) ≤ 70*(n:ℝ)^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg (n:ℝ)),
      mul_nonneg (sub_nonneg.mpr hn4) (by positivity : 0 ≤ ((n:ℝ)+4)*(n:ℝ)^2)]
  nlinarith only [mul_le_mul_of_nonneg_right hnum hlog]

end Laguerre.Interpolation
