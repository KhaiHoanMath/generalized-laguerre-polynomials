import Laguerre.ProgressionCubes
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Vanishing determinants for close cubic representations

For the cubic application the lower bound on the initial term is strong
enough to make the integer determinant vanish. This avoids counting
nonzero determinant lines in the general dense-power argument.
-/

namespace Laguerre

private theorem cube_difference_lower {X Y : ℝ} (hX : 0 ≤ X) (hgap : X+1 ≤ Y) :
    X^2 ≤ Y^3-X^3 := by
  have hY : 0 ≤ Y := by linarith
  have hbase : X^2 ≤ Y^2+Y*X+X^2 := by nlinarith [mul_nonneg hY hX]
  calc
    X^2 ≤ (Y^2+Y*X+X^2)*(Y-X) :=
      hbase.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    _ = Y^3-X^3 := by ring

private theorem cube_determinant_contradiction {A D U P X Y : ℝ}
    (hA : 0 < A) (_hD : 0 ≤ D) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hX : 0 ≤ X) (hgap : X+1 ≤ Y)
    (hlower : A^2 ≤ U^2*X^3)
    (hupper : P^2*(Y^3-X^3) ≤ 4*D*A)
    (hcut : 64*D^3*U^4 < A*P^6) : False := by
  let T := Y^3-X^3
  have hT : X^2 ≤ T := cube_difference_lower hX hgap
  have hT0 : 0 ≤ T := (sq_nonneg X).trans hT
  have hlow_sq := pow_le_pow_left₀ (sq_nonneg A) hlower 2
  have hT_cube := pow_le_pow_left₀ (sq_nonneg X) hT 3
  have hlow : A^4 ≤ U^4*T^3 := by
    calc
      A^4 ≤ (U^2*X^3)^2 := by nlinarith only [hlow_sq]
      _ = U^4*(X^2)^3 := by ring
      _ ≤ U^4*T^3 := mul_le_mul_of_nonneg_left hT_cube (by positivity)
  have hupp_cube := pow_le_pow_left₀ (mul_nonneg (sq_nonneg P) hT0) hupper 3
  have hupp : P^6*T^3 ≤ 64*D^3*A^3 := by
    change (P^2*T)^3 ≤ (4*D*A)^3 at hupp_cube
    nlinarith only [hupp_cube]
  have h₁ := mul_le_mul_of_nonneg_left hlow (pow_nonneg hP 6)
  have h₂ := mul_le_mul_of_nonneg_left hupp (pow_nonneg hU 4)
  have hcombined : (A*P^6)*A^3 ≤ (64*D^3*U^4)*A^3 := by
    calc
      _ = P^6*A^4 := by ring
      _ ≤ P^6*(U^4*T^3) := h₁
      _ = U^4*(P^6*T^3) := by ring
      _ ≤ U^4*(64*D^3*A^3) := h₂
      _ = _ := by ring
  exact hcut.not_ge (le_of_mul_le_mul_right hcombined (pow_pos hA 3))

/-- A finite, explicit determinant bound for two close cubic
representations with the same pair of cofactors. The variables may be
real: the conclusion is the strict unit bound used for integral variables.
All height and interval hypotheses appear as inequalities. -/
theorem cubic_representation_determinant_lt_one
    {A D U P p q h h' x y u v : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D) (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hp : P ≤ p) (hq : P ≤ q) (hh : 1 ≤ h)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hlx : A ≤ U*x^3) (hly : A ≤ U*y^3)
    (hlu : A ≤ U*u^3) (hlv : A ≤ U*v^3)
    (huy : p*y^3 ≤ 2*A) (huv : q*v^3 ≤ 2*A)
    (he₁ : |p*(h*x^3-h'*y^3)| ≤ D)
    (he₂ : |q*(h*u^3-h'*v^3)| ≤ D)
    (hcut : 64*D^3*U^4 < A*P^6) : |x*v-y*u| < 1 := by
  have hp0 := hP.trans hp
  have hq0 := hP.trans hq
  have hh0 : 0 ≤ h := by linarith
  let T := |(x*v)^3-(y*u)^3|
  have hT0 : 0 ≤ T := abs_nonneg _
  have hupper : P^2*T ≤ 4*D*A := by
    have hbase : P^2 ≤ p*q*h := by
      calc
        P^2 = P*P := by ring
        _ ≤ p*q := mul_le_mul hp hq hP hp0
        _ ≤ p*q*h := le_mul_of_one_le_right (mul_nonneg hp0 hq0) hh
    calc
      P^2*T ≤ p*q*h*T := mul_le_mul_of_nonneg_right hbase hT0
      _ = |q*v^3*(p*(h*x^3-h'*y^3))-p*y^3*(q*(h*u^3-h'*v^3))| := by
        dsimp [T]
        rw [← abs_of_nonneg (mul_nonneg (mul_nonneg hp0 hq0) hh0), ← abs_mul]
        congr 1
        ring
      _ ≤ |q*v^3*(p*(h*x^3-h'*y^3))| + |p*y^3*(q*(h*u^3-h'*v^3))| :=
        abs_sub _ _
      _ = q*v^3*|p*(h*x^3-h'*y^3)| + p*y^3*|q*(h*u^3-h'*v^3)| := by
        rw [abs_mul (q*v^3), abs_mul (p*y^3),
          abs_of_nonneg (by positivity : 0 ≤ q*v^3),
          abs_of_nonneg (by positivity : 0 ≤ p*y^3)]
      _ ≤ q*v^3*D+p*y^3*D := add_le_add
        (mul_le_mul_of_nonneg_left he₁ (by positivity))
        (mul_le_mul_of_nonneg_left he₂ (by positivity))
      _ ≤ (2*A)*D+(2*A)*D := add_le_add
        (mul_le_mul_of_nonneg_right huv hD) (mul_le_mul_of_nonneg_right huy hD)
      _ = _ := by ring
  have hlowx : A^2 ≤ U^2*(x*v)^3 := by
    nlinarith only [mul_le_mul hlx hlv hA.le (by positivity : 0 ≤ U*x^3)]
  have hlowy : A^2 ≤ U^2*(y*u)^3 := by
    nlinarith only [mul_le_mul hly hlu hA.le (by positivity : 0 ≤ U*y^3)]
  by_contra! hdet
  rcases le_total (x*v) (y*u) with hxy | hyx
  · have hgap : x*v+1 ≤ y*u := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hdet; linarith
    have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ x*v) hxy 3
    have hupper' : P^2*((y*u)^3-(x*v)^3) ≤ 4*D*A := by
      simpa only [T, abs_of_nonpos (sub_nonpos.mpr hcube), neg_sub] using hupper
    exact cube_determinant_contradiction hA hD hU hP (by positivity) hgap hlowx hupper' hcut
  · have hgap : y*u+1 ≤ x*v := by rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hdet; linarith
    have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ y*u) hyx 3
    have hupper' : P^2*((x*v)^3-(y*u)^3) ≤ 4*D*A := by
      simpa only [T, abs_of_nonneg (sub_nonneg.mpr hcube)] using hupper
    exact cube_determinant_contradiction hA hD hU hP (by positivity) hgap hlowy hupper' hcut

private theorem cubic_progression_error_le {A d k p h h' x y i j : ℕ}
    (hi : A+d*i = p*h*x^3) (hj : A+d*j = p*h'*y^3)
    (hik : i < k) (hjk : j < k) :
    |(p:ℝ)*((h:ℝ)*(x:ℝ)^3-(h':ℝ)*(y:ℝ)^3)| ≤ (d:ℝ)*k := by
  have hi' : (A:ℝ)+(d:ℝ)*i=(p:ℝ)*h*(x:ℝ)^3 := by exact_mod_cast hi
  have hj' : (A:ℝ)+(d:ℝ)*j=(p:ℝ)*h'*(y:ℝ)^3 := by exact_mod_cast hj
  have hiu : (d:ℝ)*i ≤ (d:ℝ)*k := by exact_mod_cast Nat.mul_le_mul_left d hik.le
  have hju : (d:ℝ)*j ≤ (d:ℝ)*k := by exact_mod_cast Nat.mul_le_mul_left d hjk.le
  rw [abs_le]
  constructor <;> nlinarith only [hi',hj',hiu,hju,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) i),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) j)]

/-- In a short primitive progression, two pairs with the same divided
cofactors have zero determinant under an entirely integral height test.
The threshold is stronger than needed asymptotically, but its simplicity
is useful for the cubic pair-block application. -/
theorem cubic_progression_determinant_eq_zero
    {A d k U P p q h h' x y u v i j i' j' : ℕ}
    (hA : 0 < A) (hshort : d*k ≤ A) (hp : P ≤ p) (hq : P ≤ q)
    (hh : 0 < h) (hh' : 0 < h')
    (hph : p*h ≤ U) (hph' : p*h' ≤ U)
    (hqh : q*h ≤ U) (hqh' : q*h' ≤ U)
    (hi : A+d*i = p*h*x^3) (hj : A+d*j = p*h'*y^3)
    (hi' : A+d*i' = q*h*u^3) (hj' : A+d*j' = q*h'*v^3)
    (hik : i < k) (hjk : j < k) (hik' : i' < k) (hjk' : j' < k)
    (hcut : 64*(d*k)^3*U^4 < A*P^6) : x*v = y*u := by
  have low {b c t : ℕ} (hbc : b*c ≤ U) (hrep : A+d*t=b*c*(x:ℕ)^3) :
      (A:ℝ) ≤ (U:ℝ)*(x:ℝ)^3 := by
    exact_mod_cast (show A ≤ U*x^3 by
      have hm := Nat.mul_le_mul_right (x^3) hbc
      omega)
  have low' {b c z t : ℕ} (hbc : b*c ≤ U) (hrep : A+d*t=b*c*z^3) :
      (A:ℝ) ≤ (U:ℝ)*(z:ℝ)^3 := by
    exact_mod_cast (show A ≤ U*z^3 by
      have hm := Nat.mul_le_mul_right (z^3) hbc
      omega)
  have upper {b z t : ℕ} (hrep : A+d*t=b*h'*z^3) (htk : t < k) :
      (b:ℝ)*(z:ℝ)^3 ≤ 2*(A:ℝ) := by
    exact_mod_cast (show b*z^3 ≤ 2*A by
      have hb : b ≤ b*h' := Nat.le_mul_of_pos_right b hh'
      have hm := Nat.mul_le_mul_right (z^3) hb
      have ht := Nat.mul_le_mul_left d htk.le
      omega)
  have hdet := cubic_representation_determinant_lt_one
    (show (0:ℝ) < A by exact_mod_cast hA)
    (show (0:ℝ) ≤ (d:ℝ)*k by positivity)
    (Nat.cast_nonneg (α:=ℝ) U) (Nat.cast_nonneg (α:=ℝ) P)
    (show (P:ℝ) ≤ p by exact_mod_cast hp) (show (P:ℝ) ≤ q by exact_mod_cast hq)
    (show (1:ℝ) ≤ h by exact_mod_cast hh)
    (Nat.cast_nonneg (α:=ℝ) x) (Nat.cast_nonneg (α:=ℝ) y)
    (Nat.cast_nonneg (α:=ℝ) u) (Nat.cast_nonneg (α:=ℝ) v)
    (low hph hi) (low' hph' hj) (low' hqh hi') (low' hqh' hj')
    (upper hj hjk) (upper hj' hjk')
    (cubic_progression_error_le hi hj hik hjk)
    (cubic_progression_error_le hi' hj' hik' hjk')
    (show 64*((d:ℝ)*k)^3*(U:ℝ)^4 < (A:ℝ)*(P:ℝ)^6 by exact_mod_cast hcut)
  have hreal : |((x*v:ℕ):ℝ)-((y*u:ℕ):ℝ)| < 1 := by
    simpa only [Nat.cast_mul] using hdet
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hreal
  have hlo' : (-1:ℤ) < (x*v:ℤ)-(y*u:ℤ) := by exact_mod_cast hlo
  have hhi' : (x*v:ℤ)-(y*u:ℤ) < 1 := by exact_mod_cast hhi
  omega

end Laguerre
