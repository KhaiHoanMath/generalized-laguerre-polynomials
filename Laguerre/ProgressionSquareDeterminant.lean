import Laguerre.ProgressionSquares
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Determinant and line-coordinate bounds for square progressions

Unlike the cubic case, a square determinant need not vanish. Its size
and the number of points on each primitive determinant line are both
bounded independently of the initial term.
-/

namespace Laguerre

/-- A finite determinant bound for close square representations with
the same divided cofactors. -/
theorem square_representation_determinant_bound
    {A D U P p q h h' x y u v : ℝ}
    (hA : 0<A) (hD : 0≤D) (hU : 0≤U) (hP : 0≤P)
    (hp : P≤p) (hq : P≤q) (hh : 1≤h)
    (hx : 0≤x) (hy : 0≤y) (hu : 0≤u) (hv : 0≤v)
    (hlx : A≤U*x^2) (hly : A≤U*y^2)
    (hlu : A≤U*u^2) (hlv : A≤U*v^2)
    (huy : p*y^2≤2*A) (huv : q*v^2≤2*A)
    (he₁ : |p*(h*x^2-h'*y^2)|≤D)
    (he₂ : |q*(h*u^2-h'*v^2)|≤D) :
    P^2*|x*v-y*u|≤2*D*U := by
  have hp0 := hP.trans hp
  have hq0 := hP.trans hq
  have hh0 : 0≤h := by linarith
  let T := |(x*v)^2-(y*u)^2|
  have hT0 : 0≤T := abs_nonneg _
  have hupper : P^2*T≤4*D*A := by
    have hbase : P^2≤p*q*h := by
      calc
        P^2 = P*P := by ring
        _ ≤ p*q := mul_le_mul hp hq hP hp0
        _ ≤ p*q*h := le_mul_of_one_le_right (mul_nonneg hp0 hq0) hh
    calc
      P^2*T ≤ p*q*h*T := mul_le_mul_of_nonneg_right hbase hT0
      _ = |q*v^2*(p*(h*x^2-h'*y^2))-p*y^2*(q*(h*u^2-h'*v^2))| := by
        dsimp [T]
        rw [←abs_of_nonneg (mul_nonneg (mul_nonneg hp0 hq0) hh0),←abs_mul]
        congr 1
        ring
      _ ≤ |q*v^2*(p*(h*x^2-h'*y^2))|+|p*y^2*(q*(h*u^2-h'*v^2))| := abs_sub _ _
      _ = q*v^2*|p*(h*x^2-h'*y^2)|+p*y^2*|q*(h*u^2-h'*v^2)| := by
        rw [abs_mul (q*v^2),abs_mul (p*y^2),
          abs_of_nonneg (by positivity : 0≤q*v^2),abs_of_nonneg (by positivity : 0≤p*y^2)]
      _ ≤ q*v^2*D+p*y^2*D := add_le_add
        (mul_le_mul_of_nonneg_left he₁ (by positivity))
        (mul_le_mul_of_nonneg_left he₂ (by positivity))
      _ ≤ (2*A)*D+(2*A)*D := add_le_add
        (mul_le_mul_of_nonneg_right huv hD) (mul_le_mul_of_nonneg_right huy hD)
      _ = _ := by ring
  have hlowX : A≤U*(x*v) := by
    have hm := mul_le_mul hlx hlv hA.le (by positivity : 0≤U*x^2)
    nlinarith only [hm,mul_nonneg hU (mul_nonneg hx hv),hA]
  have hlowY : A≤U*(y*u) := by
    have hm := mul_le_mul hly hlu hA.le (by positivity : 0≤U*y^2)
    nlinarith only [hm,mul_nonneg hU (mul_nonneg hy hu),hA]
  have hlow : 2*A≤U*(x*v+y*u) := by nlinarith only [hlowX,hlowY]
  have hid : T=|x*v-y*u| * (x*v+y*u) := by
    dsimp [T]
    rw [show (x*v)^2-(y*u)^2=(x*v-y*u)*(x*v+y*u) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0≤x*v+y*u)]
  have h₁ := mul_le_mul_of_nonneg_left hlow
    (show 0≤P^2*|x*v-y*u| by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hupper hU
  rw [hid] at h₂
  nlinarith only [h₁,h₂,hA]

/-- Bound the quotient coordinate on a primitive determinant line from
the two height inequalities and the gcd-square bound. -/
theorem square_line_quotient_bound {A U P k H x₀ y₀ x : ℕ}
    (hA : 0<A) (hP : 0<P) (hx₀ : 0<x₀)
    (hlower : A≤U*x₀^2) (hupper : P*x^2≤2*A)
    (hgcd : P*(x₀.gcd y₀)^2≤k)
    (hH : 2*U*k≤(H*P)^2) : x/(x₀/x₀.gcd y₀)≤H := by
  let e := x₀.gcd y₀
  let R := x₀/e
  let z := x/R
  have he : 0<e := Nat.gcd_pos_of_pos_left y₀ hx₀
  have heR : e*R=x₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left x₀ y₀)
  have hz : z*x₀≤x*e := by
    have hdiv : z*R≤x := Nat.div_mul_le_self x R
    have hm := Nat.mul_le_mul_right e hdiv
    nlinarith only [hm,heR]
  have hz2 := Nat.pow_le_pow_left hz 2
  have hupperboth := Nat.mul_le_mul hupper hgcd
  have hlow := Nat.mul_le_mul_right (z^2*P^2) hlower
  have hzscaled := Nat.mul_le_mul_left (U*P^2) hz2
  have hupperall := Nat.mul_le_mul_left U hupperboth
  have hcombined : A*(z^2*P^2)≤A*(2*U*k) := by
    nlinarith only [hlow,hzscaled,hupperall]
  have hcancel := Nat.le_of_mul_le_mul_left hcombined hA
  have hzH : (z*P)^2≤(H*P)^2 := by nlinarith only [hcancel,hH]
  have hzP : z*P≤H*P := le_of_pow_le_pow_left₀ (by decide : 2≠0) (Nat.zero_le _) hzH
  exact Nat.le_of_mul_le_mul_right hzP hP

private theorem square_progression_error_le {A d k p h h' x y i j : ℕ}
    (hi : A+d*i = p*h*x^2) (hj : A+d*j = p*h'*y^2)
    (hik : i < k) (hjk : j < k) :
    |(p:ℝ)*((h:ℝ)*(x:ℝ)^2-(h':ℝ)*(y:ℝ)^2)| ≤ (d:ℝ)*k := by
  have hi' : (A:ℝ)+(d:ℝ)*i=(p:ℝ)*h*(x:ℝ)^2 := by exact_mod_cast hi
  have hj' : (A:ℝ)+(d:ℝ)*j=(p:ℝ)*h'*(y:ℝ)^2 := by exact_mod_cast hj
  have hiu : (d:ℝ)*i ≤ (d:ℝ)*k := by exact_mod_cast Nat.mul_le_mul_left d hik.le
  have hju : (d:ℝ)*j ≤ (d:ℝ)*k := by exact_mod_cast Nat.mul_le_mul_left d hjk.le
  rw [abs_le]
  constructor <;> nlinarith only [hi',hj',hiu,hju,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) i),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) j)]


/-- The determinant estimate for four actual terms of a short square progression. -/
theorem square_progression_determinant_bound
    {A d k U P p q h h' x y u v i j i' j' : ℕ}
    (hA : 0 < A) (hshort : d*k ≤ A) (hp : P ≤ p) (hq : P ≤ q)
    (hh : 0 < h) (hh' : 0 < h')
    (hph : p*h ≤ U) (hph' : p*h' ≤ U)
    (hqh : q*h ≤ U) (hqh' : q*h' ≤ U)
    (hi : A+d*i = p*h*x^2) (hj : A+d*j = p*h'*y^2)
    (hi' : A+d*i' = q*h*u^2) (hj' : A+d*j' = q*h'*v^2)
    (hik : i < k) (hjk : j < k) (hik' : i' < k) (hjk' : j' < k)
    : (P:ℝ)^2*|(x:ℝ)*v-(y:ℝ)*u| ≤ 2*((d:ℝ)*k)*U := by
  have low {b c t : ℕ} (hbc : b*c ≤ U) (hrep : A+d*t=b*c*(x:ℕ)^2) :
      (A:ℝ) ≤ (U:ℝ)*(x:ℝ)^2 := by
    exact_mod_cast (show A ≤ U*x^2 by
      have hm := Nat.mul_le_mul_right (x^2) hbc
      omega)
  have low' {b c z t : ℕ} (hbc : b*c ≤ U) (hrep : A+d*t=b*c*z^2) :
      (A:ℝ) ≤ (U:ℝ)*(z:ℝ)^2 := by
    exact_mod_cast (show A ≤ U*z^2 by
      have hm := Nat.mul_le_mul_right (z^2) hbc
      omega)
  have upper {b z t : ℕ} (hrep : A+d*t=b*h'*z^2) (htk : t < k) :
      (b:ℝ)*(z:ℝ)^2 ≤ 2*(A:ℝ) := by
    exact_mod_cast (show b*z^2 ≤ 2*A by
      have hb : b ≤ b*h' := Nat.le_mul_of_pos_right b hh'
      have hm := Nat.mul_le_mul_right (z^2) hb
      have ht := Nat.mul_le_mul_left d htk.le
      omega)
  exact square_representation_determinant_bound
    (show (0:ℝ) < A by exact_mod_cast hA)
    (show (0:ℝ) ≤ (d:ℝ)*k by positivity)
    (Nat.cast_nonneg (α:=ℝ) U) (Nat.cast_nonneg (α:=ℝ) P)
    (show (P:ℝ) ≤ p by exact_mod_cast hp) (show (P:ℝ) ≤ q by exact_mod_cast hq)
    (show (1:ℝ) ≤ h by exact_mod_cast hh)
    (Nat.cast_nonneg (α:=ℝ) x) (Nat.cast_nonneg (α:=ℝ) y)
    (Nat.cast_nonneg (α:=ℝ) u) (Nat.cast_nonneg (α:=ℝ) v)
    (low hph hi) (low' hph' hj) (low' hqh hi') (low' hqh' hj')
    (upper hj hjk) (upper hj' hjk')
    (square_progression_error_le hi hj hik hjk)
    (square_progression_error_le hi' hj' hik' hjk')

end Laguerre
