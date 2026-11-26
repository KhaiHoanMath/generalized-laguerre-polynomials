import Laguerre.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The exponential Padé pair

For `r = s-1`, the signed numerator and denominator of the manuscript
satisfy an exact Wronskian identity. Here it follows from their differential
equations, without formal exponentials or convergence assumptions.
-/

namespace Laguerre

open Polynomial

/-- The reflected degree-`n` member of the Padé pair. -/
noncomputable def padeP (n r : ℕ) : ℤ[X] := (H n ((r : ℤ)+1)).comp (-X)

/-- The degree-`r` member, with `r=0` permitted. -/
noncomputable def padeQ (n r : ℕ) : ℤ[X] := H r ((n : ℤ)+1)

/-- The expression `P Q' - P' Q - P Q` in the Padé identity. -/
noncomputable def padeWronskian (n r : ℕ) : ℤ[X] :=
  padeP n r * derivative (padeQ n r) - derivative (padeP n r) * padeQ n r -
    padeP n r * padeQ n r

private theorem padeP_ode (n r : ℕ) :
    X * derivative (derivative (padeP n r)) + (X - C ((n+r : ℕ) : ℤ)) *
      derivative (padeP n r) - C (n : ℤ) * padeP n r = 0 := by
  let T := H n ((r : ℤ)+1)
  have h₁ : derivative (padeP n r) = -(T.derivative.comp (-X)) := by
    simp [padeP, T, derivative_comp]
  have h₂ : derivative (derivative (padeP n r)) = T.derivative.derivative.comp (-X) := by
    rw [h₁]; simp [derivative_comp]
  have h := congrArg (fun f : ℤ[X] => f.comp (-X)) (ode_H n ((r : ℤ)+1))
  change Polynomial.comp _ (-X) = (0 : ℤ[X]).comp (-X) at h
  simp only [add_comp, sub_comp, mul_comp, zero_comp, C_comp, X_comp] at h
  have heq : (r : ℤ)+1+n-1 = (n+r : ℕ) := by push_cast; ring
  rw [heq] at h
  rw [h₂, h₁]
  change X * _ + _ * (-((derivative (H n ((r : ℤ)+1))).comp (-X))) - _ = 0
  dsimp only [padeP, T]
  linear_combination -h

private theorem padeQ_ode (n r : ℕ) :
    X * derivative (derivative (padeQ n r)) - (X + C ((n+r : ℕ) : ℤ)) *
      derivative (padeQ n r) + C (r : ℤ) * padeQ n r = 0 := by
  have heq : (n : ℤ)+1+r-1 = (n+r : ℕ) := by push_cast; ring
  simpa only [padeQ, heq] using ode_H r ((n : ℤ)+1)

private theorem padeWronskian_euler (n r : ℕ) :
    X * derivative (padeWronskian n r) = C ((n+r : ℕ) : ℤ) * padeWronskian n r := by
  dsimp only [padeWronskian]
  simp only [derivative_sub, derivative_mul]
  push_cast
  have hP := padeP_ode n r
  have hQ := padeQ_ode n r
  push_cast at hP hQ
  simp only [map_add] at hP hQ ⊢
  linear_combination (padeP n r) * hQ - (padeQ n r) * hP

private theorem coeff_X_derivative (F : ℤ[X]) (j : ℕ) :
    (X * derivative F).coeff j = (j : ℤ) * F.coeff j := by
  cases j <;> simp [coeff_derivative, mul_comm]

/-- Euler's equation forces a characteristic-zero polynomial to be a monomial. -/
private theorem euler_monomial (F : ℤ[X]) (k : ℕ)
    (h : X * derivative F = C (k : ℤ) * F) :
    F = monomial k (F.coeff k) := by
  ext j
  by_cases hj : k = j
  · simp [hj]
  · rw [coeff_monomial, if_neg hj]
    have hc := congrArg (fun f : ℤ[X] => f.coeff j) h
    change (X * derivative F).coeff j = (C (k : ℤ) * F).coeff j at hc
    rw [coeff_X_derivative, coeff_C_mul] at hc
    have hmul : ((j : ℤ) - k) * F.coeff j = 0 := by rw [sub_mul, hc, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hj))

private theorem coeff_mul_derivative_top (P Q : ℤ[X]) :
    (P * derivative Q).coeff (P.natDegree + Q.natDegree) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hij' : i+j = P.natDegree+Q.natDegree := Finset.mem_antidiagonal.mp hij
  by_cases h : P.natDegree < i
  · simp [coeff_eq_zero_of_natDegree_lt h]
  · have hQ : Q.natDegree < j+1 := by omega
    simp [coeff_derivative, coeff_eq_zero_of_natDegree_lt hQ]

private theorem padeWronskian_top (n r : ℕ) :
    (padeWronskian n r).coeff (n+r) = (-1 : ℤ)^(n+1) := by
  let P := padeP n r
  let Q := padeQ n r
  have hn : P.natDegree = n := by simp [P, padeP, natDegree_comp]
  have hr : Q.natDegree = r := by simp [Q, padeQ]
  have h₁ := coeff_mul_derivative_top P Q
  have h₂ := coeff_mul_derivative_top Q P
  rw [hn, hr] at h₁ h₂
  rw [Nat.add_comm r n, mul_comm] at h₂
  have hPQ : (P*Q).coeff (n+r) = P.leadingCoeff * Q.leadingCoeff := by
    rw [← hn, ← hr, coeff_mul_degree_add_degree]
  change (P * derivative Q - derivative P * Q - P * Q).coeff (n+r) = _
  simp only [coeff_sub, h₁, h₂, sub_zero, zero_sub, hPQ]
  have hP : P.leadingCoeff = (-1 : ℤ)^n := by
    simp [P, padeP]
  have hQ : Q.leadingCoeff = 1 := (monic_H _ _).leadingCoeff
  rw [hP, hQ, pow_succ]; ring

/-- The signed Padé Wronskian is exactly a monomial (equation pade:wronskian). -/
theorem pade_wronskian (n r : ℕ) :
    padeWronskian n r = C ((-1 : ℤ)^(n+1)) * X^(n+r) := by
  rw [euler_monomial _ _ (padeWronskian_euler n r), padeWronskian_top,
    C_mul_X_pow_eq_monomial]

private theorem padeP_const_pos (n r : ℕ) : 0 < (padeP n r).coeff 0 := by
  have hpos : 0 < rising ((r : ℤ)+1) n := by
    induction n with
    | zero => simp
    | succ n ih => rw [rising_succ]; positivity
  rw [padeP, coeff_zero_eq_eval_zero, eval_comp]
  simpa [← coeff_zero_eq_eval_zero] using hpos

/-- Over any characteristic-zero field the two Padé polynomials are coprime.
This conclusion is over the coefficient field, even though the identity holds over ℤ. -/
theorem pade_isCoprime (K : Type*) [Field K] [CharZero K] (n r : ℕ) :
    IsCoprime ((padeP n r).map (Int.castRingHom K)) ((padeQ n r).map (Int.castRingHom K)) := by
  let φ := Int.castRingHom K
  let P := (padeP n r).map φ
  let Q := (padeQ n r).map φ
  have hconst : P.coeff 0 ≠ 0 := by
    change ((padeP n r).map φ).coeff 0 ≠ 0
    rw [coeff_map]
    change (((padeP n r).coeff 0 : ℤ) : K) ≠ 0
    exact_mod_cast (padeP_const_pos n r).ne'
  have hP : P ≠ 0 := fun h => hconst (by rw [h, coeff_zero])
  have hcop : IsCoprime P (X^(n+r)) := irreducible_X.coprime_pow_of_not_dvd _
    (fun hx => hconst (X_dvd_iff.mp hx))
  have hw := congrArg (fun f : ℤ[X] => f.map φ) (pade_wronskian n r)
  change (padeWronskian n r).map φ = (C ((-1 : ℤ)^(n+1))*X^(n+r)).map φ at hw
  simp only [padeWronskian, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X] at hw
  have hu : IsUnit (C (φ ((-1 : ℤ)^(n+1)))) := by
    apply IsUnit.map
    apply IsUnit.map
    exact (isUnit_neg_one).pow _
  apply isCoprime_of_dvd P Q (fun h => hP h.1)
  intro z hz _ hzP hzQ
  have hd : z ∣ C (φ ((-1 : ℤ)^(n+1))) * X^(n+r) := by
    rw [← hw]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hzP _) (dvd_mul_of_dvd_right hzQ _))
      (dvd_mul_of_dvd_left hzP _)
  exact hz (hcop.isUnit_of_dvd' hzP (hu.dvd_mul_left.mp hd))

/-- Every integral factor of the reflected polynomial has nonzero resultant
with the other member of the pair; this gives the nonzero norm in §3. -/
theorem pade_factor_resultant_ne_zero (n r : ℕ) (G : ℤ[X]) (hG : G ∣ padeP n r) :
    G.resultant (padeQ n r) ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have hd : G.map φ ∣ (padeP n r).map φ := Polynomial.map_dvd φ hG
  have h := resultant_ne_zero _ _ ((pade_isCoprime ℚ n r).of_isCoprime_of_dvd_left hd)
  intro hzero
  apply h
  rw [natDegree_map_eq_of_injective (Int.cast_injective), natDegree_map_eq_of_injective
    (Int.cast_injective), resultant_map_map, hzero, map_zero]

end Laguerre
