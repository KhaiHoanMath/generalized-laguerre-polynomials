import Laguerre.HeightOneNewton
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Exact generic Laguerre slopes at the parameter nodes

Over any characteristic-zero constant field, the coefficient of root
degree `i` has a simple zero at the parameter `-j` precisely when
`i<n-j`. These are exact ideal-valued identities at the height-one
parameter prime, without a residue-characteristic restriction.
-/

noncomputable section
namespace Laguerre.Newton
open Polynomial IsDedekindDomain WithZero

variable (F:Type*) [Field F]

/-- The prime of the parameter ring at the node `S=-j`. -/
def parameterNodePrime (j:ℕ) : HeightOneSpectrum F[X] where
  asIdeal:=Ideal.span {X-C (-(j:F))}
  isPrime:=Ideal.isPrime_span_singleton_of_prime (prime_X_sub_C _)
  ne_bot:=by simpa using (X_sub_C_ne_zero (-(j:F)))

/-- Nonzero constants are units at every finite parameter prime. -/
theorem parameterNodePrime_constant (j:ℕ) {c:F} (hc:c≠0) :
    (parameterNodePrime F j).intValuation (C c)=1 := by
  apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
  change C c∉Ideal.span {X-C (-(j:F))}
  simpa only [Ideal.mem_span_singleton,Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot.def,eval_C] using hc

variable [CharZero F]

/-- Each linear factor has valuation one exactly at its own node. -/
theorem parameterNodePrime_linear (j k:ℕ) :
    (parameterNodePrime F j).intValuation (X+(k:F[X]))=
      if k=j then WithZero.exp (-1:ℤ) else 1 := by
  by_cases h:k=j
  · subst k
    rw [if_pos rfl]
    convert (parameterNodePrime F j).intValuation_singleton
      (X_sub_C_ne_zero (-(j:F))) rfl using 1
    simp
  · rw [if_neg h]
    apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    change X+(k:F[X])∉Ideal.span {X-C (-(j:F))}
    rw [Ideal.mem_span_singleton,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def]
    simp only [eval_add,eval_X,eval_natCast]
    intro heq
    apply h
    exact_mod_cast (show (k:F)=(j:F) by linear_combination heq)

/-- A rising factorial has a simple zero at each of its distinct
parameter nodes, and is a unit at every other integer node. -/
theorem parameterNodePrime_rising (j m:ℕ) :
    (parameterNodePrime F j).intValuation (rising (X:F[X]) m)=
      if j<m then WithZero.exp (-1:ℤ) else 1 := by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [rising_succ,map_mul,ih,parameterNodePrime_linear]
    by_cases hj:j<m
    · simp [hj,show m≠j by omega,show j<m+1 by omega]
    · by_cases he:m=j
      · simp [he]
      · simp [hj,he,show ¬j<m+1 by omega]

/-- Exact generic coefficient valuations at the node `S=-j`. -/
theorem parameterNodePrime_coefficient {n j:ℕ} (hj:j<n) (i:ℕ) (hi:i≤n) :
    (parameterNodePrime F j).intValuation ((H n (X:F[X])).coeff i)=
      if i<n-j then WithZero.exp (-1:ℤ) else 1 := by
  rw [coeff_H,map_mul]
  have hchoose:(n.choose i:F)≠0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  have hconst := parameterNodePrime_constant F j hchoose
  simp only [map_natCast] at hconst
  rw [hconst,one_mul,parameterNodePrime_rising]
  have he : (j<n-i)↔i<n-j := by omega
  simp only [he]

section Extension

variable {B L:Type*} [CommRing B] [IsDedekindDomain B] [Field L]
  [Algebra F[X] B] [Module.IsTorsionFree F[X] B]
  [Algebra B L] [IsFractionRing B L] [Algebra F[X] L] [IsScalarTower F[X] B L]

/-- The two generic coefficient levels at an actual prime of an
integral extension, with the ramification index shown explicitly. -/
theorem generic_node_coefficient_valuation {n j:ℕ} (hj:j<n)
    (w:HeightOneSpectrum B) [w.asIdeal.LiesOver (parameterNodePrime F j).asIdeal]
    (i:ℕ) (hi:i≤n) :
    w.valuation L ((H n (algebraMap F[X] L X)).coeff i)=
      if i<n-j then WithZero.exp (-(w.asIdeal.ramificationIdx F[X]:ℤ)) else 1 := by
  let p:=parameterNodePrime F j
  have h:=HeightOneSpectrum.intValuation_liesOver p w ((H n (X:F[X])).coeff i)
  have hr : p.asIdeal.ramificationIdx' w.asIdeal=w.asIdeal.ramificationIdx F[X] :=
    Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal w.asIdeal p.ne_bot
  have hbase := parameterNodePrime_coefficient F hj i hi
  change p.intValuation ((H n (X:F[X])).coeff i)=_ at hbase
  rw [hbase,hr] at h
  have hc : (H n (algebraMap F[X] L X)).coeff i=
      algebraMap B L (algebraMap F[X] B ((H n (X:F[X])).coeff i)) := by
    rw [←IsScalarTower.algebraMap_apply F[X] B L]
    simpa only [Polynomial.coeff_map] using
      congrArg (fun Q=>Q.coeff i) (map_H (algebraMap F[X] L) n X).symm
  rw [hc,HeightOneSpectrum.valuation_of_algebraMap,←h]
  split_ifs <;> simp [←WithZero.exp_nsmul]

/-- A nonunit root of the actual generic polynomial has slope
`1/(n-j)` at the node `S=-j`. This is the denominator needed for the
generic inertia orbit argument. -/
theorem generic_node_root_slope {n j:ℕ} (hj:j<n)
    (w:HeightOneSpectrum B) [w.asIdeal.LiesOver (parameterNodePrime F j).asIdeal]
    {x:L} (hx:(H n (algebraMap F[X] L X)).IsRoot x) (hvx:w.valuation L x<1) :
    (w.valuation L x)^(n-j)=WithZero.exp (-(w.asIdeal.ramificationIdx F[X]:ℤ)) :=
  valuation_root_pow_of_two_levels (w.valuation L) (by simp)
    (Nat.sub_pos_of_lt hj) (Nat.sub_le n j) WithZero.exp_pos
    (generic_node_coefficient_valuation F hj w) hx hvx

end Extension

end Laguerre.Newton
