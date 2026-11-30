import Laguerre.TrimmedNodes
import Laguerre.GenericDerivativeValuation
import Laguerre.InertiaBridges
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Separability at large-prime nodes of trimmed exponential polynomials

The existing two-level derivative valuation theorem makes every root in
the zero packet simple. The exact residual derivative handles the other
roots. The prime of the actual splitting field is chosen internally;
separability is a conclusion, not a hypothesis.
-/

noncomputable section
namespace Laguerre.Trimmed
open Polynomial Finset IsDedekindDomain NumberField WithZero
open scoped Classical

private theorem separable_map_polynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (n u : ℕ) (φ : R →+* S) :
    ((polynomial n u).map (Int.castRingHom R)).map φ =
      (polynomial n u).map (Int.castRingHom S) := by
  rw [Polynomial.map_map]
  congr 1
  exact Subsingleton.elim _ _

private theorem separable_residual_derivative_ne_zero
    {R : Type*} [CommRing R] [IsDomain R] (n u N : ℕ) (hN : N ≤ n)
    (hnode : ((u+N : ℕ) : R) = 0) {x : R} (hx0 : x ≠ 0)
    (hx : ((polynomial n u).map (Int.castRingHom R)).IsRoot x) :
    (((polynomial n u).map (Int.castRingHom R)).derivative).eval x ≠ 0 := by
  let Q := (polynomial (n-N) 0).map (Int.castRingHom R)
  have hfac : (polynomial n u).map (Int.castRingHom R) = X^N*Q := by
    simpa only [Nat.add_sub_of_le hN] using map_polynomial_at_node N (n-N) u hnode
  have hid : Q-Q.derivative = X^(n-N) := by
    have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom R))
      (zero_parameter_sub_derivative (n-N))
    simpa only [Q, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, derivative_map] using h
  have hfx : x^N*Q.eval x = 0 := by
    simpa only [IsRoot.def, hfac, eval_mul, eval_pow, eval_X] using hx
  have hQ : Q.eval x = 0 := (mul_eq_zero.mp hfx).resolve_left (pow_ne_zero _ hx0)
  have hdQ : Q.derivative.eval x ≠ 0 := by
    intro hz
    have h := congrArg (fun f : R[X] => f.eval x) hid
    simp only [eval_sub, hQ, hz, sub_self, eval_pow, eval_X] at h
    exact (pow_ne_zero (n-N) hx0) h.symm
  rw [hfac, derivative_mul, eval_add, eval_mul, eval_mul, hQ,
    mul_zero, zero_add, eval_pow, eval_X]
  exact mul_ne_zero (pow_ne_zero _ hx0) hdQ

section HeightOne
variable {B L : Type*} [CommRing B] [IsDedekindDomain B]
  [hTF : Module.IsTorsionFree ℤ B] [Field L] [Algebra B L] [IsFractionRing B L]

include hTF in
private theorem separable_coefficient_valuation (n u N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum B) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN : N ≤ n) (hnode : p ∣ u+N) (i : ℕ) (hi : i ≤ n) :
    w.valuation L (((polynomial n u).map (Int.castRingHom L)).coeff i) =
      if i < N then exp (-((padicValNat p (u+N)*w.asIdeal.ramificationIdx ℤ : ℕ) : ℤ))
      else 1 := by
  rw [coeff_map, coeff_polynomial, if_pos hi]
  simp only [map_natCast]
  rw [Newton.heightOne_valuation_nat hp w (coefficient_pos n u i).ne',
    Nat.factorization_def _ hp, coefficient_padicValNat n u N p i hp hnp hN hnode]
  split_ifs <;> simp

end HeightOne

/-- Every nonunit root at a large-prime node has the exact Newton slope.
The valuation on the splitting field is normalized by its ramification
index above the rational prime. -/
theorem node_root_valuation {L : Type*} [Field L] [NumberField L]
    (n u N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    {x : L} (hx : ((polynomial n u).map (Int.castRingHom L)).IsRoot x)
    (hvx : w.valuation L x < 1) :
    (w.valuation L x)^N =
      exp (-((padicValNat p (u+N)*w.asIdeal.ramificationIdx ℤ : ℕ) : ℤ)) := by
  apply Newton.valuation_root_pow_of_two_levels (w.valuation L)
    (n := n) (w := N) ?_ hN0 hN exp_pos
    (separable_coefficient_valuation n u N p hp w hnp hN hnode) hx hvx
  rw [(monic_polynomial n u).natDegree_map, natDegree_polynomial]

/-- At any prime above the large rational prime, the derivative at every
actual root has the root value to the power `N-1`. This includes unit roots. -/
theorem node_derivative_valuation {L : Type*} [Field L] [NumberField L]
    (n u N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    {x : L} (hx : ((polynomial n u).map (Int.castRingHom L)).IsRoot x) :
    w.valuation L ((((polynomial n u).map (Int.castRingHom L)).derivative).eval x) =
      (w.valuation L x)^(N-1) := by
  let xO : 𝓞 L := ⟨x, by
    refine ⟨polynomial n u, monic_polynomial n u, ?_⟩
    rw [eval₂_eq_eval_map, algebraMap_int_eq]
    exact hx.eq_zero⟩
  have hxO : ((polynomial n u).map (Int.castRingHom (𝓞 L))).IsRoot xO := by
    apply RingOfIntegers.coe_injective (K := L)
    rw [← eval_map_apply, separable_map_polynomial_map, map_zero]
    exact hx.eq_zero
  by_cases hxmem : xO ∈ w.asIdeal
  · have hvx : w.valuation L x < 1 :=
      (w.valuation_lt_one_iff_mem (K := L) xO).mpr hxmem
    apply Newton.valuation_derivative_eval_of_two_levels (w.valuation L)
      (n := n) (N := N) ?_ hN0 hN exp_pos
      (separable_coefficient_valuation n u N p hp w hnp hN hnode) ?_ hx hvx
    · rw [(monic_polynomial n u).natDegree_map, natDegree_polynomial]
    · intro i hi hin
      rw [Newton.heightOne_valuation_nat hp w hi.ne',
        Nat.factorization_eq_zero_of_not_dvd
          (Nat.not_dvd_of_pos_of_lt hi (hin.trans_lt hnp))]
      simp
  · let π := Ideal.Quotient.mk w.asIdeal
    let : CharP ((𝓞 L) ⧸ w.asIdeal) p := residue_charP_of_liesOver hp w.asIdeal
    have hπnode : ((u+N : ℕ) : (𝓞 L) ⧸ w.asIdeal) = 0 :=
      (CharP.cast_eq_zero_iff ((𝓞 L) ⧸ w.asIdeal) p (u+N)).mpr hnode
    have hπx : π xO ≠ 0 := fun h => hxmem (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hπroot : ((polynomial n u).map (Int.castRingHom ((𝓞 L) ⧸ w.asIdeal))).IsRoot
        (π xO) := by
      simpa only [separable_map_polynomial_map] using hxO.map (f := π)
    have hd := separable_residual_derivative_ne_zero n u N hN hπnode hπx hπroot
    let d := (((polynomial n u).map (Int.castRingHom (𝓞 L))).derivative).eval xO
    have hdmem : d ∉ w.asIdeal := by
      intro hmem
      have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      change π d = 0 at hz
      dsimp only [d] at hz
      rw [← eval_map_apply, ← derivative_map, separable_map_polynomial_map] at hz
      exact hd hz
    have hdval : w.valuation L (algebraMap (𝓞 L) L d) = 1 :=
      (w.valuation_eq_one_iff_notMem (K := L) (r := d)).mpr hdmem
    have hxval : w.valuation L x = 1 :=
      (w.valuation_eq_one_iff_notMem (K := L) (r := xO)).mpr hxmem
    have hdeq : algebraMap (𝓞 L) L d =
        (((polynomial n u).map (Int.castRingHom L)).derivative).eval x := by
      dsimp only [d]
      rw [← eval_map_apply, ← derivative_map, separable_map_polynomial_map]
      rfl
    rw [hdeq] at hdval
    rw [hdval, hxval, one_pow]

/-- Every actual root is simple at a large-prime node. No separability
hypothesis is needed to form the splitting field or its integral roots. -/
theorem node_derivative_ne_zero {L : Type*} [Field L] [NumberField L]
    (n u N p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    {x : L} (hx : ((polynomial n u).map (Int.castRingHom L)).IsRoot x) :
    (((polynomial n u).map (Int.castRingHom L)).derivative).eval x ≠ 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hz := hx.eq_zero
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_polynomial, if_pos (Nat.zero_le n)] at hz
    have hc : (coefficient n u 0 : L) ≠ 0 := by
      exact_mod_cast (coefficient_pos n u 0).ne'
    exact hc (by simpa using hz)
  have hval := node_derivative_valuation n u N p hp w hnp hN0 hN hnode hx
  intro hz
  rw [hz, map_zero] at hval
  exact (pow_ne_zero (N-1) ((w.valuation L).ne_zero_iff.mpr hx0)) hval.symm

/-- A split polynomial whose derivative is nonzero at every root is separable. -/
private theorem separable_of_split_simple_roots {K : Type*} [Field K]
    {P : K[X]} (hne : P ≠ 0) (hsplit : P.Splits)
    (hsimple : ∀ x, P.IsRoot x → P.derivative.eval x ≠ 0) : P.Separable := by
  rw [Separable, ← EuclideanDomain.gcd_isUnit_iff, isUnit_iff_degree_eq_zero]
  by_contra hdeg
  obtain ⟨x, hx⟩ := (hsplit.of_dvd hne (EuclideanDomain.gcd_dvd_left P P.derivative)).exists_eval_eq_zero hdeg
  exact hsimple x
    (eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left P P.derivative) hx)
    (eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right P P.derivative) hx)

/-- The rational trimmed exponential is separable whenever it has a
positive-width node at a prime strictly larger than its degree. -/
theorem separable_of_large_prime_node (n u N p : ℕ) (hp : p.Prime)
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    ((polynomial n u).map (Int.castRingHom ℚ)).Separable := by
  let P := (polynomial n u).map (Int.castRingHom ℚ)
  let L := P.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let v := Newton.rationalPrimeHeight p hp
  let : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 L) v.asIdeal
  let := hQ
  let := hQv
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  let : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hQv
  apply (Polynomial.separable_map (algebraMap ℚ L)).mp
  have hsplit : ((polynomial n u).map (Int.castRingHom L)).Splits := by
    simpa only [P, separable_map_polynomial_map] using SplittingField.splits P
  rw [show P.map (algebraMap ℚ L) =
    (polynomial n u).map (Int.castRingHom L) from separable_map_polynomial_map n u _]
  apply separable_of_split_simple_roots ((monic_polynomial n u).map _).ne_zero hsplit
  intro x hx
  exact node_derivative_ne_zero n u N p hp w hnp hN0 hN hnode hx

end Laguerre.Trimmed
