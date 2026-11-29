import Laguerre.TrimmedInertia
import Mathlib.Data.Rat.Lemmas

/-!
# Exact discriminant valuations at trimmed exponential nodes

The resultant is the product of derivative values. The proved derivative
valuation at every root, followed by Vieta's formula, gives the exact
discriminant valuation `v_p(u+N)*(N-1)`. Odd valuation excludes a square
discriminant. Combining an even-width node of odd height with a suitable
prime-width node gives the full symmetric group under irreducibility.
-/

noncomputable section
namespace Laguerre.Trimmed
open Polynomial Finset IsDedekindDomain NumberField WithZero
open scoped Classical

private theorem map_discr_of_monic {K : Type*} [Field K]
    (P : ℤ[X]) (hm : P.Monic) (hn : 0 < P.natDegree) :
    (P.discr : K) = (P.map (Int.castRingHom K)).discr := by
  let φ := Int.castRingHom K
  have hd := hm.natDegree_map φ
  have hn' : 0 < (P.map φ).natDegree := by rwa [hd]
  have h := congrArg φ (resultant_deriv (natDegree_pos_iff_degree_pos.mp hn))
  rw [← resultant_map_map, ← derivative_map P φ, ← hd,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hn'),
    (hm.map φ).leadingCoeff, hm.leadingCoeff] at h
  simp only [mul_one, map_mul, map_pow, map_neg, map_one] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (by simp : (-1 : K) ≠ 0)) h).symm

private theorem valuation_discr_of_derivative_values
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (P : K[X]) (hm : P.Monic) (hs : P.Splits)
    (hn : 0 < P.natDegree) (k : ℕ)
    (hder : ∀ x ∈ P.roots, v (P.derivative.eval x) = (v x)^k) :
    v P.discr = (v (P.coeff 0))^k := by
  have hr := resultant_eq_prod_eval P P.derivative (P.natDegree-1)
    (natDegree_derivative_le P) hs
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hn), hm.leadingCoeff,
    one_pow, mul_one, one_mul] at hr
  have hv := congrArg v hr
  simp only [map_mul, map_pow, v.map_neg, map_one, one_pow,
    one_mul, map_multiset_prod, Multiset.map_map, Function.comp_def] at hv
  have hzero := congrArg v (hs.coeff_zero_eq_prod_roots_of_monic hm)
  simp only [map_mul, map_pow, v.map_neg, map_one, one_pow,
    one_mul, map_multiset_prod] at hzero
  calc
    v P.discr = (P.roots.map (fun x => v (P.derivative.eval x))).prod := hv
    _ = (P.roots.map (fun x => (v x)^k)).prod := by
      apply congrArg Multiset.prod
      exact Multiset.map_congr rfl hder
    _ = (P.roots.map v).prod^k := Multiset.prod_map_pow
    _ = (v (P.coeff 0))^k := by rw [← hzero]

private theorem valuation_int_natAbs {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (z : ℤ) :
    v (z : K) = v (z.natAbs : K) := by
  cases z with
  | ofNat a => simp
  | negSucc a => simpa using v.map_neg ((a : K)+1)

/-- The exact valuation of the actual integer discriminant at any
large-prime node, with separability already proved from that node. -/
theorem node_discriminant_valuation (n u N p : ℕ) (hp : p.Prime)
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    padicValInt p (polynomial n u).discr = padicValNat p (u+N)*(N-1) := by
  let L := (rationalPolynomial n u).SplittingField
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
  let P := (polynomial n u).map (Int.castRingHom L)
  let D : ℤ := (polynomial n u).discr
  let e := padicValNat p (u+N)
  let r := w.asIdeal.ramificationIdx ℤ
  have hdeg : (polynomial n u).natDegree = n := natDegree_polynomial n u
  have hdegP : P.natDegree = n := by
    rw [(monic_polynomial n u).natDegree_map, natDegree_polynomial]
  have hmonic : P.Monic := (monic_polynomial n u).map _
  have hsplit : P.Splits := by
    have h := SplittingField.splits (rationalPolynomial n u)
    simpa only [rationalPolynomial, Polynomial.map_map, RingHom.eq_intCast'] using h
  have hvalue : w.valuation L (D : L) = exp (-((e*(N-1)*r : ℕ) : ℤ)) := by
    rw [map_discr_of_monic (polynomial n u) (monic_polynomial n u) (by omega)]
    rw [valuation_discr_of_derivative_values (w.valuation L) P hmonic hsplit
      (by omega) (N-1) (fun x hx =>
        node_derivative_valuation n u N p hp w hnp hN0 hN hnode
          ((Polynomial.mem_roots hmonic.ne_zero).mp hx))]
    rw [coeff_map, coeff_polynomial, if_pos (Nat.zero_le n)]
    simp only [map_natCast]
    rw [Newton.heightOne_valuation_nat hp w (coefficient_pos n u 0).ne',
      Nat.factorization_def _ hp, coefficient_padicValNat n u N p 0 hp hnp hN hnode,
      if_pos hN0, ← exp_nsmul, Int.nsmul_eq_mul]
    congr 1
    dsimp [e, r]
    push_cast
    ring
  have hD0 : D ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, map_zero] at hvalue
    exact exp_pos.ne' hvalue.symm
  have hvalD : w.valuation L (D : L) =
      exp (-((padicValInt p D*r : ℕ) : ℤ)) := by
    rw [valuation_int_natAbs, Newton.heightOne_valuation_nat hp w (Int.natAbs_ne_zero.mpr hD0),
      Nat.factorization_def _ hp]
    rfl
  have heq := congrArg WithZero.log (hvalD.symm.trans hvalue)
  simp only [log_exp] at heq
  have hprod : padicValInt p D*r = (e*(N-1))*r := by
    exact_mod_cast neg_inj.mp heq
  exact Nat.mul_right_cancel (Newton.heightOne_ramification_pos hp w) hprod

private theorem not_isSquare_of_odd_padicValInt (p : ℕ) (hp : p.Prime)
    {z : ℤ} (hodd : Odd (padicValInt p z)) : ¬IsSquare z := by
  let : Fact p.Prime := ⟨hp⟩
  rintro ⟨a, rfl⟩
  by_cases ha : a = 0
  · simp [ha] at hodd
  · rw [padicValInt.mul ha ha] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨padicValInt p a, rfl⟩

/-- An odd node contribution excludes a square rational discriminant. -/
theorem discriminant_not_isSquare_of_odd_node (n u N p : ℕ) (hp : p.Prime)
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (hodd : Odd (padicValNat p (u+N)*(N-1))) :
    ¬IsSquare (rationalPolynomial n u).discr := by
  have hpos : 0 < (polynomial n u).natDegree := by rw [natDegree_polynomial]; omega
  rw [← map_discr_of_monic (polynomial n u) (monic_polynomial n u) hpos]
  apply Rat.isSquare_intCast_iff.not.mpr
  apply not_isSquare_of_odd_padicValInt p hp
  rwa [node_discriminant_valuation n u N p hp hnp hN0 hN hnode]

/-- An even node width and odd node height give a nonsquare discriminant. -/
theorem discriminant_not_isSquare_of_even_node (n u N p : ℕ) (hp : p.Prime)
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (hEven : Even N) (hOdd : Odd (padicValNat p (u+N))) :
    ¬IsSquare (rationalPolynomial n u).discr := by
  have hpred : Odd (N-1) := by
    obtain ⟨k, hk⟩ := hEven
    refine ⟨k-1, ?_⟩
    omega
  exact discriminant_not_isSquare_of_odd_node n u N p hp hnp hN0 hN hnode (hOdd.mul hpred)

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Two explicit arithmetic nodes give the full symmetric image:
a large prime-width cycle and an even-width node of odd height. -/
theorem symmetric_image_of_prime_and_even_nodes (n u N p M q : ℕ)
    (hf : Irreducible (rationalPolynomial n u))
    (hNp : N.Prime) (hp : p.Prime) (hnp : n < p)
    (hlarge : n < 2*N) (hfixed : N+3 ≤ n)
    (hnode : p ∣ u+N) (hval : ¬N ∣ padicValNat p (u+N))
    (hq : q.Prime) (hnq : n < q) (hM0 : 0 < M) (hM : M ≤ n)
    (hnode' : q ∣ u+M) (hEven : Even M) (hOdd : Odd (padicValNat q (u+M))) :
    (Gal.galActionHom (rationalPolynomial n u) ℂ).range = ⊤ :=
  symmetric_image_of_prime_node n u N p hf hNp hp hnp hlarge hfixed hnode hval
    (discriminant_not_isSquare_of_even_node n u M q hq hnq hM0 hM hnode' hEven hOdd)

end Laguerre.Trimmed
