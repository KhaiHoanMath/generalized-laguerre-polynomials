import Laguerre.AppellFibers
import Laguerre.AppellParameterDegrees
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reciprocity and exact parameter degrees for the Appell obstructions

Interchanging the two residual summation indices proves that replacing
`c` by `c⁻¹` and scaling every root by `c` recovers the original residual.
The integral subset trace counts every subset with its multiplicity, so
it commutes with the same root scaling.  Removing the empty and full
subsets preserves this identity.

After the substitution `Z = (c+1)*a*X`, the proper trace is reciprocal of
weight `2^(2*m)-2`.  A polynomial reciprocal of weight `d` has degree at
most `d`; specialization followed by descent from the fraction field
therefore bounds every proper trace coefficient by `14` or `62`.
The fixed-size Sylvester determinant then gives the exact parameter
degree bound `1736` for each Appell obstruction, over any
characteristic-zero integral domain.
-/

noncomputable section
open Polynomial Finset
namespace Laguerre.Appell
open Laguerre

private theorem powerset_map {A B : Type*} (f : A → B) (s : Multiset A) :
    (s.map f).powerset = s.powerset.map (Multiset.map f) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [Multiset.powerset_cons, ih, Multiset.map_map]

private theorem prod_scale {K : Type*} [Field K] (s : Multiset K) (c : K) :
    ((s.map fun a => X - C a).prod).scaleRoots c =
      (s.map fun a => X - C (a*c)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons,
      Polynomial.mul_scaleRoots_of_noZeroDivisors, X_sub_C_scaleRoots, ih]

/-- Scaling all roots scales all subset sums, including their multiplicities. -/
theorem subsetTracePoly_scaleRoots {K : Type*} [Field K] (s : Multiset K) (c : K) :
    subsetTracePoly (s.map (fun a => a*c)) = (subsetTracePoly s).scaleRoots c := by
  have h (t : Multiset K) : (t.map (fun a => a*c)).sum = t.sum*c := by
    simpa using (Multiset.sum_map_mul_right (s := t) (f := id) (a := c))
  change ((s.map _).powerset.map _).prod = _
  rw [powerset_map, Multiset.map_map]
  simp only [Function.comp_def, h]
  simpa [subsetTracePoly, Multiset.map_map, Function.comp_def] using
    (prod_scale (s.powerset.map Multiset.sum) c).symm

private theorem integralSubsetTrace_scaleRoots_split {K : Type*} [Field K]
    (P : K[X]) (hm : P.Monic) (hs : P.Splits) (c : K) (hc : c ≠ 0) :
    integralSubsetTrace P.natDegree (P.scaleRoots c) =
      (integralSubsetTrace P.natDegree P).scaleRoots c := by
  rw [← natDegree_scaleRoots P c, integralSubsetTrace_eq_roots _
    ((monic_scaleRoots_iff c).mpr hm) (hs.scaleRoots c),
    natDegree_scaleRoots, integralSubsetTrace_eq_roots P hm hs,
    roots_scaleRoots P (isUnit_iff_ne_zero.mpr hc)]
  simpa [mul_comm] using subsetTracePoly_scaleRoots P.roots c

/-- The universal integral subset trace commutes with nonzero root scaling. -/
theorem integralSubsetTrace_scaleRoots {K : Type*} [Field K]
    (P : K[X]) (hm : P.Monic) (c : K) (hc : c ≠ 0) :
    integralSubsetTrace P.natDegree (P.scaleRoots c) =
      (integralSubsetTrace P.natDegree P).scaleRoots c := by
  let φ := algebraMap K (AlgebraicClosure K)
  apply Polynomial.map_injective φ φ.injective
  rw [map_integralSubsetTrace, map_scaleRoots _ _ φ (by simp [hm.leadingCoeff]),
    map_scaleRoots _ _ φ (by
      rw [(integralSubsetTrace_monic_degree P hm).1.leadingCoeff]
      exact one_ne_zero), map_integralSubsetTrace]
  rw [← natDegree_map_eq_of_injective φ.injective P]
  exact integralSubsetTrace_scaleRoots_split (P.map φ) (hm.map φ) (IsAlgClosed.splits _)
    (φ c) ((_root_.map_ne_zero φ).mpr hc)

private theorem integralTrace_over_closure {K : Type*} [Field K] (P : K[X]) (hm : P.Monic) :
    let φ := algebraMap K (AlgebraicClosure K)
    (integralSubsetTrace P.natDegree P).map φ = subsetTracePoly (P.map φ).roots := by
  let φ := algebraMap K (AlgebraicClosure K)
  change (integralSubsetTrace P.natDegree P).map φ = subsetTracePoly (P.map φ).roots
  rw [map_integralSubsetTrace, ← natDegree_map_eq_of_injective φ.injective (p := P)]
  exact integralSubsetTrace_eq_roots _ (hm.map φ) (IsAlgClosed.splits _)

private theorem root_sum {K : Type*} [Field K] (P : K[X]) (hm : P.Monic) (hn : 0 < P.natDegree) :
    let φ := algebraMap K (AlgebraicClosure K)
    (P.map φ).roots.sum = -φ (P.coeff (P.natDegree-1)) := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hd : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective φ.injective P
  have h := (IsAlgClosed.splits (P.map φ)).nextCoeff_eq_neg_sum_roots_of_monic (hm.map φ)
  rw [nextCoeff_of_natDegree_pos (hd ▸ hn), coeff_map, hd] at h
  simpa only [neg_neg] using congrArg Neg.neg h.symm

private theorem endpoint_factors {K : Type*} [Field K] (P : K[X]) (hm : P.Monic)
    (hn : 0 < P.natDegree) :
    integralSubsetTrace P.natDegree P =
      (X*(X+C (P.coeff (P.natDegree-1)))) * properIntegralTrace P.natDegree P := by
  classical
  let φ := algebraMap K (AlgebraicClosure K)
  let r := (P.map φ).roots
  have hr : r ≠ 0 := by
    have hcard : r.card = P.natDegree :=
      (splits_iff_card_roots.mp (IsAlgClosed.splits (P.map φ))).trans (natDegree_map_eq_of_injective φ.injective P)
    intro h
    rw [h, Multiset.card_zero] at hcard
    omega
  have hs : 0 ::ₘ {r} ≤ r.powerset :=
    (Multiset.cons_le_of_notMem (by simpa using hr.symm)).mpr
      ⟨r.zero_mem_powerset, Multiset.singleton_le.mpr r.self_mem_powerset⟩
  obtain ⟨u,hu⟩ := exists_add_of_le hs
  let Q := (u.map fun t => X-C t.sum).prod
  have hfac : subsetTracePoly r = (X*(X-C r.sum))*Q := by
    simp [subsetTracePoly, hu, Q, mul_assoc]
  apply map_injective φ φ.injective
  have he : φ (P.coeff (P.natDegree-1)) = -r.sum := by
    simpa only [neg_neg] using congrArg Neg.neg (root_sum P hm hn).symm
  have hU : (integralSubsetTrace P.natDegree P).map φ = subsetTracePoly r := integralTrace_over_closure P hm
  simp only [properIntegralTrace, map_divByMonic φ (monic_X.mul (monic_X_add_C _)),
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hU,
    he, map_neg, ← sub_eq_add_neg, hfac, mul_divByMonic_cancel_left, Monic.mul,
    monic_X, monic_X_sub_C]

/-- Removing the empty and full subset factors preserves root scaling. -/
theorem properIntegralTrace_scaleRoots {K : Type*} [Field K]
    (P : K[X]) (hm : P.Monic) (hn : 0 < P.natDegree) (c : K) (hc : c ≠ 0) :
    properIntegralTrace P.natDegree (P.scaleRoots c) =
      (properIntegralTrace P.natDegree P).scaleRoots c := by
  have hcnext : (P.scaleRoots c).coeff (P.natDegree-1) = P.coeff (P.natDegree-1)*c := by
    rw [coeff_scaleRoots, show P.natDegree-(P.natDegree-1)=1 by omega, pow_one]
  have hX : (X : K[X]).scaleRoots c = X := by
    simpa using (X_add_C_scaleRoots (0 : K) c)
  have hD : (X*(X+C (P.coeff (P.natDegree-1)))).scaleRoots c =
      X*(X+C ((P.scaleRoots c).coeff (P.natDegree-1))) := by
    rw [mul_scaleRoots_of_noZeroDivisors, hX, X_add_C_scaleRoots, hcnext]
  apply mul_left_cancel₀ (monic_X.mul (monic_X_add_C
    ((P.scaleRoots c).coeff (P.natDegree-1)))).ne_zero
  rw [← hD, ← mul_scaleRoots_of_noZeroDivisors, ← endpoint_factors P hm hn]
  rw [hD, ← natDegree_scaleRoots P c,
    ← endpoint_factors (P.scaleRoots c) ((monic_scaleRoots_iff c).mpr hm)
      (by simpa using hn), natDegree_scaleRoots]
  exact integralSubsetTrace_scaleRoots P hm c hc

private theorem residual_data {A : Type*} [CommRing A] [Nontrivial A] (N c : A) {m : ℕ}
    (hm : m = 1 ∨ m = 2 ∨ m = 3) :
    (residualFamily N m c).Monic ∧ (residualFamily N m c).natDegree = 2*m ∧
      (residualFamily N m c).coeff (2*m-1) = -(m*(1+c)*N) := by
  have hlead : (residualFamily N m c).coeff (2*m) = 1 := by
    simp only [residualFamily, finsetSum_coeff, coeff_C_mul_X_pow]
    rcases hm with rfl | rfl | rfl <;> norm_num [Finset.sum_range_succ, falling, Nat.choose]
  have hle := residualFamily_natDegree_le N m c
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hle (hlead.trans_ne one_ne_zero)
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hlead, hd, ?_⟩
  simp only [residualFamily, finsetSum_coeff, coeff_C_mul_X_pow]
  rcases hm with rfl | rfl | rfl <;> norm_num [Finset.sum_range_succ, falling, Nat.choose] <;> ring

/-- The two-scale residual is reciprocal under `c ↦ c⁻¹` and root scaling by `c`. -/
theorem residualFamily_reciprocity {K : Type*} [Field K] (N c : K) (hc : c ≠ 0)
    {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) :
    (residualFamily N m c⁻¹).scaleRoots c = residualFamily N m c := by
  have hd := (residual_data N c⁻¹ hm).2.1
  ext k
  rw [coeff_scaleRoots, hd]
  simp only [residualFamily, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  by_cases hk : 2*m-(j+i)=k
  · have he : 2*m-k=j+i := by omega
    simp only [Nat.add_comm i j, if_pos hk.symm, he]
    rw [pow_add]
    simp only [inv_pow]
    field_simp [hc]
    ring
  · simp [Ne.symm hk, Nat.add_comm i j]

/-- The proper trace inherits the reciprocal root-scaling identity. -/
theorem properIntegralTrace_reciprocity {K : Type*} [Field K] (N c : K) (hc : c ≠ 0)
    {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) :
    (properIntegralTrace (2*m) (residualFamily N m c⁻¹)).scaleRoots c =
      properIntegralTrace (2*m) (residualFamily N m c) := by
  have hd := (residual_data N c⁻¹ hm).2.1
  have h := properIntegralTrace_scaleRoots (residualFamily N m c⁻¹) (residual_data N c⁻¹ hm).1
    (by rw [hd]; rcases hm with rfl | rfl | rfl <;> norm_num) c hc
  rw [hd, residualFamily_reciprocity N c hc hm] at h
  exact h.symm

private theorem properTrace_degree {K : Type*} [Field K] (N c : K)
    {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) :
    (properIntegralTrace (2*m) (residualFamily N m c)).natDegree = 2^(2*m)-2 := by
  have hdata := residual_data N c hm
  have hdeg := (integralSubsetTrace_monic_degree _ hdata.1).2
  rw [hdata.2.1] at hdeg
  rw [properIntegralTrace, natDegree_divByMonic _ (monic_X.mul (monic_X_add_C _)),
    hdeg, natDegree_X_mul (monic_X_add_C _).ne_zero, natDegree_X_add_C]

/-- After the Appell trace substitution, reciprocity has the proper trace degree as weight. -/
theorem traceAtScale_reciprocity {K : Type*} [Field K] (N c a : K) (hc : c ≠ 0)
    {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) :
    traceAtScale N m c ((c+1)*a) =
      C (c^(2^(2*m)-2))*traceAtScale N m c⁻¹ ((c⁻¹+1)*a) := by
  have he : (c+1)*a = c*((c⁻¹+1)*a) := by field_simp; ring
  ext j
  simp only [traceAtScale, comp_C_mul_X_coeff, coeff_C_mul]
  rw [← properIntegralTrace_reciprocity N c hc hm, coeff_scaleRoots,
    properTrace_degree N c⁻¹ hm]
  by_cases hj : j ≤ 2^(2*m)-2
  · rw [he, mul_pow]
    have hp : c^(2^(2*m)-2-j)*c^j = c^(2^(2*m)-2) := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    linear_combination
      (properIntegralTrace (2*m) (residualFamily N m c⁻¹)).coeff j *
        (((c⁻¹+1)*a)^j) * hp
  · have hz : (properIntegralTrace (2*m) (residualFamily N m c⁻¹)).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [properTrace_degree N c⁻¹ hm]; omega)
    rw [hz]
    ring


private theorem natDegree_le_of_reciprocal {K : Type*} [Field K] [Infinite K]
    (P : K[X]) (d : ℕ)
    (h : ∀ c : K, c ≠ 0 → P.eval c = c^d * P.eval c⁻¹) :
    P.natDegree ≤ d := by
  by_cases hP : P = 0
  · simp [hP]
  have heq : P * X^P.natDegree = X^d * P.reverse := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Set.Infinite {c : K | c ≠ 0} := by
      have he : {c : K | c ≠ 0} = ({0} : Set K)ᶜ := by ext c; simp
      rw [he]
      exact (Set.finite_singleton (0 : K)).infinite_compl
    apply hi.mono
    intro c hc
    change c ≠ 0 at hc
    change (P * X^P.natDegree).eval c = (X^d * P.reverse).eval c
    let : Invertible (c⁻¹) := invertibleOfNonzero (inv_ne_zero hc)
    have hr := eval₂_reverse_mul_pow (RingHom.id K) c⁻¹ P
    simp only [invOf_eq_inv, inv_inv, eval₂_id] at hr
    have hr' := congrArg (fun z : K => z*c^P.natDegree) hr
    simp only [mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, mul_one] at hr'
    simp only [eval_mul, eval_pow, eval_X, h c hc]
    rw [hr']
    ring
  have hd : P.natDegree + P.natDegree ≤ d + P.natDegree := by
    calc
      P.natDegree + P.natDegree = (P * X^P.natDegree).natDegree := by
        rw [natDegree_mul hP (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
      _ = (X^d * P.reverse).natDegree := congrArg Polynomial.natDegree heq
      _ ≤ (X^d : K[X]).natDegree + P.reverse.natDegree := natDegree_mul_le
      _ ≤ d + P.natDegree := by rw [natDegree_X_pow]; exact Nat.add_le_add_left P.reverse_natDegree_le d
  omega

open Laguerre

private theorem traceAtScale_coefficient_parameter_degree_field {K : Type*} [Field K] [Infinite K]
    (N a : K) {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) (j : ℕ) :
    ((traceAtScale (C N) m X ((X+1)*C a)).coeff j).natDegree ≤ 2^(2*m)-2 := by
  let Q := traceAtScale (C N) m X ((X+1)*C a)
  have heval (c : K) : (Q.coeff j).eval c =
      (traceAtScale N m c ((c+1)*a)).coeff j := by
    have he := congrArg (fun P : K[X] => P.coeff j)
      (map_traceAtScale (Polynomial.evalRingHom c) (C N) m X ((X+1)*C a))
    simpa [Q] using he
  apply natDegree_le_of_reciprocal
  intro c hc
  rw [heval c, heval c⁻¹]
  have hs := congrArg (fun P : K[X] => P.coeff j)
    (traceAtScale_reciprocity N c a hc hm)
  simpa only [coeff_C_mul] using hs

/-- Every coefficient of the scaled proper trace has parameter degree at most `2^(2*m)-2`. -/
theorem traceAtScale_coefficient_parameter_degree {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R] (N a : R)
    {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) (j : ℕ) :
    ((traceAtScale (C N) m X ((X+1)*C a)).coeff j).natDegree ≤ 2^(2*m)-2 := by
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hinj : Function.Injective φ := IsFractionRing.injective R K
  let : CharZero K := (RingHom.charZero_iff hinj).mp inferInstance
  have he := congrArg (fun P : K[X][X] => P.coeff j)
    (map_traceAtScale (Polynomial.mapRingHom φ) (C N) m X ((X+1)*C a))
  simp only [coeff_map, coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one] at he
  have hd := traceAtScale_coefficient_parameter_degree_field (φ N) (φ a) hm j
  rw [← he, natDegree_map_eq_of_injective hinj] at hd
  exact hd

/-- Each Appell obstruction has parameter degree at most `1736`, for every pair of natural multipliers. -/
theorem obstruction_parameter_degree {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R] (N : R) (k l : ℕ) :
    (obstruction (C N) X k l).natDegree ≤ 1736 := by
  unfold obstruction
  apply Laguerre.Appell.natDegree_resultant_le_1736
  · intro j
    simpa using traceAtScale_coefficient_parameter_degree N (k : R)
      (m := 2) (Or.inr (Or.inl rfl)) j
  · intro j
    simpa using traceAtScale_coefficient_parameter_degree N (l : R)
      (m := 3) (Or.inr (Or.inr rfl)) j

end Laguerre.Appell
