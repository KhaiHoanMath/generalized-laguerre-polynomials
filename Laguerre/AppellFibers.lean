import Laguerre.AppellResultants

/-!
# Rational trace separation for the two-scale Appell family

The first residual is quadratic and has no rational root. Complementation
of subsets preserves the vanishing of each trace polynomial. The two
Sylvester determinants rule out simultaneous vanishing at the remaining
two fibers.
-/

namespace Laguerre.Appell
open Polynomial

theorem residualFamily_natDegree_le {A : Type*} [CommRing A] (N : A) (m : ℕ) (c : A) :
    (residualFamily N m c).natDegree ≤ 2*m := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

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

theorem residualFamily_one {A : Type*} [CommRing A] (N c : A) :
    residualFamily N 1 c = X^2 - C ((1+c)*N)*X + C (c*N*(N-1)) := by
  norm_num [residualFamily, falling, Finset.sum_range_succ, Nat.choose, map_mul, map_add,
    map_sub]
  ring

theorem first_residual_no_rational_root (n c : ℤ) (hn : 5 ≤ n) (hc : 2 ≤ c) (z : ℚ) :
    (residualFamily (n : ℚ) 1 c).eval z ≠ 0 := by
  rw [residualFamily_one]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  intro h
  apply first_discriminant_not_square n c hn hc
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨2*z-(1+c)*n, ?_⟩
  push_cast
  linear_combination -4*h

private theorem subsetTrace_root_iff {K : Type*} [Field K] (r : Multiset K) (z : K) :
    (subsetTracePoly r).eval z = 0 ↔ ∃ t ≤ r, t.sum = z := by
  simp only [subsetTracePoly, eval_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.mem_map, Multiset.mem_powerset]
  constructor
  · rintro ⟨_, ⟨⟨t, ht, rfl⟩, he⟩⟩
    exact ⟨t, ht, (sub_eq_zero.mp (by simpa using he : z-t.sum=0)).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, by simp⟩

private theorem subsetTrace_reflect {K : Type*} [Field K] (r : Multiset K) (z : K) :
    (subsetTracePoly r).eval (r.sum-z) = 0 ↔ (subsetTracePoly r).eval z = 0 := by
  classical
  have forward (z : K) (h : (subsetTracePoly r).eval z = 0) :
      (subsetTracePoly r).eval (r.sum-z) = 0 := by
    obtain ⟨t,ht,rfl⟩ := (subsetTrace_root_iff _ _).mp h
    obtain ⟨u,hu⟩ := exists_add_of_le ht
    apply (subsetTrace_root_iff _ _).mpr
    refine ⟨u, hu ▸ le_add_self, ?_⟩
    rw [hu, Multiset.sum_add]
    ring
  exact ⟨fun h => by simpa using forward _ h, forward z⟩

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

theorem integralTrace_reflection {K : Type*} [Field K] (P : K[X]) (hm : P.Monic)
    (hn : 0 < P.natDegree) (z : K) :
    (integralSubsetTrace P.natDegree P).eval (-P.coeff (P.natDegree-1)-z) = 0 ↔
      (integralSubsetTrace P.natDegree P).eval z = 0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  have crit (x : K) : (integralSubsetTrace P.natDegree P).eval x = 0 ↔
      (subsetTracePoly (P.map φ).roots).eval (φ x) = 0 := by
    rw [← integralTrace_over_closure P hm, eval_map_apply]
    exact (map_eq_zero_iff φ φ.injective).symm
  rw [crit, crit, map_sub, map_neg, ← root_sum P hm hn, subsetTrace_reflect]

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

private theorem quadratic_trace {K : Type*} [Field K] (P : K[X]) (hm : P.Monic) (hd : P.natDegree = 2) :
    integralSubsetTrace 2 P = X*(X+C (P.coeff 1))*P := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hs := IsAlgClosed.splits (P.map φ)
  have hcard : (P.map φ).roots.card = 2 :=
    (splits_iff_card_roots.mp hs).trans ((natDegree_map_eq_of_injective φ.injective P).trans hd)
  obtain ⟨a,b,hr⟩ := Multiset.card_eq_two.mp hcard
  have hP := hs.eq_prod_roots_of_monic (hm.map φ)
  rw [hr] at hP
  have hsum := root_sum P hm (by omega)
  change (P.map φ).roots.sum = -φ (P.coeff (P.natDegree-1)) at hsum
  rw [hr, hd] at hsum
  have hc : φ (P.coeff 1) = -(a+b) := by
    simpa using congrArg Neg.neg hsum.symm
  apply map_injective φ φ.injective
  have hU := integralTrace_over_closure P hm
  change (integralSubsetTrace P.natDegree P).map φ = subsetTracePoly (P.map φ).roots at hU
  rw [hd, hr] at hU
  simp only [hU, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    hc, hP]
  have hb : ({b} : Multiset (AlgebraicClosure K)).powerset = 0 ::ₘ {({b} : Multiset _)} := by
    change (b ::ₘ 0).powerset = _
    rw [Multiset.powerset_cons]
    simp [Multiset.singleton_add]
  change subsetTracePoly (a ::ₘ b ::ₘ 0) = _
  simp [subsetTracePoly, Multiset.powerset_cons, hb, map_neg, map_add]
  ring

/-- The only rational roots of the trace polynomial of the first residual. -/
theorem first_trace_roots (n c : ℤ) (hn : 5 ≤ n) (hc : 2 ≤ c) (z : ℚ) :
    (integralSubsetTrace 2 (residualFamily (n : ℚ) 1 c)).eval z = 0 ↔
      z = 0 ∨ z = (1+c)*n := by
  have ⟨hm,hd,hcoef⟩ := residual_data (n : ℚ) c (m := 1) (Or.inl rfl)
  have hcoef' : (residualFamily (n : ℚ) 1 c).coeff 1 = -((1+c)*n) := by
    simpa using hcoef
  rw [quadratic_trace _ hm hd, hcoef']
  simp only [eval_mul, eval_add, eval_X, eval_C, mul_eq_zero, ← sub_eq_add_neg,
    sub_eq_zero, first_residual_no_rational_root n c hn hc z, or_false]

private theorem scaled_degree_bound {K : Type*} [Field K] (N c a : K) {m : ℕ}
    (h : m = 1 ∨ m = 2 ∨ m = 3) :
    (traceAtScale N m c a).natDegree ≤ 2^(2*m)-2 := by
  obtain ⟨hm,hd,_⟩ := residual_data N c h
  let P := residualFamily N m c
  have hdeg := (integralSubsetTrace_monic_degree P hm).2
  change P.natDegree = 2*m at hd
  rw [hd] at hdeg
  apply le_trans natDegree_comp_le
  have ha : (C a * X).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le a 1
  have hquot : (properIntegralTrace (2*m) P).natDegree = 2^(2*m)-2 := by
    rw [properIntegralTrace, natDegree_divByMonic _ (monic_X.mul (monic_X_add_C _)),
      hdeg, natDegree_X_mul (monic_X_add_C _).ne_zero, natDegree_X_add_C]
  exact (Nat.mul_le_mul_left _ ha).trans_eq (by rw [Nat.mul_one, hquot])

private theorem proper_eval {K : Type*} [Field K] (N c : K) {m : ℕ} (hm : m=2 ∨ m=3)
    (z : K) (hz : z ≠ 0) (hfull : z ≠ m*(1+c)*N) :
    (integralSubsetTrace (2*m) (residualFamily N m c)).eval z = 0 ↔
      (properIntegralTrace (2*m) (residualFamily N m c)).eval z = 0 := by
  obtain ⟨hmon,hd,hcoeff⟩ := residual_data N c (Or.inr hm)
  have hpos : 0 < (residualFamily N m c).natDegree := by rcases hm with rfl | rfl <;> omega
  have h := endpoint_factors _ hmon hpos
  rw [hd, hcoeff] at h
  rw [h]
  simp [hz, ← sub_eq_add_neg, sub_ne_zero.mpr hfull]

/-- A common rational zero of the two scaled proper traces would annihilate
the Sylvester determinant. This statement also covers a drop in degree. -/
theorem proper_evaluations_separate {K : Type*} [Field K] (N c : K) (k l : ℕ) (x : K)
    (hD : obstruction N c k l ≠ 0) :
    (properIntegralTrace 4 (residualFamily N 2 c)).eval (((c+1)*k)*x) ≠ 0 ∨
      (properIntegralTrace 6 (residualFamily N 3 c)).eval (((c+1)*l)*x) ≠ 0 := by
  have hf : (traceAtScale N 2 c ((c+1)*k)).natDegree ≤ 14 :=
    scaled_degree_bound N c _ (Or.inr (Or.inl rfl))
  have hg : (traceAtScale N 3 c ((c+1)*l)).natDegree ≤ 62 :=
    scaled_degree_bound N c _ (Or.inr (Or.inr rfl))
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant _ _ hf hg (Or.inl (by decide))
  contrapose! hD
  have e := congrArg (eval x) he
  simpa [obstruction, eval_add, eval_mul, traceAtScale, eval_comp, hD.1, hD.2] using e.symm

/-- The four fiber evaluations, with the zeroth fiber equal to the centered trace. -/
noncomputable def fiberValue (N c z d : ℚ) (m : ℕ) : ℚ :=
  if m=0 then z else (integralSubsetTrace (2*m) (residualFamily N m c)).eval (z+m*(1+c)*d)

private theorem fiber_reflection (N c z d : ℚ) (m : ℕ) (hm : m ≤ 3) :
    fiberValue N c (-z) (N-d) m = 0 ↔ fiberValue N c z d m = 0 := by
  by_cases hz : m=0
  · simp [fiberValue, hz]
  have hh : m=1 ∨ m=2 ∨ m=3 := by omega
  obtain ⟨hmon,hdeg,hcoef⟩ := residual_data N c hh
  have pos : 0 < (residualFamily N m c).natDegree := by omega
  have he := integralTrace_reflection _ hmon pos (z+m*(1+c)*d)
  rw [hdeg, hcoef, neg_neg] at he
  simpa only [fiberValue, if_neg hz, show -z+m*(1+c)*(N-d) = m*(1+c)*N-(z+m*(1+c)*d) by ring] using he

private theorem later_fibers (N c z d : ℚ) (k l : ℕ)
    (hD : obstruction N c k l ≠ 0) (h2 : z+2*(1+c)*d = ((c+1)*k)*d)
    (h3 : z+3*(1+c)*d = ((c+1)*l)*d)
    (h20 : z+2*(1+c)*d ≠ 0) (h2f : z+2*(1+c)*d ≠ 2*(1+c)*N)
    (h30 : z+3*(1+c)*d ≠ 0) (h3f : z+3*(1+c)*d ≠ 3*(1+c)*N) :
    ∃ j : ℕ, (j=2 ∨ j=3) ∧ fiberValue N c z d j ≠ 0 := by
  rcases proper_evaluations_separate N c k l d hD with h | h
  · refine ⟨2, Or.inl rfl, ?_⟩
    have e := (proper_eval N c (m := 2) (Or.inl rfl) _ h20 h2f).not
    simpa only [fiberValue, if_neg (by decide : (2 : ℕ) ≠ 0), Nat.cast_ofNat] using e.mpr (h2 ▸ h)
  · refine ⟨3, Or.inr rfl, ?_⟩
    have e := (proper_eval N c (m := 3) (Or.inr rfl) _ h30 h3f).not
    simpa only [fiberValue, if_neg (by decide : (3 : ℕ) ≠ 0), Nat.cast_ofNat] using e.mpr (h3 ▸ h)

private theorem negative_case (N c d : ℚ) (hc : 0 < 1+c) (hd : 0 < d) (hdN : d < N)
    (hD : obstruction N c 1 2 ≠ 0) :
    ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧ fiberValue N c (-((1+c)*d)) d i ≠ 0 ∧
      fiberValue N c (-((1+c)*d)) d j ≠ 0 := by
  have h₁ := mul_pos hc hd
  have h₂ := mul_lt_mul_of_pos_left hdN hc
  have ⟨j,hj,hval⟩ := later_fibers N c (-((1+c)*d)) d 1 2 hD
    (by push_cast; ring) (by push_cast; ring) (by nlinarith) (by nlinarith)
    (by nlinarith) (by nlinarith)
  exact ⟨0,j,by omega,by omega,by simpa [fiberValue] using (neg_ne_zero.mpr h₁.ne'),hval⟩

/-- Four-fiber separation for every rational centered trace and every
rational `d` with `0 < d < n`, in particular every proper factor degree. -/
theorem four_fiber_separation (n c : ℤ) (hn : 6 ≤ n) (hc : 2 ≤ c) (z d : ℚ)
    (hd : 0 < d) (hdN : d < n)
    (h0 : obstruction (n : ℚ) c 2 3 ≠ 0) (h1 : obstruction (n : ℚ) c 1 2 ≠ 0) :
    ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧ fiberValue n c z d i ≠ 0 ∧ fiberValue n c z d j ≠ 0 := by
  have hpos : 0 < 1+(c : ℚ) := by exact_mod_cast (by omega : 0 < 1+c)
  have hmul := mul_pos hpos hd
  have hineq := mul_lt_mul_of_pos_left hdN hpos
  have first : fiberValue n c z d 1 = 0 ↔ z+(1+c)*d=0 ∨ z+(1+c)*d=(1+c)*n := by
    simpa [fiberValue] using first_trace_roots n c (by omega) hc (z+(1+c)*d)
  by_cases hz : z=0
  · subst z
    have ⟨j,hj,hval⟩ := later_fibers n c 0 d 2 3 h0
      (by push_cast; ring) (by push_cast; ring) (by nlinarith) (by nlinarith)
      (by nlinarith) (by nlinarith)
    exact ⟨1,j,by omega,by omega,first.not.mpr (by push Not; exact ⟨by linarith,by linarith⟩),hval⟩
  by_cases hf : fiberValue n c z d 1 = 0
  · rcases first.mp hf with ha | ha
    · have he : z = -((1+c)*d) := by linarith
      rw [he]
      exact negative_case n c d hpos hd hdN h1
    · have he : -z = -((1+c)*((n : ℚ)-d)) := by linarith
      obtain ⟨i,j,hij,hj,hi,hh⟩ := negative_case n c ((n : ℚ)-d) hpos (by linarith) (by linarith) h1
      rw [← he] at hi hh
      exact ⟨i,j,hij,hj,(fiber_reflection n c z d i (by omega)).not.mp hi,
        (fiber_reflection n c z d j hj).not.mp hh⟩
  exact ⟨0,1,by decide,by decide,by simpa [fiberValue] using hz,hf⟩

attribute [local irreducible] obstruction
/-- The specialization in the scale of either obstruction determinant. -/
noncomputable def scaleTest (k l : ℕ) : ℤ[X] := obstruction 11 X k l

private theorem eval_obstruction (P Q : ℤ[X]) (k l : ℕ) (t : ℤ) :
    (obstruction P Q k l).eval t = obstruction (P.eval t) (Q.eval t) k l :=
  map_obstruction (evalRingHom t) P Q k l

theorem scaleTest_eval (k l : ℕ) (c : ℤ) :
    (scaleTest k l).eval c = obstruction (11 : ℤ) c k l :=
  (eval_obstruction (11 : ℤ[X]) X k l c).trans
    (congrArg₂ (fun N C : ℤ => obstruction N C k l) (eval_ofNat ..) eval_X)

/-- The scales for which the test at degree eleven does not exclude the
two exceptional traces. -/
def exceptionalScales : Set ℤ :=
  {c | 2 ≤ c ∧ (obstruction (11 : ℤ) c 2 3 = 0 ∨ obstruction (11 : ℤ) c 1 2 = 0)}

theorem two_not_exceptional : 2 ∉ exceptionalScales := by
  intro he
  exact he.2.elim integer_obstructions_nonzero.1 integer_obstructions_nonzero.2

theorem finite_exceptional_scales : exceptionalScales.Finite := by
  have finite_one (k l : ℕ) (h : obstruction (11 : ℤ) 2 k l ≠ 0) :
      Set.Finite {c : ℤ | obstruction (11 : ℤ) c k l = 0} := by
    have testnz : scaleTest k l ≠ 0 := by
      intro hz
      exact h ((scaleTest_eval k l 2).symm.trans (hz ▸ eval_zero))
    apply (finite_setOfPred_isRoot testnz).subset
    intro c hc
    exact (scaleTest_eval k l c).trans hc
  exact ((finite_one 2 3 integer_obstructions_nonzero.1).union
    (finite_one 1 2 integer_obstructions_nonzero.2)).subset (fun _ hx => hx.2)

/-- For each scale that passes the test at `N=11`, the relevant
determinant is nonzero in every sufficiently large degree. -/
theorem eventually_nonzero_at_scale (c : ℤ) (k l : ℕ) (hc : obstruction (11 : ℤ) c k l ≠ 0) :
    ∃ M : ℤ, ∀ n : ℤ, M < n → obstruction n c k l ≠ 0 := by
  let D : ℤ[X] := obstruction X (C c) k l
  have e (n : ℤ) : D.eval n = obstruction n c k l :=
    (eval_obstruction X (C c) k l n).trans
      (congrArg₂ (fun N C : ℤ => obstruction N C k l) eval_X (eval_C ..))
  have hD : D ≠ 0 := by
    intro hz
    exact hc ((e 11).symm.trans (hz ▸ eval_zero))
  obtain ⟨M,hM⟩ := D.exists_max_root hD
  refine ⟨M, fun n hn he => ?_⟩
  exact (not_le.mpr hn) (hM n ((e n).trans he))

/-- Each fixed integer scale outside the finite exceptional set satisfies
the rational four-fiber condition in every sufficiently large degree. -/
theorem eventually_four_fibers (c : ℤ) (hc : 2 ≤ c) (htest : c ∉ exceptionalScales) :
    ∃ M : ℤ, ∀ n : ℤ, M < n → ∀ z d : ℚ, 0 < d → d < n →
      ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧ fiberValue n c z d i ≠ 0 ∧ fiberValue n c z d j ≠ 0 := by
  obtain ⟨M₀,hM₀⟩ := eventually_nonzero_at_scale c 2 3 (fun h => htest ⟨hc,Or.inl h⟩)
  obtain ⟨M₁,hM₁⟩ := eventually_nonzero_at_scale c 1 2 (fun h => htest ⟨hc,Or.inr h⟩)
  refine ⟨max (max M₀ M₁) 5, fun n hn z d hd hdN => ?_⟩
  have transfer (k l : ℕ) (h : obstruction n c k l ≠ 0) : obstruction (n : ℚ) c k l ≠ 0 := by
    have he := map_obstruction (Int.castRingHom ℚ) n c k l
    change (Int.castRingHom ℚ) (obstruction n c k l) = obstruction (n : ℚ) c k l at he
    rw [← he]
    change (↑(obstruction n c k l) : ℚ) ≠ 0
    exact_mod_cast h
  exact four_fiber_separation n c (by omega) hc z d hd hdN
    (transfer _ _ (hM₀ n (by omega))) (transfer _ _ (hM₁ n (by omega)))

end Laguerre.Appell
