import BakerWustholz.BWPublic005

/-!
# Uniform analytic bounds for auxiliary polynomials

Coefficient mass is the sum of the absolute values of a polynomial's
coefficients. Coordinate degree bounds control evaluation on an exponential
curve independently of any particular linear form. The invariant derivations
used by the general Baker--Wüstholz zero estimate admit corresponding
coefficient and degree bounds.
-/

noncomputable section
namespace Laguerre
open scoped BigOperators
open MvPolynomial

/-- Sum of the absolute values of the coefficients. -/
def mvCoefficientMass {σ : Type*} (P : MvPolynomial σ ℂ) : ℝ :=
  ∑ d ∈ P.support, ‖P.coeff d‖

@[simp] theorem mvCoefficientMass_zero {σ : Type*} :
    mvCoefficientMass (0 : MvPolynomial σ ℂ) = 0 := by
  classical
  simp [mvCoefficientMass]

theorem mvCoefficientMass_nonneg {σ : Type*} (P : MvPolynomial σ ℂ) :
    0 ≤ mvCoefficientMass P := by
  exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem mvCoefficientMass_eq_sum_of_support_subset {σ : Type*}
    (P : MvPolynomial σ ℂ) (s : Finset (σ →₀ ℕ)) (hs : P.support ⊆ s) :
    mvCoefficientMass P = ∑ d ∈ s, ‖P.coeff d‖ := by
  classical
  exact Finset.sum_subset hs (fun d _ hd => by simp [MvPolynomial.notMem_support_iff.mp hd])

@[simp] theorem mvCoefficientMass_monomial {σ : Type*} (d : σ →₀ ℕ) (c : ℂ) :
    mvCoefficientMass (MvPolynomial.monomial d c) = ‖c‖ := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · simp [mvCoefficientMass, MvPolynomial.support_monomial, hc]

theorem mvCoefficientMass_add_le {σ : Type*} (P Q : MvPolynomial σ ℂ) :
    mvCoefficientMass (P + Q) ≤ mvCoefficientMass P + mvCoefficientMass Q := by
  classical
  let s := P.support ∪ Q.support
  rw [mvCoefficientMass_eq_sum_of_support_subset (P + Q) s MvPolynomial.support_add,
    mvCoefficientMass_eq_sum_of_support_subset P s Finset.subset_union_left,
    mvCoefficientMass_eq_sum_of_support_subset Q s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun d _ => by rw [MvPolynomial.coeff_add]; exact norm_add_le _ _)

theorem mvCoefficientMass_sum_le {σ ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial σ ℂ) :
    mvCoefficientMass (∑ i ∈ s, P i) ≤ ∑ i ∈ s, mvCoefficientMass (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (mvCoefficientMass_add_le _ _).trans (add_le_add le_rfl ih)

/-- Evaluation in a coordinate box is controlled by coefficient mass and
coordinate degrees. -/
theorem norm_eval_le_coefficientMass_mul_prod
    {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) (D : σ → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (x : σ → ℂ) (A : σ → ℝ) (hA : ∀ i, 1 ≤ A i)
    (hx : ∀ i, ‖x i‖ ≤ A i) :
    ‖MvPolynomial.eval x P‖ ≤ mvCoefficientMass P * ∏ i, A i ^ D i := by
  classical
  rw [MvPolynomial.eval_eq']
  calc
    _ ≤ ∑ d ∈ P.support, ‖P.coeff d * ∏ i, x i ^ d i‖ := norm_sum_le _ _
    _ = ∑ d ∈ P.support, ‖P.coeff d‖ * ∏ i, ‖x i‖ ^ d i := by
      simp only [norm_mul, norm_prod, norm_pow]
    _ ≤ ∑ d ∈ P.support, ‖P.coeff d‖ * ∏ i, A i ^ D i := by
      refine Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _) (fun i _ => ?_)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hx i) _).trans
        (pow_le_pow_right₀ (hA i) ((MvPolynomial.monomial_le_degreeOf i hd).trans (hdeg i)))
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-- A polynomial on the exponential curve `(z, exp(z ℓ₁), …)` has uniform
growth controlled by its coordinate degrees and coefficient mass. -/
theorem norm_fAt_le_coefficientMass
    {r : ℕ} (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (D : Fin (r + 1) → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ D i) (z : ℂ) :
    ‖Work.BW.fAt ℓ P z‖ ≤ mvCoefficientMass P * (max 1 ‖z‖) ^ D 0 *
      Real.exp (‖z‖ * ∑ i : Fin r, (D i.succ : ℝ) * ‖ℓ i‖) := by
  classical
  let A : Fin (r + 1) → ℝ := Fin.cons (max 1 ‖z‖)
    (fun i => Real.exp (‖z‖ * ‖ℓ i‖))
  have hA (i) : 1 ≤ A i := by
    refine Fin.cases (le_max_left _ _) (fun j => ?_) i
    exact Real.one_le_exp_iff.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hx (i) : ‖Work.BW.ptC ℓ z i‖ ≤ A i := by
    refine Fin.cases (le_max_right _ _) (fun j => ?_) i
    simpa only [Work.BW.ptC, Fin.cons_succ, A, norm_mul] using
      Complex.norm_exp_le_exp_norm (z * ℓ j)
  have heq : (∏ i, A i ^ D i) = (max 1 ‖z‖) ^ D 0 *
      Real.exp (‖z‖ * ∑ i : Fin r, (D i.succ : ℝ) * ‖ℓ i‖) := by
    rw [Fin.prod_univ_succ]
    simp only [A, Fin.cons_zero, Fin.cons_succ]
    congr 1
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  calc
    _ ≤ mvCoefficientMass P * ∏ i, A i ^ D i :=
      norm_eval_le_coefficientMass_mul_prod P D hdeg _ A hA hx
    _ = _ := by rw [heq]; ring

/-- The invariant derivation is linear on finite sums. -/
theorem invariantDeriv_sum {r : ℕ} {ι : Type*}
    (v : Fin (r + 1) → ℂ) (s : Finset ι)
    (P : ι → MvPolynomial (Fin (r + 1)) ℂ) :
    Work.BW.derC v (∑ i ∈ s, P i) = ∑ i ∈ s, Work.BW.derC v (P i) := by
  classical
  simp only [Work.BW.derC, map_sum, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- Monomial formula for an invariant derivation on the additive/multiplicative
coordinate group. -/
theorem invariantDeriv_monomial {r : ℕ} (v : Fin (r + 1) → ℂ)
    (d : Fin (r + 1) →₀ ℕ) (c : ℂ) :
    Work.BW.derC v (MvPolynomial.monomial d c) =
      MvPolynomial.monomial (d - Finsupp.single 0 1) (v 0 * (c * (d 0 : ℂ))) +
      ∑ i : Fin r, MvPolynomial.monomial d (v i.succ * ((d i.succ : ℂ) * c)) := by
  classical
  unfold Work.BW.derC
  congr 1
  · rw [MvPolynomial.pderiv_monomial, MvPolynomial.C_mul_monomial]
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.smul_monomial,
      MvPolynomial.C_mul_monomial]
    simp only [nsmul_eq_mul]

/-- Coordinate degree of a monomial is bounded by its exponent, including
zero coefficients. -/
theorem degreeOf_monomial_le_exponent {σ : Type*} (d : σ →₀ ℕ) (c : ℂ) (i : σ) :
    (MvPolynomial.monomial d c).degreeOf i ≤ d i := by
  classical
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro e he
  have : e = d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  simp [this]

/-- Invariant differentiation preserves every coordinate degree bound. -/
theorem degreeOf_invariantDeriv_le {r : ℕ} (v : Fin (r + 1) → ℂ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) (i : Fin (r + 1)) :
    (Work.BW.derC v P).degreeOf i ≤ P.degreeOf i := by
  classical
  have hmono (d : Fin (r + 1) →₀ ℕ) (c : ℂ) :
      (Work.BW.derC v (MvPolynomial.monomial d c)).degreeOf i ≤ d i := by
    rw [invariantDeriv_monomial]
    apply (MvPolynomial.degreeOf_add_le _ _ _).trans
    apply max_le
    · exact (degreeOf_monomial_le_exponent _ _ _).trans
        (by exact Nat.sub_le _ _)
    · exact (MvPolynomial.degreeOf_sum_le _ _ _).trans
        (Finset.sup_le (fun j _ => degreeOf_monomial_le_exponent _ _ _))
  conv_lhs => rw [P.as_sum, invariantDeriv_sum]
  exact (MvPolynomial.degreeOf_sum_le _ _ _).trans
    (Finset.sup_le (fun d hd => (hmono d _).trans (MvPolynomial.monomial_le_degreeOf i hd)))

/-- One invariant derivative multiplies coefficient mass by at most the
weighted sum of the coordinate degrees. -/
theorem mvCoefficientMass_invariantDeriv_le {r : ℕ} (v : Fin (r + 1) → ℂ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) (D : Fin (r + 1) → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) :
    mvCoefficientMass (Work.BW.derC v P) ≤
      (∑ i, ‖v i‖ * (D i : ℝ)) * mvCoefficientMass P := by
  classical
  have hmono (d : Fin (r + 1) →₀ ℕ) (c : ℂ)
      (hd : ∀ i, d i ≤ D i) :
      mvCoefficientMass (Work.BW.derC v (MvPolynomial.monomial d c)) ≤
        (∑ i, ‖v i‖ * (D i : ℝ)) * ‖c‖ := by
    rw [invariantDeriv_monomial]
    calc
      _ ≤ mvCoefficientMass (MvPolynomial.monomial (d - Finsupp.single 0 1)
            (v 0 * (c * (d 0 : ℂ)))) +
          mvCoefficientMass (∑ i : Fin r,
            MvPolynomial.monomial d (v i.succ * ((d i.succ : ℂ) * c))) :=
        mvCoefficientMass_add_le _ _
      _ ≤ ‖v 0 * (c * (d 0 : ℂ))‖ +
          ∑ i : Fin r, ‖v i.succ * ((d i.succ : ℂ) * c)‖ := by
        simpa only [mvCoefficientMass_monomial] using
          add_le_add le_rfl (mvCoefficientMass_sum_le Finset.univ
            (fun i : Fin r => MvPolynomial.monomial d (v i.succ * ((d i.succ : ℂ) * c))))
      _ = (∑ i, ‖v i‖ * (d i : ℝ)) * ‖c‖ := by
        rw [Fin.sum_univ_succ]
        simp only [norm_mul, norm_natCast, add_mul, Finset.sum_mul]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro i _
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast hd i) (norm_nonneg _))) (norm_nonneg _)
  calc
    mvCoefficientMass (Work.BW.derC v P) =
        mvCoefficientMass (∑ d ∈ P.support, Work.BW.derC v (MvPolynomial.monomial d (P.coeff d))) := by
      congr 1
      conv_lhs => rw [P.as_sum, invariantDeriv_sum]
    _ ≤ ∑ d ∈ P.support, mvCoefficientMass (Work.BW.derC v (MvPolynomial.monomial d (P.coeff d))) :=
      mvCoefficientMass_sum_le _ _
    _ ≤ ∑ d ∈ P.support, (∑ i, ‖v i‖ * (D i : ℝ)) * ‖P.coeff d‖ :=
      Finset.sum_le_sum (fun d hd => hmono d _
        (fun i => (MvPolynomial.monomial_le_degreeOf i hd).trans (hdeg i)))
    _ = _ := by rw [← Finset.mul_sum]; rfl

/-- Iterated invariant differentiation preserves coordinate degrees. -/
theorem degreeOf_iterate_invariantDeriv_le {r : ℕ} (v : Fin (r + 1) → ℂ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) (m : ℕ) (i : Fin (r + 1)) :
    ((Work.BW.derC v)^[m] P).degreeOf i ≤ P.degreeOf i := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (degreeOf_invariantDeriv_le _ _ _).trans ih

/-- Coefficient growth under any number of repeated invariant derivatives. -/
theorem mvCoefficientMass_iterate_invariantDeriv_le {r : ℕ} (v : Fin (r + 1) → ℂ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) (D : Fin (r + 1) → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) (m : ℕ) :
    mvCoefficientMass ((Work.BW.derC v)^[m] P) ≤
      (∑ i, ‖v i‖ * (D i : ℝ)) ^ m * mvCoefficientMass P := by
  have hnonneg : 0 ≤ ∑ i, ‖v i‖ * (D i : ℝ) :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      calc
        _ ≤ (∑ i, ‖v i‖ * (D i : ℝ)) * mvCoefficientMass ((Work.BW.derC v)^[m] P) :=
          mvCoefficientMass_invariantDeriv_le _ _ D
            (fun i => (degreeOf_iterate_invariantDeriv_le _ _ _ _).trans (hdeg i))
        _ ≤ (∑ i, ‖v i‖ * (D i : ℝ)) *
            ((∑ i, ‖v i‖ * (D i : ℝ)) ^ m * mvCoefficientMass P) :=
          mul_le_mul_of_nonneg_left ih hnonneg
        _ = _ := by rw [pow_succ]; ring

/-- All mixed invariant derivatives preserve coordinate degrees, while their
coefficient mass grows by the product of the individual weighted bounds. -/
theorem applyW_degree_and_coefficientMass_le {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℂ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) (D : Fin (r + 1) → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) :
    (∀ i, (Work.BW.applyW w t P).degreeOf i ≤ D i) ∧
      mvCoefficientMass (Work.BW.applyW w t P) ≤
        (∏ k, (∑ i, ‖w k i‖ * (D i : ℝ)) ^ t k) * mvCoefficientMass P := by
  classical
  have hlist (L : List (Fin q)) :
      (∀ i, (L.foldr (fun k Q => (Work.BW.derC (w k))^[t k] Q) P).degreeOf i ≤ D i) ∧
      mvCoefficientMass (L.foldr (fun k Q => (Work.BW.derC (w k))^[t k] Q) P) ≤
        (L.map (fun k => (∑ i, ‖w k i‖ * (D i : ℝ)) ^ t k)).prod * mvCoefficientMass P := by
    induction L with
    | nil => simpa using And.intro hdeg (le_refl (mvCoefficientMass P))
    | cons k L ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      refine ⟨fun i => (degreeOf_iterate_invariantDeriv_le _ _ _ _).trans (ih.1 i), ?_⟩
      have hnonneg : 0 ≤ (∑ i, ‖w k i‖ * (D i : ℝ)) ^ t k :=
        pow_nonneg (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))) _
      calc
        _ ≤ (∑ i, ‖w k i‖ * (D i : ℝ)) ^ t k *
            mvCoefficientMass (L.foldr (fun k Q => (Work.BW.derC (w k))^[t k] Q) P) :=
          mvCoefficientMass_iterate_invariantDeriv_le _ _ D ih.1 _
        _ ≤ (∑ i, ‖w k i‖ * (D i : ℝ)) ^ t k *
            ((L.map (fun k => (∑ i, ‖w k i‖ * (D i : ℝ)) ^ t k)).prod * mvCoefficientMass P) :=
          mul_le_mul_of_nonneg_left ih.2 hnonneg
        _ = _ := by ring
  simpa only [Work.BW.applyW, Fin.prod_univ_def] using hlist (List.finRange q)

/-- Uniformly bounded direction coordinates give a single coefficient-growth
factor raised to the total differentiation order. -/
theorem mvCoefficientMass_applyW_le_of_norm_le {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℂ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) (D : Fin (r + 1) → ℕ)
    (hdeg : ∀ i, P.degreeOf i ≤ D i) {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ k i, ‖w k i‖ ≤ B) :
    mvCoefficientMass (Work.BW.applyW w t P) ≤
      (B * ∑ i, (D i : ℝ)) ^ (∑ k, t k) * mvCoefficientMass P := by
  classical
  apply (applyW_degree_and_coefficientMass_le w t P D hdeg).2.trans
  apply mul_le_mul_of_nonneg_right _ (mvCoefficientMass_nonneg P)
  calc
    (∏ k, (∑ i, ‖w k i‖ * (D i : ℝ)) ^ t k) ≤
        ∏ k, (B * ∑ i, (D i : ℝ)) ^ t k := by
      apply Finset.prod_le_prod
      · intro k _
        exact pow_nonneg (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))) _
      · intro k _
        apply pow_le_pow_left₀
          (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)))
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => mul_le_mul (hw k i) le_rfl (Nat.cast_nonneg _) hB)
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

/-- Uniform growth estimate for every mixed invariant derivative of an
auxiliary polynomial along an exponential curve. -/
theorem norm_fAt_applyW_le {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℂ) (t : Fin q → ℕ)
    (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (D : Fin (r + 1) → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ D i)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ k i, ‖w k i‖ ≤ B) (z : ℂ) :
    ‖Work.BW.fAt ℓ (Work.BW.applyW w t P) z‖ ≤
      (B * ∑ i, (D i : ℝ)) ^ (∑ k, t k) * mvCoefficientMass P *
        (max 1 ‖z‖) ^ D 0 * Real.exp (‖z‖ * ∑ i : Fin r, (D i.succ : ℝ) * ‖ℓ i‖) := by
  apply (norm_fAt_le_coefficientMass ℓ _ D
    (applyW_degree_and_coefficientMass_le w t P D hdeg).1 z).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right
    (mvCoefficientMass_applyW_le_of_norm_le w t P D hdeg hB hw)
    (pow_nonneg (le_max_of_le_left zero_le_one) _)

end Laguerre
