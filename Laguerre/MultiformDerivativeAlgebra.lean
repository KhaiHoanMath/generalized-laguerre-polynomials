import Laguerre.MultiformArithmeticBounds
import BakerWustholz.BWPublic016

/-!
# Algebra of mixed invariant derivatives

The invariant differential operators are linear in both their polynomial
argument and their direction. They commute, so increasing one component of a
mixed derivative is the same as applying the corresponding operator once.
Consequently, mixed vanishing through a given total order implies vanishing
along every direction in their linear span.
-/

noncomputable section
namespace Laguerre
open scoped BigOperators

/-- The invariant operator as a derivation over its coefficient semiring. -/
def invariantDerivationOver {R : Type*} [CommSemiring R] {r : ℕ}
    (v : Fin (r + 1) → R) :
    Derivation R (MvPolynomial (Fin (r + 1)) R) (MvPolynomial (Fin (r + 1)) R) :=
  (MvPolynomial.C (v 0) : MvPolynomial (Fin (r + 1)) R) • MvPolynomial.pderiv 0 +
    ∑ i : Fin r, (MvPolynomial.C (v i.succ) * MvPolynomial.X i.succ :
      MvPolynomial (Fin (r + 1)) R) • MvPolynomial.pderiv i.succ

private theorem derivation_sum_apply {R : Type*} [CommSemiring R] {σ ι : Type*}
    (s : Finset ι) (D : ι → Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (P : MvPolynomial σ R) : (∑ i ∈ s, D i) P = ∑ i ∈ s, D i P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

@[simp] theorem invariantDerivationOver_apply {R : Type*} [CommSemiring R] {r : ℕ}
    (v : Fin (r + 1) → R) (P : MvPolynomial (Fin (r + 1)) R) :
    invariantDerivationOver v P = invariantDerivOver v P := by
  unfold invariantDerivationOver invariantDerivOver
  rw [Derivation.add_apply, derivation_sum_apply, Derivation.smul_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]

/-- The invariant operator as a linear endomorphism. -/
def invariantDerivLinearMap {R : Type*} [CommSemiring R] {r : ℕ}
    (v : Fin (r + 1) → R) : Module.End R (MvPolynomial (Fin (r + 1)) R) :=
  (invariantDerivationOver v).toLinearMap

@[simp] theorem invariantDerivLinearMap_apply {R : Type*} [CommSemiring R] {r : ℕ}
    (v : Fin (r + 1) → R) (P : MvPolynomial (Fin (r + 1)) R) :
    invariantDerivLinearMap v P = invariantDerivOver v P :=
  invariantDerivationOver_apply v P

@[simp] theorem invariantDerivLinearMap_pow_apply {R : Type*} [CommSemiring R] {r : ℕ}
    (v : Fin (r + 1) → R) (m : ℕ) (P : MvPolynomial (Fin (r + 1)) R) :
    (invariantDerivLinearMap v ^ m) P = (invariantDerivOver v)^[m] P := by
  rw [Module.End.coe_pow]
  have heq : (invariantDerivLinearMap v : MvPolynomial (Fin (r + 1)) R →
      MvPolynomial (Fin (r + 1)) R) = invariantDerivOver v :=
    funext (invariantDerivLinearMap_apply v)
  rw [heq]

/-- Mixed invariant differentiation as a linear endomorphism. -/
def applyInvariantDerivsLinearMap {R : Type*} [CommSemiring R] {r q : ℕ}
    (w : Fin q → Fin (r + 1) → R) (t : Fin q → ℕ) :
    Module.End R (MvPolynomial (Fin (r + 1)) R) :=
  (List.finRange q).foldr (fun k F => invariantDerivLinearMap (w k) ^ t k * F) 1

@[simp] theorem applyInvariantDerivsLinearMap_apply {R : Type*} [CommSemiring R] {r q : ℕ}
    (w : Fin q → Fin (r + 1) → R) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) R) :
    applyInvariantDerivsLinearMap w t P = applyInvariantDerivsOver w t P := by
  unfold applyInvariantDerivsLinearMap applyInvariantDerivsOver
  induction List.finRange q with
  | nil => rfl
  | cons k L ih =>
      simp only [List.foldr_cons, Module.End.mul_apply, invariantDerivLinearMap_pow_apply, ih]

/-- Dependence of an invariant derivative on its direction is linear. -/
def invariantDirectionLinearMap {R : Type*} [CommSemiring R] {r : ℕ}
    (P : MvPolynomial (Fin (r + 1)) R) :
    (Fin (r + 1) → R) →ₗ[R] MvPolynomial (Fin (r + 1)) R where
  toFun v := invariantDerivOver v P
  map_add' u v := by
    classical
    simp only [invariantDerivOver, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' a v := by
    classical
    simp only [invariantDerivOver, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
    rw [← MvPolynomial.C_mul', mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring

@[simp] theorem invariantDirectionLinearMap_apply {R : Type*} [CommSemiring R] {r : ℕ}
    (P : MvPolynomial (Fin (r + 1)) R) (v : Fin (r + 1) → R) :
    invariantDirectionLinearMap P v = invariantDerivOver v P := rfl

@[simp] theorem invariantDerivationOver_X_zero {R : Type*} [CommSemiring R] {r : ℕ}
    (v : Fin (r + 1) → R) :
    invariantDerivationOver v (MvPolynomial.X 0) = MvPolynomial.C (v 0) := by
  classical
  simp [invariantDerivationOver_apply, invariantDerivOver, MvPolynomial.pderiv_X]

@[simp] theorem invariantDerivationOver_X_succ {R : Type*} [CommSemiring R] {r : ℕ}
    (v : Fin (r + 1) → R) (j : Fin r) :
    invariantDerivationOver v (MvPolynomial.X j.succ) =
      MvPolynomial.C (v j.succ) * MvPolynomial.X j.succ := by
  classical
  simp [invariantDerivationOver_apply, invariantDerivOver, MvPolynomial.pderiv_X, Pi.single_apply,
    Fin.succ_inj]

/-- Any two invariant derivations commute. -/
theorem invariantDerivLinearMap_commute {r : ℕ} (u v : Fin (r + 1) → ℂ) :
    Commute (invariantDerivLinearMap u) (invariantDerivLinearMap v) := by
  apply Work.BW.TC.commute_deriv
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [invariantDerivationOver_X_zero, invariantDerivationOver_X_zero]
    simp
  · rw [invariantDerivationOver_X_succ, invariantDerivationOver_X_succ,
      Work.BW.TC.Derivation.map_C_mul, Work.BW.TC.Derivation.map_C_mul,
      invariantDerivationOver_X_succ, invariantDerivationOver_X_succ]
    ring

/-- Function form of commutativity for the existing `derC` interface. -/
theorem invariantDeriv_commute {r : ℕ} (u v : Fin (r + 1) → ℂ) :
    Function.Commute (Work.BW.derC u) (Work.BW.derC v) := by
  intro P
  have h := congrArg (fun F : Module.End ℂ (MvPolynomial (Fin (r + 1)) ℂ) => F P)
    (invariantDerivLinearMap_commute u v).eq
  simpa only [Module.End.mul_apply, invariantDerivLinearMap_apply,
    invariantDerivOver_complex] using h

/-- Applying one direction increments its component in the mixed multi-index. -/
theorem invariantDeriv_applyW_eq_add_single {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℂ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) (k : Fin q) :
    Work.BW.derC (w k) (Work.BW.applyW w t P) =
      Work.BW.applyW w (t + Pi.single k 1) P := by
  have hcomm (i j : Fin q) (Q : MvPolynomial (Fin (r + 1)) ℂ) :
      Work.BW.derC (w i) (Work.BW.derC (w j) Q) =
        Work.BW.derC (w j) (Work.BW.derC (w i) Q) := invariantDeriv_commute _ _ Q
  simpa only [Work.BW.applyL, Work.BW.applyW] using
    ((Work.BW.applyL_compose (fun k => Work.BW.derC (w k)) hcomm).2.2.1 t k P).symm

/-- Mixed invariant differentiation is additive over every coefficient semiring. -/
theorem applyInvariantDerivsOver_add {R : Type*} [CommSemiring R] {r q : ℕ}
    (w : Fin q → Fin (r + 1) → R) (t : Fin q → ℕ)
    (P Q : MvPolynomial (Fin (r + 1)) R) :
    applyInvariantDerivsOver w t (P + Q) =
      applyInvariantDerivsOver w t P + applyInvariantDerivsOver w t Q := by
  simpa only [applyInvariantDerivsLinearMap_apply] using
    (applyInvariantDerivsLinearMap w t).map_add P Q

/-- Mixed invariant differentiation respects scalar multiplication. -/
theorem applyInvariantDerivsOver_smul {R : Type*} [CommSemiring R] {r q : ℕ}
    (w : Fin q → Fin (r + 1) → R) (t : Fin q → ℕ)
    (a : R) (P : MvPolynomial (Fin (r + 1)) R) :
    applyInvariantDerivsOver w t (a • P) = a • applyInvariantDerivsOver w t P := by
  simpa only [applyInvariantDerivsLinearMap_apply] using
    (applyInvariantDerivsLinearMap w t).map_smul a P

/-- Mixed invariant differentiation respects finite sums. -/
theorem applyInvariantDerivsOver_sum {R : Type*} [CommSemiring R] {r q : ℕ} {ι : Type*}
    (w : Fin q → Fin (r + 1) → R) (t : Fin q → ℕ)
    (s : Finset ι) (P : ι → MvPolynomial (Fin (r + 1)) R) :
    applyInvariantDerivsOver w t (∑ i ∈ s, P i) = ∑ i ∈ s, applyInvariantDerivsOver w t (P i) := by
  simpa only [applyInvariantDerivsLinearMap_apply] using map_sum (applyInvariantDerivsLinearMap w t) P s

/-- Iteration of an invariant derivative preserves finite linear combinations. -/
theorem iterate_invariantDerivOver_sum_smul {R : Type*} [CommSemiring R] {r : ℕ} {ι : Type*}
    (v : Fin (r + 1) → R) (m : ℕ) (s : Finset ι) (c : ι → R)
    (P : ι → MvPolynomial (Fin (r + 1)) R) :
    (invariantDerivOver v)^[m] (∑ i ∈ s, c i • P i) =
      ∑ i ∈ s, c i • (invariantDerivOver v)^[m] (P i) := by
  have h : (invariantDerivLinearMap v ^ m) (∑ i ∈ s, c i • P i) =
      ∑ i ∈ s, c i • (invariantDerivLinearMap v ^ m) (P i) := by
    rw [map_sum]
    simp only [map_smul]
  simpa only [invariantDerivLinearMap_pow_apply] using h

/-- Incrementing one component raises the total differentiation order by one. -/
theorem sum_add_single_order {q : ℕ} (t : Fin q → ℕ) (k : Fin q) :
    ∑ i : Fin q, (t + (Pi.single k 1 : Fin q → ℕ)) i = (∑ i, t i) + 1 := by
  classical
  simp [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]

/-- Vanishing under all mixed derivatives through order `T` persists under
iteration of every direction in their complex span. The final linear functional
can be evaluation at any point. -/
theorem linearMap_iterate_invariantDeriv_eq_zero_of_span {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (L : MvPolynomial (Fin (r + 1)) ℂ →ₗ[ℂ] ℂ) (T : ℕ)
    (hvan : ∀ t : Fin q → ℕ, (∑ k, t k) ≤ T → L (Work.BW.applyW w t P) = 0)
    (v : Fin (r + 1) → ℂ) (hv : v ∈ Submodule.span ℂ (Set.range w))
    (m : ℕ) (t : Fin q → ℕ) (hbudget : m + ∑ k, t k ≤ T) :
    L ((Work.BW.derC v)^[m] (Work.BW.applyW w t P)) = 0 := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  have hdir (Q : MvPolynomial (Fin (r + 1)) ℂ) :
      Work.BW.derC v Q = ∑ k, c k • Work.BW.derC (w k) Q := by
    have h := map_sum (invariantDirectionLinearMap Q) (fun k => c k • w k) Finset.univ
    rw [hc] at h
    simpa only [map_smul, invariantDirectionLinearMap_apply, invariantDerivOver_complex] using h
  induction m generalizing t with
  | zero => simpa using hvan t (by simpa using hbudget)
  | succ m ih =>
      rw [Function.iterate_succ_apply, hdir]
      simp_rw [invariantDeriv_applyW_eq_add_single]
      have hlin : (Work.BW.derC v)^[m]
          (∑ k, c k • Work.BW.applyW w (t + Pi.single k 1) P) =
          ∑ k, c k • (Work.BW.derC v)^[m] (Work.BW.applyW w (t + Pi.single k 1) P) := by
        have hvf : invariantDerivOver v = Work.BW.derC v := rfl
        simpa only [hvf] using
          iterate_invariantDerivOver_sum_smul v m Finset.univ c
            (fun k => Work.BW.applyW w (t + Pi.single k 1) P)
      rw [hlin, map_sum]
      simp only [map_smul]
      apply Finset.sum_eq_zero
      intro k _
      rw [ih (t + Pi.single k 1) (by rw [sum_add_single_order]; omega), smul_zero]

/-- Point-evaluation form of span closure for mixed invariant vanishing. -/
theorem eval_iterate_invariantDeriv_eq_zero_of_span {r q : ℕ}
    (w : Fin q → Fin (r + 1) → ℂ) (P : MvPolynomial (Fin (r + 1)) ℂ)
    (x : Fin (r + 1) → ℂ) (T : ℕ)
    (hvan : ∀ t : Fin q → ℕ, (∑ k, t k) ≤ T → MvPolynomial.eval x (Work.BW.applyW w t P) = 0)
    (v : Fin (r + 1) → ℂ) (hv : v ∈ Submodule.span ℂ (Set.range w))
    (m : ℕ) (t : Fin q → ℕ) (hbudget : m + ∑ k, t k ≤ T) :
    MvPolynomial.eval x ((Work.BW.derC v)^[m] (Work.BW.applyW w t P)) = 0 := by
  let L : MvPolynomial (Fin (r + 1)) ℂ →ₗ[ℂ] ℂ := (MvPolynomial.aeval x).toLinearMap
  have hL (Q : MvPolynomial (Fin (r + 1)) ℂ) : L Q = MvPolynomial.eval x Q := by
    simp only [L, AlgHom.toLinearMap_apply, MvPolynomial.aeval_eq_eval]
  have h := linearMap_iterate_invariantDeriv_eq_zero_of_span w P L T
    (fun u hu => by rw [hL]; exact hvan u hu) v hv m t hbudget
  simpa only [hL] using h

/-- Ordinary differentiation along an exponential curve is iteration of the
invariant direction `(1,ℓ)`. -/
theorem iteratedDeriv_fAt_eq_invariantDeriv {r : ℕ} (ℓ : Fin r → ℂ)
    (P : MvPolynomial (Fin (r + 1)) ℂ) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (Work.BW.fAt ℓ P) z =
      Work.BW.fAt ℓ ((Work.BW.derC (Fin.cons 1 ℓ))^[m] P) z := by
  rw [Work.BW.TC.iteratedDeriv_fAt]
  have heq : (fun Q : MvPolynomial (Fin (r + 1)) ℂ => MvPolynomial.pderiv 0 Q +
      ∑ i : Fin r, MvPolynomial.C (ℓ i) * MvPolynomial.X i.succ * MvPolynomial.pderiv i.succ Q) =
      Work.BW.derC (Fin.cons 1 ℓ) := by
    funext Q
    simp only [Work.BW.derC, Fin.cons_zero, Fin.cons_succ, map_one, one_mul]
  rw [heq]

end Laguerre
