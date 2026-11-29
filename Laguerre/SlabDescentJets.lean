import Laguerre.SlabDescentState
import Laguerre.PolynomialKummerDerivatives

/-!
# Exact jet transfer for centered integral descent states

Centering preserves all Euler jets through a fixed total order. These
identities connect the signed-support analytic functions to the invariant
polynomial derivatives used by the Kummer descent.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

theorem centeredMixedFunction_pure_ordinary_zero {r : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ : Fin r → ℂ) (z : CoefficientIndex 0 S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) {t₀ : ℕ} (ht₀ : 0<t₀)
    (t : Fin (r-1) → ℕ) (w : ℂ) : centeredMixedFunction ℓ z γ t₀ t w=0 := by
  unfold centeredMixedFunction
  apply Finset.sum_eq_zero
  intro lm _
  have hu : (lm.1 : ℕ)=0 := by omega
  rw [hu,Nat.descFactorial_of_lt ht₀]
  simp

theorem eval_applyCenteredDerivatives_eq_zero_of_euler {r q : ℕ}
    (c : Fin q → Fin r → ℂ) (M : Fin r → ℕ) (t₀ : ℕ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r+1)) ℂ) (x : Fin (r+1) → ℂ)
    (h : ∀ u : Fin q → ℕ,(∀ j,u j≤t j) →
      MvPolynomial.eval x (applyEulerDerivatives c t₀ u P)=0) :
    MvPolynomial.eval x (applyCenteredDerivatives c M t₀ t P)=0 := by
  let F : MvPolynomial (Fin (r+1)) ℂ →ₗ[ℂ] ℂ := (MvPolynomial.aeval x).toLinearMap
  have hshift (j : Fin q) : Work.BW.TC.eulerEnd (c j)+
      (-(∑ i,c j i*(M i : ℂ))) • 1=centeredEulerEnd (c j) M := by
    dsimp only [centeredEulerEnd]
    module
  have hh := linear_functional_fold_shift_zero
    (fun j=>Work.BW.TC.eulerEnd (c j)) (fun j=>-(∑ i,c j i*(M i : ℂ)))
    t (List.finRange q) (List.nodup_finRange q) F
    ((MvPolynomial.pderiv (0 : Fin (r+1)))^[t₀] P) (by
      intro u hu
      exact h u (fun j=>hu j (List.mem_finRange j)))
  simp only [hshift] at hh
  exact hh

theorem invariant_torus_eq_euler {r : ℕ} (c : Fin r → ℂ)
    (P : MvPolynomial (Fin (r+1)) ℂ) :
    invariantDerivOver (Fin.cons 0 c) P=Work.BW.TC.eulerEnd c P := by
  rw [Work.BW.TC.eulerEnd_apply]
  simp only [invariantDerivOver,Fin.cons_zero,Fin.cons_succ,map_zero,zero_mul,zero_add]

theorem applyInvariant_torus_eq_applyEuler {r q : ℕ}
    (c : Fin q → Fin r → ℂ) (t : Fin q → ℕ)
    (P : MvPolynomial (Fin (r+1)) ℂ) :
    applyInvariantDerivsOver (fun j=>Fin.cons 0 (c j)) t P=applyEulerDerivatives c 0 t P := by
  have hop (j) : invariantDerivOver (Fin.cons 0 (c j))=
      (Work.BW.TC.eulerEnd (c j) : MvPolynomial (Fin (r+1)) ℂ → MvPolynomial (Fin (r+1)) ℂ) :=
    funext (invariant_torus_eq_euler (c j))
  unfold applyInvariantDerivsOver applyEulerDerivatives foldIterates
  simp only [hop,Function.iterate_zero,Function.id_def]

/-- Actual Euler jet vanishing gives all centered analytic mixed zeros,
including the automatically zero ordinary derivatives. -/
theorem anchored_centeredJets_of_eulerJets {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (hP : P.degreeOf 0=0)
    (a : Fin (r+1) →₀ ℕ) (ℓ : Fin r → ℂ)
    (c : Fin (r-1) → Fin r → ℤ) (w : ℂ) (T : ℕ)
    (hzero : ∀ t : Fin (r-1) → ℕ,(∑ j,t j)≤T →
      Work.BW.fAt ℓ (applyEulerDerivatives (fun j i=>(c j i : ℂ)) 0 t
        (map (Int.castRingHom ℂ) P)) w=0)
    (t₀ : ℕ) (t : Fin (r-1) → ℕ) (ht : t₀+∑ j,t j≤T) :
    centeredMixedFunction ℓ (anchoredCoefficients P a)
      (fun j=>integerEulerValue (c j)) t₀ t w=0 := by
  rcases Nat.eq_zero_or_pos t₀ with rfl | ht₀
  · have hz : Work.BW.fAt ℓ
        (applyCenteredDerivatives (fun j i=>(c j i : ℂ)) (fun i=>a i.succ) 0 t
          (map (Int.castRingHom ℂ) P)) w=0 := by
      apply eval_applyCenteredDerivatives_eq_zero_of_euler
      intro u hu
      exact hzero u ((Finset.sum_le_sum (fun j _=>hu j)).trans (by simpa using ht))
    rw [fAt_anchored_centeredDerivatives P hP a ℓ c t w] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
  · exact centeredMixedFunction_pure_ordinary_zero ℓ _ _ ht₀ t w

/-- Centered analytic mixed zeros give actual Euler jet vanishing with
no change in total order. -/
theorem eulerJets_of_anchored_centeredJets {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (hP : P.degreeOf 0=0)
    (a : Fin (r+1) →₀ ℕ) (ℓ : Fin r → ℂ)
    (c : Fin (r-1) → Fin r → ℤ) (w : ℂ) (T : ℕ)
    (hzero : ∀ t : Fin (r-1) → ℕ,(∑ j,t j)≤T →
      centeredMixedFunction ℓ (anchoredCoefficients P a)
        (fun j=>integerEulerValue (c j)) 0 t w=0)
    (t : Fin (r-1) → ℕ) (ht : (∑ j,t j)≤T) :
    Work.BW.fAt ℓ (applyEulerDerivatives (fun j i=>(c j i : ℂ)) 0 t
      (map (Int.castRingHom ℂ) P)) w=0 := by
  apply eval_applyEulerDerivatives_eq_zero_of_centered _ (fun i=>a i.succ)
  intro u hu
  change Work.BW.fAt ℓ
    (applyCenteredDerivatives (fun j i=>(c j i : ℂ)) (fun i=>a i.succ) 0 u
      (map (Int.castRingHom ℂ) P)) w=0
  rw [fAt_anchored_centeredDerivatives P hP a ℓ c u w,
    hzero u ((Finset.sum_le_sum (fun j _=>hu j)).trans ht),mul_zero]

/-- Vanishing expressed using the rational invariant-derivative interface
is exactly the actual Euler vanishing used by the centered functions. -/
theorem eval_rational_torus_jets {r q : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (c : Fin q → Fin r → ℤ)
    (t : Fin q → ℕ) (ℓ : Fin r → ℂ) (w : ℂ) :
    eval₂ (algebraMap ℚ ℂ) (Work.BW.ptC ℓ w)
      (applyInvariantDerivsOver (fun j=>Fin.cons 0 (fun i=>(c j i : ℚ))) t
        (map (Int.castRingHom ℚ) P))=
      Work.BW.fAt ℓ (applyEulerDerivatives (fun j i=>(c j i : ℂ)) 0 t
        (map (Int.castRingHom ℂ) P)) w := by
  rw [MvPolynomial.eval₂_eq_eval_map,map_applyInvariantDerivsOver,map_rat_int_complex]
  have hc : (fun (j : Fin q) (i : Fin (r+1))=>(algebraMap ℚ ℂ)
      ((Fin.cons (0 : ℚ) (fun i=>(c j i : ℚ)) : Fin (r+1) → ℚ) i))=
      (fun j=>Fin.cons 0 (fun i=>(c j i : ℂ))) := by
    funext j i
    obtain rfl | ⟨k,rfl⟩ := Fin.eq_zero_or_eq_succ i <;> simp
  rw [hc,applyInvariant_torus_eq_applyEuler]
  rfl

end Laguerre.Slab
