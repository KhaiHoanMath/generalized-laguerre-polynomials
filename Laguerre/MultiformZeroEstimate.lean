import BakerWustholz.BWPublic018

/-!
# Weighted zero-estimate output for several logarithmic forms

This module uses the fully proved arbitrary-direction zero estimate from
Baker–Wüstholz. For real, rationally independent logarithms, every proper
subgroup sees distinct orbit classes, including subgroups of torus rank
one. Cancelling the complementary degree factors gives a bound on every
weighted maximal minor. A primitive short basis then converts those minor
bounds into a product bound on weighted row lengths.

These are algebraic consequences of a supplied auxiliary polynomial with
specified vanishing. Construction and analytic extrapolation of that
polynomial remain separate obligations.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Work.BW
open scoped Classical

/-- A nonzero rational combination of real logarithms cannot be a nonzero
period of the complex exponential. Thus all orbit classes remain distinct. -/
theorem cardMod_true_of_real_independent {r ρ : ℕ} (hρ : 1 ≤ ρ)
    (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ)))
    (ℓ : Fin r → ℝ) (hℓ : LinearIndependent ℚ ℓ) (S : ℕ) :
    cardMod true M (fun i => Complex.exp (ℓ i : ℂ)) S = S+1 := by
  let j : Fin ρ := ⟨0,by omega⟩
  let u : ℝ := ∑ i, (M j i : ℝ)*ℓ i
  have hu : u ≠ 0 := by
    intro hz
    have hh : (∑ i, (M j i : ℚ) • ℓ i) = 0 := by
      simpa only [Rat.smul_def,Rat.cast_intCast] using hz
    have hc := Fintype.linearIndependent_iff.mp hℓ (fun i => (M j i : ℚ)) hh
    exact hM.ne_zero j (funext hc)
  have hprod (s : ℕ) :
      (∏ i, Complex.exp (ℓ i : ℂ)^((s : ℤ)*M j i)) =
        Complex.exp (((s : ℝ)*u : ℝ) : ℂ) := by
    simp_rw [← Complex.exp_int_mul]
    rw [← Complex.exp_sum]
    congr 1
    simp only [u,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_intCast,
      Complex.ofReal_natCast,Int.cast_mul,Int.cast_natCast,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold cardMod
  simp only [ite_true]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hh := congrFun (congrArg Prod.snd hab) j
    dsimp only at hh
    rw [hprod a,hprod b,← Complex.ofReal_exp,← Complex.ofReal_exp] at hh
    have he := Real.exp_injective (Complex.ofReal_injective hh)
    have he' : (a : ℝ) = b := mul_right_cancel₀ hu he
    exact_mod_cast he'

/-- The generic zero estimate bounds every weighted subgroup minor when
the auxiliary polynomial vanishes along the prescribed directions. -/
theorem zero_estimate_weighted_minors {r q : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℂ) (hP : P ≠ 0)
    (D : Fin (r+1) → ℕ) (hD : ∀ i, 1 ≤ D i)
    (hdeg : ∀ i, P.degreeOf i ≤ D i)
    (A : Fin r → ℝ) (hA : ∀ i, 0 < A i) (H : ℝ)
    (hDA : ∀ i, (D i.succ : ℝ)*A i ≤ H)
    (w : Fin q → Fin (r+1) → ℂ)
    (ℓ : Fin r → ℝ) (hℓ : LinearIndependent ℚ ℓ) (S T : ℕ)
    (hvan : ∀ s, s ≤ (r+1)*S → ∀ t : Fin q → ℕ,
      ∑ k, t k ≤ (r+1)*T →
      MvPolynomial.eval (ptTheta (fun i => Complex.exp (ℓ i : ℂ)) s)
        (applyW w t P) = 0) :
    ∃ (ε : Bool) (ρ : ℕ) (M : Fin ρ → Fin r → ℤ),
      ρ ≤ r ∧ PrimSys M ∧ ¬(ε = true ∧ ρ = 0) ∧
      ∀ (J : Finset (Fin r)) (hJ : J.card = ρ),
        (((T+ellW w ε M).choose (ellW w ε M) : ℕ) : ℝ)*(S+1)*
            (|(minorJ M J hJ : ℝ)| * ∏ i ∈ J, A i) ≤
          ((r+1).factorial : ℝ)*(if ε then 1 else (D 0 : ℝ))*H^ρ := by
  obtain ⟨ε,ρ,M,hρ,hM,hproper,m,hm,hineq⟩ :=
    zero_estimate_stepwise P hP D hD hdeg w
      (fun i => Complex.exp (ℓ i : ℂ)) (fun _ => Complex.exp_ne_zero _)
      (fun _ => S) (fun _ => T) (by
        intro s hs t ht
        exact hvan s (by simpa using hs) t (by simpa using ht))
  refine ⟨ε,ρ,M,hρ,hM,hproper,?_⟩
  intro J hJ
  have hc : cardMod ε M (fun i => Complex.exp (ℓ i : ℂ)) S = S+1 := by
    cases ε with
    | false => exact cardMod_false M _ S
    | true =>
        exact cardMod_true_of_real_independent (by
          by_contra! hh
          exact hproper ⟨rfl,by omega⟩) M hM.1 ℓ hℓ S
  have hz : 0 ≤ |(minorJ M J hJ : ℝ)| := abs_nonneg _
  have hp : 0 ≤ ∏ i ∈ J, A i := Finset.prod_nonneg (fun i _ => (hA i).le)
  have hfac : (1 : ℝ) ≤ (r+1-((if ε then 0 else 1)+ρ)).factorial := by
    exact_mod_cast Nat.factorial_pos (r+1-((if ε then 0 else 1)+ρ))
  let u : ℝ := (((T+ellW w ε M).choose (ellW w ε M) : ℕ) : ℝ)*(S+1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hprod0 : 0 < ∏ i ∈ Jᶜ, (D i.succ : ℝ) := by
    exact Finset.prod_pos (fun i _ => by exact_mod_cast (show 0<D i.succ by have := hD i.succ; omega))
  have hd0 : 0 < (D 0 : ℝ) := by exact_mod_cast (show 0<D 0 by have := hD 0; omega)
  have hsplit : (∏ i : Fin r, (D i.succ : ℝ)) =
      (∏ i ∈ J, (D i.succ : ℝ))*(∏ i ∈ Jᶜ, (D i.succ : ℝ)) :=
    (Finset.prod_mul_prod_compl J (fun i => (D i.succ : ℝ))).symm
  have hminor : u*|(minorJ M J hJ : ℝ)| ≤
      ((r+1).factorial : ℝ)*(if ε then 1 else (D 0 : ℝ))*
        ∏ i ∈ J, (D i.succ : ℝ) := by
    by_cases hne : minorJ M J hJ = 0
    · simp only [hne,Int.cast_zero,abs_zero,mul_zero]
      positivity
    have hh := hineq J hJ hne
    rw [hc,Fin.prod_univ_succ,hsplit] at hh
    have hdrop : u*|(minorJ M J hJ : ℝ)| * (if ε then (D 0 : ℝ) else 1)*
        (∏ i ∈ Jᶜ, (D i.succ : ℝ)) ≤
        ((r+1).factorial : ℝ)*(D 0 : ℝ)*
          ((∏ i ∈ J, (D i.succ : ℝ))*(∏ i ∈ Jᶜ, (D i.succ : ℝ))) := by
      calc
        _ ≤ u*(r+1-((if ε then 0 else 1)+ρ)).factorial*
              |(minorJ M J hJ : ℝ)| * (if ε then (D 0 : ℝ) else 1)*
              (∏ i ∈ Jᶜ, (D i.succ : ℝ)) := by
          have hnonneg : 0 ≤ u*|(minorJ M J hJ : ℝ)| *
              (if ε then (D 0 : ℝ) else 1)*(∏ i ∈ Jᶜ, (D i.succ : ℝ)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hfac hnonneg
          nlinarith only [hmul]
        _ ≤ _ := by simpa only [u,mul_assoc,Nat.cast_add,Nat.cast_one] using hh
    cases ε with
    | false =>
        simp only [Bool.false_eq_true,↓reduceIte,mul_one] at hdrop ⊢
        apply (mul_le_mul_iff_right₀ hprod0).mp
        nlinarith only [hdrop]
    | true =>
        simp only [↓reduceIte,mul_one] at hdrop ⊢
        apply (mul_le_mul_iff_right₀ (mul_pos hd0 hprod0)).mp
        nlinarith only [hdrop]
  have hprod : (∏ i ∈ J, (D i.succ : ℝ))*(∏ i ∈ J,A i) ≤ H^ρ := by
    rw [← Finset.prod_mul_distrib]
    calc
      _ ≤ ∏ _i ∈ J,H := Finset.prod_le_prod
        (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hA i).le) (fun i _ => hDA i)
      _ = _ := by simp [hJ]
  have hmul := mul_le_mul_of_nonneg_right hminor hp
  have hmul' := mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ ((r+1).factorial : ℝ)*(if ε then 1 else (D 0 : ℝ)) by positivity)
  change u*(|(minorJ M J hJ : ℝ)| * ∏ i ∈ J, A i) ≤ _
  nlinarith only [hmul,hmul']

/-- The explicit lattice-basis factor supplied by the primitive-minor lemma. -/
def shortBasisFactor (r ρ : ℕ) : ℝ :=
  (2 : ℝ)^(1-(ρ : ℤ))*(ρ.factorial : ℝ)^2*(r : ℝ)^ρ

/-- Uniform weighted-minor bounds yield a primitive basis with a bounded
product of weighted row lengths, retaining the exact integer lattice. -/
theorem exists_short_primitive_basis_of_weighted_minors {r ρ : ℕ}
    (hρ : 1 ≤ ρ) (hρr : ρ ≤ r) (M : Fin ρ → Fin r → ℤ) (hM : PrimSys M)
    (A : Fin r → ℝ) (hA : ∀ i, 0 < A i) {u V : ℝ} (hu : 0 ≤ u)
    (hbound : ∀ (J : Finset (Fin r)) (hJ : J.card = ρ),
      u*(|(minorJ M J hJ : ℝ)| * ∏ i ∈ J,A i) ≤ V) :
    ∃ M' : Fin ρ → Fin r → ℤ, PrimSys M' ∧
      Submodule.span ℤ (Set.range M') = Submodule.span ℤ (Set.range M) ∧
      u*(∏ j, ∑ i,A i*|(M' j i : ℝ)|) ≤ shortBasisFactor r ρ*V := by
  obtain ⟨J₀,hJ₀,-⟩ := exists_det_submatrix_ne_zero
    (K := ℚ) (fun j i => (M j i : ℚ)) hM.1
  let ι := {J : Finset (Fin r) // J.card = ρ}
  let : Nonempty ι := ⟨⟨J₀,hJ₀⟩⟩
  let f (J : ι) : ℝ := |(minorJ M J.val J.property : ℝ)| * ∏ i ∈ J.val,A i
  obtain ⟨J,-,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) f Finset.univ_nonempty
  have hmax' (J' : Finset (Fin r)) (hJ' : J'.card = ρ) :
      |(minorJ M J' hJ' : ℝ)| * ∏ i ∈ J',A i ≤
        |(minorJ M J.val J.property : ℝ)| * ∏ i ∈ J.val,A i :=
    hmax ⟨J',hJ'⟩ (Finset.mem_univ _)
  obtain ⟨M',hM',hspan,hprod⟩ :=
    prim_basis_from_minors hρ hρr M hM A hA J.val J.property hmax'
  refine ⟨M',hM',hspan,?_⟩
  have hC : 0 ≤ shortBasisFactor r ρ := by unfold shortBasisFactor; positivity
  have h1 := mul_le_mul_of_nonneg_left hprod hu
  have h2 := mul_le_mul_of_nonneg_left (hbound J.val J.property) hC
  dsimp only [shortBasisFactor] at h2 ⊢
  nlinarith only [h1,h2]

end Laguerre.Multiform
