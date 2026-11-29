import Laguerre.PrimeKummer
import Laguerre.MultiformAnalyticBounds
import BakerWustholz.BWPublic010

/-!
# Rational parity components and Kummer separation

The parity decomposition of an ordinary polynomial halves its torus
degrees. Over the rationals, independent square classes separate every
parity component at a half-integer point. This is the algebraic step of
dyadic descent; the analytic propagation between successive grids is a
separate assertion.
-/

noncomputable section
namespace Laguerre.KummerDescent
open Finset MvPolynomial
open Work.BW.ParityDecomp
open scoped Classical

/-- The rational polynomial belonging to one torus parity class, with
the torus exponents divided by two. The additive exponent is unchanged. -/
def parityComponent {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℚ)
    (e : Fin r → Fin 2) : MvPolynomial (Fin (r+1)) ℚ :=
  ∑ s ∈ P.support, if epsOf s=e then monomial (hw s) (P.coeff s) else 0

/-- Rational parity decomposition agrees with the checked complex
parity decomposition after extending coefficients. -/
theorem map_parityComponent {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℚ)
    (e : Fin r → Fin 2) :
    map (algebraMap ℚ ℂ) (parityComponent P e) =
      Rfun (map (algebraMap ℚ ℂ) P) e := by
  unfold parityComponent Rfun
  rw [support_map_of_injective P (algebraMap ℚ ℂ).injective]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> simp [coeff_map]

private theorem degreeOf_map_rat {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℚ)
    (i : Fin (r+1)) :
    (map (algebraMap ℚ ℂ) P).degreeOf i = P.degreeOf i := by
  unfold degreeOf
  rw [degrees_map_of_injective P (algebraMap ℚ ℂ).injective]

/-- Every torus degree is at least halved. -/
theorem parityComponent_torus_degree {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℚ)
    (e : Fin r → Fin 2) (j : Fin r) :
    2*(parityComponent P e).degreeOf j.succ ≤ P.degreeOf j.succ := by
  have h := deg_le (map (algebraMap ℚ ℂ) P) e j
  rw [← map_parityComponent, degreeOf_map_rat, degreeOf_map_rat] at h
  exact h

/-- The additive degree does not increase. -/
theorem parityComponent_additive_degree {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℚ) (e : Fin r → Fin 2) :
    (parityComponent P e).degreeOf 0 ≤ P.degreeOf 0 := by
  unfold parityComponent
  refine le_trans (degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro s hs
  split_ifs
  · by_cases hc : P.coeff s=0
    · simp [hc]
    · rw [degreeOf_monomial_eq _ _ hc, hw_zero]
      exact le_degreeOf_of_mem_support _ hs
  · simp

/-- A nonzero polynomial has a nonzero parity component. -/
theorem exists_parityComponent_ne_zero {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℚ) (hP : P≠0) :
    ∃ e : Fin r → Fin 2, parityComponent P e≠0 := by
  by_contra! hh
  have hc : map (algebraMap ℚ ℂ) P=0 := by
    rw [← key (map (algebraMap ℚ ℂ) P)]
    simp [← map_parityComponent, hh]
  apply hP
  exact map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective (by simpa using hc)

/-- Every surviving monomial comes from an original monomial of the
specified parity. This records the support information needed to
recenter a narrow logarithmic slab after descent. -/
theorem parityComponent_support {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℚ) (e : Fin r → Fin 2)
    {s : Fin (r+1) →₀ ℕ} (hs : s∈(parityComponent P e).support) :
    ∃ u∈P.support, epsOf u=e ∧ hw u=s := by
  have hs' := support_sum hs
  obtain ⟨u,hu,hmem⟩ := Finset.mem_biUnion.mp hs'
  by_cases he : epsOf u=e
  · rw [if_pos he] at hmem
    have hc : P.coeff u≠0 := mem_support_iff.mp hu
    rw [support_monomial, if_neg hc, Finset.mem_singleton] at hmem
    exact ⟨u,hu,he,hmem.symm⟩
  · simp [he] at hmem

/-- Selecting a parity class and halving its exponents does not
increase coefficient mass. -/
theorem parityComponent_coefficientMass_le {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℚ) (e : Fin r → Fin 2) :
    Laguerre.mvCoefficientMass (map (algebraMap ℚ ℂ) (parityComponent P e)) ≤
      Laguerre.mvCoefficientMass (map (algebraMap ℚ ℂ) P) := by
  rw [map_parityComponent]
  unfold Rfun
  refine (Laguerre.mvCoefficientMass_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro s hs
  split_ifs <;> simp [Laguerre.mvCoefficientMass_monomial, norm_nonneg]

private theorem phase_difference_half {r : ℕ} (ℓ : Fin r → ℂ)
    (u v : Fin (r+1) →₀ ℕ) (hpar : epsOf u=epsOf v) :
    2*(∑ j,((hw u j.succ : ℂ)-(hw v j.succ : ℂ))*ℓ j) =
      ∑ j,((u j.succ : ℂ)-(v j.succ : ℂ))*ℓ j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hmod : u j.succ%2=v j.succ%2 := congrArg Fin.val (congrFun hpar j)
  have hnat : 2*hw u j.succ+v j.succ=2*hw v j.succ+u j.succ := by
    rw [hw_succ,hw_succ]
    omega
  have hc : (2 : ℂ)*(hw u j.succ : ℂ)+(v j.succ : ℂ)=
      (2 : ℂ)*(hw v j.succ : ℂ)+(u j.succ : ℂ) := by exact_mod_cast hnat
  linear_combination hc*ℓ j

/-- The diameter of the logarithmic phases is halved by each parity
descent. The estimate is on pairwise differences, so subsequent
recentering does not introduce a new factor of two. -/
theorem parityComponent_phase_diameter {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℚ) (e : Fin r → Fin 2)
    (ℓ : Fin r → ℂ) (E : ℝ)
    (hdiam : ∀ u∈P.support, ∀ v∈P.support,
      ‖∑ j,((u j.succ : ℂ)-(v j.succ : ℂ))*ℓ j‖≤E)
    (s : Fin (r+1) →₀ ℕ) (hs : s∈(parityComponent P e).support)
    (t : Fin (r+1) →₀ ℕ) (ht : t∈(parityComponent P e).support) :
    ‖∑ j,((s j.succ : ℂ)-(t j.succ : ℂ))*ℓ j‖≤E/2 := by
  obtain ⟨u,hu,heu,rfl⟩ := parityComponent_support P e hs
  obtain ⟨v,hv,hev,rfl⟩ := parityComponent_support P e ht
  have hh := congrArg norm (phase_difference_half ℓ u v (heu.trans hev.symm))
  rw [norm_mul] at hh
  norm_num at hh
  have h := hdiam u hu v hv
  linarith

private theorem eval_psigma {r : ℕ} (x : ℂ) (ρ : Fin r → ℂ)
    (P : MvPolynomial (Fin (r+1)) ℂ) :
    eval (Fin.cons x ρ) (psigma P) =
      eval (Fin.cons x (fun i => ρ i^2)) P := by
  have hhom : (aeval (Fin.cons x ρ)).comp (psigma (r:=r)) =
      aeval (Fin.cons x (fun i => ρ i^2)) := by
    ext i
    obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ i
    · simp [psigma]
    · simp [psigma]
  exact AlgHom.congr_fun hhom P

/-- Evaluation of the rational parity decomposition at arbitrary square
roots. All component values are rational before extending scalars. -/
theorem eval_parity_expansion {r : ℕ} (P : MvPolynomial (Fin (r+1)) ℚ)
    (x : ℚ) (η : Fin r → ℚ) (ρ : Fin r → ℂ)
    (hρ : ∀ i,ρ i^2=(algebraMap ℚ ℂ) (η i)) :
    eval₂ (algebraMap ℚ ℂ) (Fin.cons ((algebraMap ℚ ℂ) x) ρ) P =
      ∑ e : Fin r → Fin 2,
        (algebraMap ℚ ℂ) (eval (Fin.cons x η) (parityComponent P e)) *
          ∏ i,ρ i^(e i : ℕ) := by
  rw [eval₂_eq_eval_map, ← key (map (algebraMap ℚ ℂ) P), map_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hpoint : Fin.cons ((algebraMap ℚ ℂ) x) (fun i => ρ i^2) =
      (algebraMap ℚ ℂ) ∘ Fin.cons x η := by
    funext i
    obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ i
    · simp
    · simpa using hρ j
  rw [map_mul, ← map_parityComponent, eval_psigma, hpoint, ← map_eval]
  simp [Me, mul_comm]

/-- Independent square classes force each rational parity component to
vanish whenever the original polynomial vanishes at the square roots. -/
theorem parityComponent_eval_eq_zero {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℚ) (x : ℚ)
    (η : Fin r → ℚ) (hη : ∀ i,η i≠0) (hK : Work.BW.KummerCond η)
    (ρ : Fin r → ℂ) (hρ : ∀ i,ρ i^2=(algebraMap ℚ ℂ) (η i))
    (hzero : eval₂ (algebraMap ℚ ℂ) (Fin.cons ((algebraMap ℚ ℂ) x) ρ) P=0) :
    ∀ e : Fin r → Fin 2, eval (Fin.cons x η) (parityComponent P e)=0 := by
  rw [eval_parity_expansion P x η ρ hρ] at hzero
  have h := Work.BW.kummer_indep_aux r (algebraMap ℚ ℂ) η hη hK ρ hρ
    (fun e => eval (Fin.cons x η) (parityComponent P e)) hzero
  intro e
  exact congrFun h e

/-- Raising independent square classes to an odd integral power
preserves their independence. This includes negative powers. -/
theorem kummerCond_odd_zpow {K : Type*} [Field K] {r : ℕ}
    (η : Fin r → K) (hη : ∀ i,η i≠0) (hK : Work.BW.KummerCond η)
    (s : ℤ) (hs : Odd s) : Work.BW.KummerCond (fun i => η i^s) := by
  intro e he hsq
  have hsq' : IsSquare (∏ i,η i^(s*(e i : ℕ))) := by
    have hprod : (∏ i,η i^(s*(e i : ℕ)))=∏ i,(η i^s)^(e i : ℕ) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [zpow_mul, zpow_natCast]
    rwa [hprod]
  have heven := Work.BW.kummer_prod_zpow_even η hη hK
    (fun i => s*(e i : ℕ)) hsq'
  obtain ⟨i,hi⟩ : ∃ i,e i≠0 := by
    by_contra! hh
    exact he (funext hh)
  have hei : (e i : ℕ)=1 := by
    have hlt := (e i).isLt
    have hn : (e i : ℕ)≠0 := fun h => hi (Fin.ext h)
    omega
  have hdiv : (2 : ℤ)∣s := by simpa [hei] using heven i
  obtain ⟨k,hk⟩ := hs
  obtain ⟨q,hq⟩ := hdiv
  omega

/-- At an odd half-integer center, vanishing at powers of square roots
forces every rational parity component to vanish at the corresponding
ordinary rational orbit point. -/
theorem parityComponent_eval_odd_half_eq_zero {r : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℚ)
    (η : Fin r → ℚ) (hη : ∀ i,η i≠0) (hK : Work.BW.KummerCond η)
    (ρ : Fin r → ℂ) (hρ : ∀ i,ρ i^2=(algebraMap ℚ ℂ) (η i))
    (s : ℤ) (hs : Odd s)
    (hzero : eval₂ (algebraMap ℚ ℂ)
      (Fin.cons ((algebraMap ℚ ℂ) ((s : ℚ)/2)) (fun i => ρ i^s)) P=0) :
    ∀ e : Fin r → Fin 2,
      eval (Fin.cons ((s : ℚ)/2) (fun i => η i^s)) (parityComponent P e)=0 := by
  apply parityComponent_eval_eq_zero P ((s : ℚ)/2) (fun i => η i^s)
    (fun i => zpow_ne_zero _ (hη i)) (kummerCond_odd_zpow η hη hK s hs)
    (fun i => ρ i^s) _ hzero
  intro i
  rw [← zpow_natCast, ← zpow_mul, mul_comm s, zpow_mul, zpow_natCast, hρ i]
  simp

end Laguerre.KummerDescent
