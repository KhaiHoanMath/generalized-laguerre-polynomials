import Laguerre.SlabDescentJets

/-!
# The exact odd half-step for centered slab functions

Vanishing of all centered mixed jets at an odd half-integer transfers
to every integral parity component at the corresponding integer.
The complete descent-state corollary retains degree, coefficient-mass,
and phase-diameter bounds while allowing a new anchor.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

/-- A complete centered jet at an odd half-integer descends with no
loss of total derivative order. The old and new anchors are arbitrary. -/
theorem centeredJets_parityInteger_odd_half {r : ℕ}
    (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
    (ℓ : Fin r → ℂ) (hℓ : ∀ i,Complex.exp (ℓ i)=(p i : ℂ))
    (P : MvPolynomial (Fin (r+1)) ℤ) (hP : P.degreeOf 0=0)
    (c : Fin (r-1) → Fin r → ℤ) (a a' : Fin (r+1) →₀ ℕ)
    (s : ℤ) (hs : Odd s) (T : ℕ)
    (hzero : ∀ t : Fin (r-1) → ℕ,(∑ j,t j)≤T →
      centeredMixedFunction ℓ (anchoredCoefficients P a)
        (fun j=>integerEulerValue (c j)) 0 t ((s : ℂ)/2)=0)
    (e : Fin r → Fin 2) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    (ht : t₀+∑ j,t j≤T) :
    centeredMixedFunction ℓ (anchoredCoefficients (parityInteger P e) a')
      (fun j=>integerEulerValue (c j)) t₀ t (s : ℂ)=0 := by
  have hP' : (parityInteger P e).degreeOf 0=0 := by
    have hh := parityInteger_additive_degree P e
    omega
  apply anchored_centeredJets_of_eulerJets (parityInteger P e) hP' a' ℓ c (s : ℂ)
    T _ t₀ t ht
  intro u hu
  let ρ : Fin r → ℂ := fun i=>Complex.exp (ℓ i/2)
  have hρ (i : Fin r) : ρ i^2=(algebraMap ℚ ℂ) (p i : ℚ) := by
    calc
      ρ i^2=Complex.exp (ℓ i) := by
        dsimp [ρ]
        rw [pow_two,←Complex.exp_add]
        congr 1
        ring
      _=_ := by simpa using hℓ i
  have hhalf : Work.BW.ptC ℓ ((s : ℂ)/2)=
      Fin.cons ((algebraMap ℚ ℂ) ((s : ℚ)/2)) (fun i=>ρ i^s) := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [Work.BW.ptC]
    · dsimp [Work.BW.ptC,ρ]
      simp only [Fin.cons_succ]
      rw [←Complex.exp_int_mul]
      congr 1
      ring
  have hfull : Work.BW.ptC ℓ (s : ℂ)=
      (algebraMap ℚ ℂ) ∘ Fin.cons (s : ℚ) (fun i=>(p i : ℚ)^s) := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [Work.BW.ptC]
    · simp [Work.BW.ptC,Complex.exp_int_mul,hℓ]
  have hPQ : (map (Int.castRingHom ℚ) P).degreeOf 0=0 := by
    rw [degreeOf_map_int_rat,hP]
  have hinput (v : Fin (r-1) → ℕ) (hv : (∑ j,v j)≤T) :
      eval₂ (algebraMap ℚ ℂ)
        (Fin.cons ((algebraMap ℚ ℂ) ((s : ℚ)/2)) (fun i=>ρ i^s))
        (applyInvariantDerivsOver (fun j=>Fin.cons 0 (fun i=>(c j i : ℚ))) v
          (map (Int.castRingHom ℚ) P))=0 := by
    rw [←hhalf,eval_rational_torus_jets]
    exact eulerJets_of_anchored_centeredJets P hP a ℓ c ((s : ℂ)/2) T hzero v hv
  have hdesc := KummerDescent.parityComponent_mixed_jets_odd_half
    (map (Int.castRingHom ℚ) P) hPQ
    (fun j=>Fin.cons 0 (fun i=>(c j i : ℚ))) (fun i=>(p i : ℚ))
    (fun i=>by exact_mod_cast (hp i).ne_zero) (kummerCond_distinct_primes p hp hinj)
    ρ hρ s hs T hinput e u hu
  rw [←map_parityInteger] at hdesc
  rw [←eval_rational_torus_jets,hfull,eval₂_eq_eval_map,←map_eval,hdesc,map_zero]

/-- One integral parity component retains all state bounds and all
centered jets on a prescribed odd grid. The next anchor may be chosen
after the surviving component is selected. -/
theorem DescentState.exists_half_on_odd_grid {r : ℕ}
    (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
    (ℓ : Fin r → ℂ) (hℓ : ∀ i,Complex.exp (ℓ i)=(p i : ℂ))
    {M : Fin r → ℕ} {E H : ℝ} (S : DescentState r ℓ M E H)
    (c : Fin (r-1) → Fin r → ℤ) (a : Fin (r+1) →₀ ℕ)
    (J : Finset ℤ) (hJ : ∀ s∈J,Odd s) (T : ℕ)
    (hzero : ∀ s∈J,∀ t : Fin (r-1) → ℕ,(∑ j,t j)≤T →
      centeredMixedFunction ℓ (anchoredCoefficients S.polynomial a)
        (fun j=>integerEulerValue (c j)) 0 t ((s : ℂ)/2)=0) :
    ∃ e : Fin r → Fin 2,
      ∃ S' : DescentState r ℓ (fun j=>M j/2) (E/2) H,
        S'.polynomial=parityInteger S.polynomial e ∧
        ∀ a' : Fin (r+1) →₀ ℕ,∀ s∈J,∀ t₀ : ℕ,∀ t : Fin (r-1) → ℕ,
          t₀+∑ j,t j≤T →
          centeredMixedFunction ℓ (anchoredCoefficients S'.polynomial a')
            (fun j=>integerEulerValue (c j)) t₀ t (s : ℂ)=0 := by
  obtain ⟨e,S',hS'⟩ := S.exists_half
  refine ⟨e,S',hS',?_⟩
  intro a' s hs t₀ t ht
  rw [hS']
  exact centeredJets_parityInteger_odd_half p hp hinj ℓ hℓ S.polynomial S.pure
    c a a' s (hJ s hs) T (hzero s hs) e t₀ t ht

end Laguerre.Slab
