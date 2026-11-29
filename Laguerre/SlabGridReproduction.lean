import Laguerre.SlabControlledGrid
import Laguerre.SlabCycleGeometry

/-!
# Reproduction of the full integer grid within a dyadic cycle

One odd-grid step and then one integer doubling for each prime enlarge
the interpolation grid by the factor needed for the multiquadratic
half-step. The exact derivative losses are retained throughout.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

/-- Reproduce the final full integer grid from the initial odd grid,
spending one dyadic loss at each doubling. -/
theorem odd_grid_to_final_integer_grid {n L X0 s T : ℕ}
    (hr : 2≤n+1) (hL : 1≤L) (hX0 : 1≤X0) (hs : s<dyadicStages L)
    (p M : Fin (n+1) → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (b : Fin (n+1) → ℤ) (k : Fin (n+1))
    {G E β : ℝ} (hG : 1≤G)
    (P : MvPolynomial (Fin (n+1+1)) ℤ) (a : Fin (n+1+1) →₀ ℕ)
    (hdata : StateAnalysis p M b k L X0 G E P a)
    (hT : T≤10*(n+3)*L) (hbudget : (n+3)*dyadicLoss L s≤T)
    (hβ : 2≤β) (hlogβlo : 20*(n+1:ℝ)≤Real.log β)
    (hlogβhi : Real.log β≤40*(n+1:ℝ))
    (hβE : β*E≤2*((L:ℝ)/(2:ℝ)^s))
    (hweight : (∑ i, (M i:ℝ)*Real.log (p i))≤(n+1:ℝ)*((L:ℝ)/(2:ℝ)^s))
    (hlogA : Real.log (1+∑ i, Real.log (p i))≤X0)
    (hsmall : ‖scalarLogForm b (fun i => (Real.log (p i):ℂ))‖≤
      Real.exp (-(stageErrorBudget (n+1) ((L:ℝ)*X0)+2*L)))
    (hzero : ∀ l : ℤ, Odd l → |l|≤((2*dyadicGrid X0 s:ℕ):ℤ) →
      ∀ t₀ : ℕ, ∀ t : Fin n → ℕ, t₀+∑ j, t j≤T →
      centeredMixedFunction (fun i => (Real.log (p i):ℂ)) (anchoredCoefficients P a)
        (fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j))) t₀ t l=0) :
    ∀ l : ℤ, |l|≤(cycleRadius X0 s (n+2):ℤ) →
      ∀ t₀ : ℕ, ∀ t : Fin n → ℕ,
      t₀+∑ j, t j≤T-(n+2)*dyadicLoss L s →
      centeredMixedFunction (fun i => (Real.log (p i):ℂ)) (anchoredCoefficients P a)
        (fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j))) t₀ t l=0 := by
  have hT' (U : ℕ) (hU : U≤T) : (U:ℝ)≤10*((n+1:ℝ)+2)*(L:ℝ) := by
    have hh := hU.trans hT
    exact_mod_cast hh
  have hA : 1≤1+∑ i, Real.log (p i:ℝ) := by
    have hh : 0≤∑ i, Real.log (p i:ℝ) := sum_nonneg (fun i _ =>
      Real.log_nonneg (by exact_mod_cast (hp i).one_lt.le))
    linarith
  have hqlog := dyadic_loss_log_bound (s:=s) hL hA hlogA
  have hscales (ν : ℕ) (hν : ν≤n+2) :=
    cycle_scale_bounds (r:=n+1) hr hL hX0 hs hν
  have hqT : dyadicLoss L s≤T := by
    have hh : dyadicLoss L s≤(n+3)*dyadicLoss L s := by nlinarith
    exact hh.trans hbudget
  have hall (j : ℕ) (hj : j≤n+1) :
      ∀ l : ℤ, |l|≤(cycleRadius X0 s (j+1):ℤ) →
      ∀ t₀ : ℕ, ∀ t : Fin n → ℕ,
      t₀+∑ k, t k≤T-(j+1)*dyadicLoss L s →
      centeredMixedFunction (fun i => (Real.log (p i):ℂ)) (anchoredCoefficients P a)
        (fun k' => integerEulerValue (hyperplaneDirection b k (k.succAbove k'))) t₀ t l=0 := by
    induction j with
    | zero =>
        intro l hl t₀ t ht
        obtain ⟨hP,hX,hq,hw,hwq,hPX,hqX,hXcap⟩ := hscales 0 (by omega)
        have heven : Even (cycleRadius X0 s 0) := by
          refine ⟨dyadicGrid X0 s,?_⟩
          rw [cycleRadius_zero]
          omega
        apply controlled_odd_grid_zero hr p M hp b k hG P a hdata (hT' T le_rfl)
          hP (by exact_mod_cast hX) heven (by exact_mod_cast hq) hw hwq
          hPX hqX hXcap hβ hlogβlo hlogβhi hβE hweight hqlog hsmall
          (by simpa only [cycleRadius_zero] using hzero)
          l (by simpa only [cycleRadius_succ] using hl) t₀ t
        simpa only [zero_add,one_mul] using (show t₀+∑ j,t j+dyadicLoss L s≤T by omega)
    | succ j ih =>
        intro l hl t₀ t ht
        obtain ⟨hP,hX,hq,hw,hwq,hPX,hqX,hXcap⟩ := hscales (j+1) (by omega)
        have hused : (j+2)*dyadicLoss L s≤T :=
          (Nat.mul_le_mul_right (dyadicLoss L s) (show j+2≤n+3 by omega)).trans hbudget
        have heq : (j+2)*dyadicLoss L s=(j+1)*dyadicLoss L s+dyadicLoss L s := by ring
        have ht' : t₀+∑ k,t k≤T-(j+2)*dyadicLoss L s := by
          simpa only [Nat.add_assoc] using ht
        apply controlled_integer_grid_zero hr p M hp b k hG P a hdata
          (hT' (T-(j+1)*dyadicLoss L s) (Nat.sub_le _ _))
          hP (by exact_mod_cast hX) (by exact_mod_cast hq) hw hwq
          hPX hqX hXcap hβ hlogβlo hlogβhi hβE hweight hqlog hsmall
          (ih (by omega)) l (by simpa only [cycleRadius_succ] using hl) t₀ t
        omega
  simpa only [Nat.add_assoc] using hall (n+1) le_rfl

end Laguerre.Slab
