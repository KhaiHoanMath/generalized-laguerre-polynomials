import Laguerre.SlabGridReproduction
import Laguerre.SlabControlledHalf
import Laguerre.SlabKummerStep
import Laguerre.SlabDescentIteration

/-!
# One complete scalar slab descent cycle

Starting with an odd grid, the proved analytic steps reproduce a long
integer grid, force the required half-integer values to vanish, and pass
to a nonzero integral parity component. The degree and phase bounds halve,
the coefficient mass stays bounded, and the total multiplicity loss is
exactly the stated sum of the individual interpolation losses.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

set_option maxHeartbeats 800000 in
theorem scalar_descent_cycle {n L X0 s T : ℕ}
    (hr : 2≤n+1) (hL : 1≤L) (hX0 : 1≤X0) (hs : s<dyadicStages L)
    (p M : Fin (n+1) → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (b : Fin (n+1) → ℤ) (k : Fin (n+1)) (hk : b k≠0)
    {B G E β : ℝ} (hB : 1≤B) (hb : ∀ i, |(b i:ℝ)|≤B)
    (hG : 1≤G) (hBL : 4*B*L≤G)
    (hlogG : Real.log G≤(X0:ℝ)/100)
    (hlogL : Real.log (2*(L:ℝ)+1)≤(X0:ℝ)/100)
    (hM : ∀ i, M i≤2*L)
    (hT : T≤10*(n+3)*L) (hbudget : (n+3)*dyadicLoss L s≤T)
    (hβ : 2≤β) (hlogβlo : 20*(n+1:ℝ)≤Real.log β)
    (hlogβhi : Real.log β≤40*(n+1:ℝ))
    (hβE : β*E≤2*((L:ℝ)/(2:ℝ)^s))
    (hweight : (∑ i, (M i:ℝ)*Real.log (p i))≤(n+1:ℝ)*((L:ℝ)/(2:ℝ)^s))
    (hlogA : Real.log (1+∑ i, Real.log (p i))≤X0)
    (hsmall : ‖scalarLogForm b (fun i => (Real.log (p i):ℂ))‖≤
      Real.exp (-(stageErrorBudget (n+1) ((L:ℝ)*X0)+2*L)))
    (D : DescentState (n+1) (fun i => (Real.log (p i):ℂ)) M E
      (3*(n+1:ℝ)*L*X0))
    (hzero : OddGridJets (fun i => (Real.log (p i):ℂ))
      (fun j : Fin n => hyperplaneDirection b k (k.succAbove j)) D.polynomial
      (dyadicGrid X0 s) T) :
    ∃ D' : DescentState (n+1) (fun i => (Real.log (p i):ℂ))
        (fun i => M i/2) (E/2) (3*(n+1:ℝ)*L*X0),
      OddGridJets (fun i => (Real.log (p i):ℂ))
        (fun j : Fin n => hyperplaneDirection b k (k.succAbove j)) D'.polynomial
        (dyadicGrid X0 (s+1)) (T-(n+3)*dyadicLoss L s) := by
  obtain ⟨a,ha⟩ := MvPolynomial.support_nonempty.mpr D.nonzero
  have hdata := D.stateAnalysis hr p M hp b k hk
    (by exact_mod_cast hL) (by exact_mod_cast hX0) hB hb hG hBL hlogG hlogL
    (fun i => by exact_mod_cast hM i) a ha
  have hfull := odd_grid_to_final_integer_grid hr hL hX0 hs p M hp b k hG
    D.polynomial a hdata hT hbudget hβ hlogβlo hlogβhi hβE hweight hlogA hsmall
    (hzero a)
  obtain ⟨hP,hX,hq,hw,hwq,hPX,hqX,hXcap⟩ :=
    cycle_scale_bounds (r:=n+1) (ν:=n+2) hr hL hX0 hs (by omega)
  have hPXhalf : 4*(2:ℝ)^(n+1)*((L:ℝ)*X0)≤
      ((L:ℝ)/(2:ℝ)^s)*(cycleRadius X0 s (n+2):ℝ) := by
    rw [cycle_width_product]
    rw [show n+2+1=(n+1)+2 by omega,pow_add]
    norm_num
    ring_nf
    exact le_rfl
  have hXsn : 1≤dyadicGrid X0 s := dyadicGrid_pos hX0 s
  have hXsr : (1:ℝ)≤dyadicGrid X0 s := by exact_mod_cast hXsn
  have hgridle : (dyadicGrid X0 s:ℝ)≤cycleRadius X0 s (n+2) := by
    exact_mod_cast dyadicGrid_le_cycleRadius X0 s (n+2)
  have hYw : (2*(dyadicGrid X0 s:ℝ))*((L:ℝ)/(2:ℝ)^s)≤2*((L:ℝ)*X0) := by
    calc
      _=2*(((L:ℝ)/(2:ℝ)^s)*(dyadicGrid X0 s:ℝ)) := by ring
      _=2*((L:ℝ)*X0) := by rw [dyadic_grid_width_product]
      _≤2*((L:ℝ)*X0) := le_rfl
  have hA : 1≤1+∑ i, Real.log (p i:ℝ) := by
    have hh : 0≤∑ i, Real.log (p i:ℝ) := sum_nonneg (fun i _ =>
      Real.log_nonneg (by exact_mod_cast (hp i).one_lt.le))
    linarith
  have hqlog := dyadic_loss_log_bound (s:=s) hL hA hlogA
  have hT' : ((T-(n+2)*dyadicLoss L s:ℕ):ℝ)≤10*((n+1:ℝ)+2)*(L:ℝ) := by
    have hh := (Nat.sub_le T ((n+2)*dyadicLoss L s)).trans hT
    exact_mod_cast hh
  let J : Finset ℤ := (Icc (-((2*dyadicGrid X0 (s+1):ℕ):ℤ))
    ((2*dyadicGrid X0 (s+1):ℕ):ℤ)).filter Odd
  have hJ : ∀ u∈J, Odd u := fun u hu => (mem_filter.mp hu).2
  have hhalf : ∀ u∈J, ∀ t : Fin n → ℕ,
      (∑ j, t j)≤T-(n+3)*dyadicLoss L s →
      centeredMixedFunction (fun i => (Real.log (p i):ℂ))
        (anchoredCoefficients D.polynomial a)
        (fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j)))
        0 t ((u:ℂ)/2)=0 := by
    intro u hu t ht
    have huabs : |u|≤((2*dyadicGrid X0 (s+1):ℕ):ℤ) :=
      abs_le.mpr (mem_Icc.mp (mem_filter.mp hu).1)
    have huY : |(u:ℝ)|≤2*(2*(dyadicGrid X0 s:ℝ)) := by
      have hh : |(u:ℝ)|≤((2*dyadicGrid X0 (s+1):ℕ):ℝ) := by exact_mod_cast huabs
      simpa only [dyadicGrid_succ,Nat.cast_mul,Nat.cast_ofNat] using hh
    have horder : (∑ j, t j)+dyadicLoss L s≤T-(n+2)*dyadicLoss L s := by
      have he : (n+3)*dyadicLoss L s=(n+2)*dyadicLoss L s+dyadicLoss L s := by ring
      omega
    exact controlled_half_grid_zero hr p M hp hinj b k hG D.polynomial a hdata hT'
      hP (by exact_mod_cast hX) (by exact_mod_cast hq) hw hwq hPXhalf hqX hXcap
      hβ hlogβlo hlogβhi hβE hweight hqlog hsmall
      (by linarith : 1≤2*(dyadicGrid X0 s:ℝ)) (by linarith) hYw
      hfull u (hJ u hu) huY t horder
  have hℓ (i : Fin (n+1)) : Complex.exp (Real.log (p i):ℂ)=(p i:ℂ) := by
    rw [←Complex.ofReal_exp,Real.exp_log (by exact_mod_cast (hp i).pos)]
    norm_cast
  obtain ⟨e,D',hD',hz'⟩ := D.exists_half_on_odd_grid p hp hinj
    (fun i => (Real.log (p i):ℂ)) hℓ
    (fun j : Fin n => hyperplaneDirection b k (k.succAbove j)) a J hJ
    (T-(n+3)*dyadicLoss L s) hhalf
  refine ⟨D',?_⟩
  intro a' u hu hub t₀ t ht
  exact hz' a' u (mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp hub),hu⟩) t₀ t ht

end Laguerre.Slab
