import Laguerre.SlabDescentBounds

/-!
# Complete iteration of the scalar dyadic descent

Each cycle enlarges the odd grid, halves every torus degree and spends
`(r+2) * dyadicLoss L s` derivative orders. The exact sum bound leaves a
positive reserve throughout the descent. After `dyadicStages L` cycles,
the polynomial is a nonzero constant, contradicting even its order-zero
vanishing at the odd point one.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

/-- All centered mixed jets on the signed odd grid of radius `2X`.
Anchors are arbitrary, so recentering is available after each parity step. -/
def OddGridJets {r : ℕ} (ℓ : Fin r → ℂ) (c : Fin (r-1) → Fin r → ℤ)
    (P : MvPolynomial (Fin (r+1)) ℤ) (X T : ℕ) : Prop :=
  ∀ a : Fin (r+1) →₀ ℕ,∀ x : ℤ,Odd x → |x|≤((2*X : ℕ) : ℤ) →
    ∀ t₀ : ℕ,∀ t : Fin (r-1) → ℕ,t₀+∑ j,t j≤T →
      centeredMixedFunction ℓ (anchoredCoefficients P a)
        (fun j=>integerEulerValue (c j)) t₀ t (x : ℂ)=0

def stageOrder (r L s : ℕ) : ℕ :=
  10*(r+2)*L-∑ i∈Finset.range s,(r+2)*dyadicLoss L i

@[simp] theorem stageOrder_zero (r L : ℕ) : stageOrder r L 0=10*(r+2)*L := by
  simp [stageOrder]

theorem stageOrder_le (r L s : ℕ) : stageOrder r L s≤10*(r+2)*L := Nat.sub_le _ _

theorem partial_dyadic_loss_le {L s : ℕ} (hL : 1≤L) (r : ℕ)
    (hs : s≤dyadicStages L) :
    (∑ i∈Finset.range s,(r+2)*dyadicLoss L i)≤5*(r+2)*L := by
  apply le_trans _ (dyadic_total_mixed_loss_le hL r)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs) (fun _ _ _=>Nat.zero_le _)

theorem stageOrder_reserve {L s : ℕ} (hL : 1≤L) (r : ℕ)
    (hs : s≤dyadicStages L) : 5*(r+2)*L≤stageOrder r L s := by
  have hh := partial_dyadic_loss_le hL r hs
  have he : 10*(r+2)*L=2*(5*(r+2)*L) := by ring
  unfold stageOrder
  rw [he]
  omega

theorem stageOrder_next {L s : ℕ} (_hL : 1≤L) (r : ℕ)
    (_hs : s<dyadicStages L) :
    stageOrder r L (s+1)=stageOrder r L s-(r+2)*dyadicLoss L s := by
  simp only [stageOrder,Finset.sum_range_succ,Nat.sub_add_eq]

theorem stageOrder_enough {L s : ℕ} (hL : 1≤L) (r : ℕ)
    (hs : s<dyadicStages L) : (r+2)*dyadicLoss L s≤stageOrder r L s := by
  have hh := partial_dyadic_loss_le hL r (Nat.succ_le_of_lt hs)
  rw [Finset.sum_range_succ] at hh
  have hb : 5*(r+2)*L≤10*(r+2)*L := by nlinarith
  have hh' := hh.trans hb
  unfold stageOrder
  omega

theorem dyadic_next_phase (E : ℝ) (s : ℕ) :
    (E/(2 : ℝ)^s)/2=E/(2 : ℝ)^(s+1) := by rw [div_div,pow_succ]

theorem OddGridJets.eval_one_eq_zero {r X T : ℕ} {ℓ : Fin r → ℂ}
    {c : Fin (r-1) → Fin r → ℤ} {P : MvPolynomial (Fin (r+1)) ℤ}
    (hz : OddGridJets ℓ c P X T) (hpure : P.degreeOf 0=0) (hX : 1≤X) :
    eval₂ (Int.castRingHom ℂ) (Work.BW.ptC ℓ 1) P=0 := by
  have hzero : ∀ t : Fin (r-1) → ℕ,(∑ j,t j)≤T →
      centeredMixedFunction ℓ (anchoredCoefficients P 0)
        (fun j=>integerEulerValue (c j)) 0 t (1 : ℂ)=0 := by
    intro t ht
    have hh := hz 0 1 (by norm_num : Odd (1 : ℤ)) (by
      have h : (1 : ℤ)≤X := by exact_mod_cast hX
      norm_num only [abs_one,Nat.cast_mul,Nat.cast_ofNat]
      omega) 0 t (by simpa using ht)
    simpa only [Int.cast_one] using hh
  have he := eulerJets_of_anchored_centeredJets P hpure 0 ℓ c 1 T hzero
    (fun _=>0) (by simp)
  have hfold (l : List (Fin (r-1))) :
      foldIterates (fun j=>Work.BW.TC.eulerEnd (fun i=>(c j i : ℂ)))
        (fun _=>0) l (map (Int.castRingHom ℂ) P)=map (Int.castRingHom ℂ) P := by
    induction l with
    | nil => rfl
    | cons j l ih => simpa only [foldIterates,List.foldr_cons,Function.iterate_zero,
        Function.id_def] using ih
  simpa only [applyEulerDerivatives,Function.iterate_zero,Function.id_def,hfold,
    Work.BW.fAt,MvPolynomial.eval_map] using he

/-- Iteration to the terminal constant. The hypothesis is exactly one
actual analytic/parity cycle; no logarithmic estimate is postulated here. -/
theorem dyadic_descent_contradiction {r L X0 : ℕ} (_hL : 1≤L) (hX0 : 1≤X0)
    (ℓ : Fin r → ℂ) (c : Fin (r-1) → Fin r → ℤ) (M : Fin r → ℕ)
    (hM : ∀ j,M j≤2*L) (E H : ℝ)
    (S0 : DescentState r ℓ M E H)
    (hz0 : OddGridJets ℓ c S0.polynomial X0 (10*(r+2)*L))
    (hcycle : ∀ s : ℕ,s<dyadicStages L →
      ∀ S : DescentState r ℓ (fun j=>M j/2^s) (E/(2 : ℝ)^s) H,
      OddGridJets ℓ c S.polynomial (dyadicGrid X0 s) (stageOrder r L s) →
      ∃ S' : DescentState r ℓ (fun j=>M j/2^(s+1)) (E/(2 : ℝ)^(s+1)) H,
        OddGridJets ℓ c S'.polynomial (dyadicGrid X0 (s+1)) (stageOrder r L (s+1))) :
    False := by
  have hiter (s : ℕ) (hs : s≤dyadicStages L) :
      ∃ S : DescentState r ℓ (fun j=>M j/2^s) (E/(2 : ℝ)^s) H,
        OddGridJets ℓ c S.polynomial (dyadicGrid X0 s) (stageOrder r L s) := by
    induction s with
    | zero =>
        have hM0 : (fun j=>M j/2^0)=M := by funext j; simp
        have hE0 : E/(2 : ℝ)^0=E := by simp
        rw [hM0,hE0]
        exact ⟨S0,by simpa only [dyadicGrid,pow_zero,one_mul,stageOrder_zero] using hz0⟩
    | succ s ih =>
        obtain ⟨S,hS⟩ := ih (by omega)
        exact hcycle s (by omega) S hS
  obtain ⟨S,hS⟩ := hiter (dyadicStages L) le_rfl
  have hX : 1≤dyadicGrid X0 (dyadicStages L) := by
    unfold dyadicGrid
    have hp : 1≤2^dyadicStages L := Nat.one_le_pow _ _ (by omega)
    exact one_le_mul_of_one_le_of_one_le hp hX0
  exact S.final_eval_ne_zero hM (Work.BW.ptC ℓ 1) (hS.eval_one_eq_zero S.pure hX)

end Laguerre.Slab
