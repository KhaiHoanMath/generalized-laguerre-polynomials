import Laguerre.MultiformBalancedConstruction
import Laguerre.MultiformBalancedReduction
import Laguerre.MultiformWeakEight

/-!
# Unconditional simultaneous lower bounds by rank descent

Every nonsquare positive rational logarithmic system either has an
unbalanced height that can be eliminated or admits the constructed proper
character subgroup. The resulting smaller system satisfies the explicit
loss bounds used in strong rank induction. This proves the weak simultaneous
estimate, including one uniform eight-form estimate at ranks nine through
thirty-three, without an analytic hypothesis.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix Module Work.BW
open scoped Classical

/-- A single rank-dependent constant pays for the analytic construction,
the quotient-height losses, and the unbalanced-column branch. -/
def rankReductionConstant (r t : ℕ) : ℝ :=
  3+(constructionErrorConstant r t : ℝ)+
    balancedQuotientConstant r (constructionScaleBound r t : ℝ)

theorem rankReductionConstant_bounds (r t : ℕ) :
    1≤rankReductionConstant r t ∧ 3≤rankReductionConstant r t ∧
      (constructionErrorConstant r t : ℝ)≤rankReductionConstant r t ∧
      balancedQuotientConstant r (constructionScaleBound r t : ℝ)≤rankReductionConstant r t := by
  have hL : (1 : ℝ)≤constructionScaleBound r t := by exact_mod_cast constructionScaleBound_pos r t
  have hQ := balancedQuotientConstant_ge_one (r:=r) hL
  have hE : (0 : ℝ)≤constructionErrorConstant r t := Nat.cast_nonneg _
  unfold rankReductionConstant
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Quantitative rank descent is unconditional. The balanced branch uses
an actually constructed proper character subgroup; the unbalanced branch
eliminates a large-height column and one independent form. -/
theorem rational_rank_reduction {r t : ℕ} (ht : 1≤t) (htr : t<r) :
    RationalRankReduction r t (rankReductionConstant r t) := by
  intro S δ hδ hsmall hδtiny
  let K := rankReductionConstant r t
  let L : ℝ := constructionScaleBound r t
  let Q := balancedQuotientConstant r L
  have hK3 : 3≤K := (rankReductionConstant_bounds r t).2.1
  have hKE : (constructionErrorConstant r t : ℝ)≤K := (rankReductionConstant_bounds r t).2.2.1
  have hKQ : Q≤K := (rankReductionConstant_bounds r t).2.2.2
  have hL : 1≤L := by
    dsimp only [L]
    exact_mod_cast constructionScaleBound_pos r t
  have hR0 : 0≤S.geometricHeight := by linarith [S.geometricHeight_ge_one]
  have hT0 : 0≤S.logParameter := by linarith [S.logParameter_ge_one]
  obtain ⟨h,H,hh,hH,hR,hhL,hHL,hlogH,hlogW,hTh,hconstruct⟩ :=
    exists_balanced_character_parameters ht htr.le S
  by_cases hbalanced : ∀ j,S.heights j≤H
  · have hδconstruction : δ≤Real.exp (-((constructionErrorConstant r t : ℝ)*S.geometricHeight*S.logParameter^3)) := by
      apply hδtiny.trans
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKE hR0) (pow_nonneg hT0 _)
    obtain ⟨p,c,ρ,M,_hp,hdet,_hcLI,hc,hspan,hρpos,hρ,hM,hdefect,_hdefectle,hproduct⟩ :=
      hconstruct hbalanced δ hδ hsmall hδconstruction
    let W : ℝ := (t.factorial : ℝ)*S.coeffBound^t
    have hB : 0<S.coeffBound := by linarith [S.coeffBound_ge_four]
    have hW : 0<W := mul_pos (by exact_mod_cast Nat.factorial_pos t) (pow_pos hB _)
    have hWexp : W≤Real.exp (((r : ℝ)+1)*(h : ℝ)) :=
      (Real.log_le_iff_le_exp hW).mp hlogW
    obtain ⟨S',hroot,hlog,hforms⟩ := exists_bounded_reduced_rational_system S p hdet c
      hW.le hc hspan M hM.1 hρ.le hdefect
      (by exact_mod_cast hh) (by exact_mod_cast (show 0<H by omega)) hL
      hTh hhL hHL hlogH hWexp hproduct
    refine ⟨ρ,ρ-(restriction c M).rank,S',hρpos,hρ,hdefect,Nat.sub_le _ _,?_,?_,?_⟩
    · exact hroot.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKQ hR0) (sq_nonneg _))
    · exact hlog.trans (mul_le_mul_of_nonneg_right hKQ hT0)
    · intro i
      exact (hforms δ hδ hsmall i).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKQ hT0)) hδ)
  · push Not at hbalanced
    obtain ⟨j,hj⟩ := hbalanced
    have hlarge : S.geometricHeight<S.heights j := hR.trans_lt hj
    have ht2 := two_le_form_count_of_large_height S ht j hlarge
    obtain ⟨ρ,d,S',hρpos,hρ,hd,hdρ,hroot,hlog,hforms⟩ :=
      unbalanced_rational_rank_reduction S ht2 j hlarge.le δ hδ hsmall
    refine ⟨ρ,d,S',hρpos,hρ,hd,hdρ,?_,?_,?_⟩
    · exact hroot.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK3 hR0) (sq_nonneg _))
    · exact hlog.trans (mul_le_mul_of_nonneg_right hK3 hT0)
    · intro i
      exact (hforms i).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK3 hT0)) hδ)

/-- Every nonsquare rank has a proved uniform descent constant. -/
theorem exists_rational_rank_reduction (r t : ℕ) (ht : 1≤t) (htr : t<r) :
    ∃ K : ℝ,1≤K ∧ RationalRankReduction r t K :=
  ⟨rankReductionConstant r t,(rankReductionConstant_bounds r t).1,rational_rank_reduction ht htr⟩

/-- Unconditional simultaneous lower bounds for positive rational bases,
with the fixed logarithmic exponent `4*r` at rank `r`. -/
theorem exists_rational_multiform_estimate {r t : ℕ} (ht : 1≤t) (htr : t≤r) :
    ∃ C : ℝ,0<C ∧ RationalMultiformEstimate r t C (4*r) :=
  rational_multiform_estimates_of_rank_reduction exists_rational_rank_reduction r t ht htr

/-- One unconditional eight-form estimate covers every rank needed by the
nearby-node construction. Its larger logarithmic exponent is harmless in
the arithmetic exclusion argument. -/
theorem exists_weak_integral_eight_logarithm_estimate :
    ∃ C : ℝ,0<C ∧ Laguerre.WeakIntegralEightLogarithmEstimate C 132 :=
  exists_weak_integral_eight_of_rank_reduction exists_rational_rank_reduction

end Laguerre.Multiform
