import Laguerre.MultiformQuotientBudgets
import Laguerre.MultiformColumnSystem
import Laguerre.MultiformInduction

/-!
# Quantitative descent from a proper character subgroup

The exact short-basis height product and logarithmic parameter envelopes
produce an honest smaller rational logarithmic system. A finite rank bound
controls the coefficient loss uniformly over every possible subgroup rank.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset Matrix Module Work.BW
open scoped Classical

/-- A fixed rank bound for all primitive-basis height factors. -/
def shortBasisUniform (r : ℕ) : ℝ :=
  1+∑ ρ∈Finset.range (r+1),shortBasisFactor r ρ*((r+1).factorial : ℝ)^2

theorem shortBasisUniform_ge_one (r : ℕ) : 1≤shortBasisUniform r := by
  have hs : 0≤∑ ρ∈Finset.range (r+1),shortBasisFactor r ρ*((r+1).factorial : ℝ)^2 :=
    Finset.sum_nonneg (fun ρ _ => by unfold shortBasisFactor; positivity)
  unfold shortBasisUniform
  linarith

theorem shortBasisFactor_le_uniform {r ρ : ℕ} (hρ : ρ≤r) :
    shortBasisFactor r ρ*((r+1).factorial : ℝ)^2≤shortBasisUniform r := by
  have hs := Finset.single_le_sum (s:=Finset.range (r+1))
    (f:=fun σ => shortBasisFactor r σ*((r+1).factorial : ℝ)^2)
    (fun σ _ => by unfold shortBasisFactor; positivity)
    (show ρ∈Finset.range (r+1) from Finset.mem_range.mpr (by omega))
  unfold shortBasisUniform
  linarith

/-- A uniform exponential envelope for both kernel directions and the
product of quotient heights. -/
def quotientLogEnvelope (r : ℕ) : ℝ :=
  shortBasisUniform r+1+(r : ℝ)*((r : ℝ)+4)+((r : ℝ)+1)

/-- One explicit constant bounds all losses in the balanced quotient step. -/
def balancedQuotientConstant (r : ℕ) (L : ℝ) : ℝ :=
  shortBasisUniform r*L^2+quotientBudget r (quotientLogEnvelope r)*L+1

theorem quotientLogEnvelope_nonneg (r : ℕ) : 0≤quotientLogEnvelope r := by
  have hC : 0≤shortBasisUniform r := (by norm_num : (0 : ℝ)≤1).trans (shortBasisUniform_ge_one r)
  unfold quotientLogEnvelope
  positivity

theorem quotientBudget_nonneg {r : ℕ} {K : ℝ} (hK : 0≤K) : 0≤quotientBudget r K := by
  unfold quotientBudget quotientCoefficientExponent
  positivity

theorem balancedQuotientConstant_ge_one {r : ℕ} {L : ℝ} (hL : 1≤L) :
    1≤balancedQuotientConstant r L := by
  have hC : 0≤shortBasisUniform r := (by norm_num : (0 : ℝ)≤1).trans (shortBasisUniform_ge_one r)
  have hQ := quotientBudget_nonneg (r:=r) (quotientLogEnvelope_nonneg r)
  unfold balancedQuotientConstant
  have hL0 : 0≤L := by linarith
  nlinarith

/-- The actual short character basis produces a smaller rational system
with exactly the two logarithmic losses allowed by the rank induction. -/
theorem exists_bounded_reduced_rational_system {r t q ρ : ℕ}
    (S : RationalLogSystem r t) (p : Fin t → Fin r)
    (hdet : (IntegerKernel.minor S.coeff p).det≠0)
    (c : Fin q → Fin r → ℤ) {W : ℝ}
    (hW : 0≤W) (hc : ∀ k i,|(c k i : ℝ)|≤W)
    (hspan : ∀ j : {j : Fin r // j∉Set.range p},
      (fun i => (IntegerKernel.direction S.coeff p j.val i : ℚ))∈
        Submodule.span ℚ (Set.range (fun k i => (c k i : ℚ))))
    (M : Fin ρ → Fin r → ℤ)
    (hM : LinearIndependent ℚ (fun j i => (M j i : ℚ)))
    (hρ : ρ≤r) (hdefect : 1≤ρ-(restriction c M).rank)
    {h H L : ℝ} (hh : 1≤h) (hH : 0<H) (hL : 1≤L)
    (hTh : S.logParameter≤h) (hhT : h≤L*S.logParameter)
    (hHT : H≤L*S.geometricHeight*S.logParameter)
    (hlogH : Real.log H≤((r : ℝ)+4)*h)
    (hWb : W≤Real.exp (((r : ℝ)+1)*h))
    (hproduct : (∏ j,weightedRowHeight S.heights (M j))≤
      shortBasisFactor r ρ*((r+1).factorial : ℝ)^2*h*H^(ρ-(restriction c M).rank)) :
    ∃ S' : RationalLogSystem ρ (ρ-(restriction c M).rank),
      S'.geometricHeight≤balancedQuotientConstant r L*S.geometricHeight*S.logParameter^2 ∧
      S'.logParameter≤balancedQuotientConstant r L*S.logParameter ∧
      ∀ δ : ℝ,0≤δ → (∀ i,|S.form i|≤δ) → ∀ j,
        |S'.form j|≤Real.exp (balancedQuotientConstant r L*S.logParameter)*δ := by
  let ell := (restriction c M).rank
  let d := ρ-ell
  let V := ∏ j,weightedRowHeight S.heights (M j)
  let C := shortBasisUniform r
  let K := quotientLogEnvelope r
  let Q := quotientBudget r K
  let Z := balancedQuotientConstant r L
  have hellρ : ell≤ρ := by simpa only [Fintype.card_fin] using (restriction c M).rank_le_card_height
  have hellr : ell≤r := hellρ.trans hρ
  have hdr : d≤r := (Nat.sub_le _ _).trans hρ
  have hd : 1≤d := hdefect
  have ht := S.form_count_le_rank
  have hrow (j : Fin ρ) : 2≤weightedRowHeight S.heights (M j) :=
    weightedRowHeight_ge_two S.heights S.heights_ge_two (M j) (by
      intro hz
      exact hM.ne_zero j (by simp only [hz,Pi.zero_apply,Int.cast_zero]; rfl))
  have hV1 : 1≤V := Finset.one_le_prod (fun j _ => by linarith [hrow j])
  have hV0 : 0≤V := by linarith
  have hC1 : 1≤C := shortBasisUniform_ge_one r
  have hC0 : 0≤C := by linarith
  have hK : 0≤K := quotientLogEnvelope_nonneg r
  have hQ : 0≤Q := quotientBudget_nonneg hK
  have hh0 : 0≤h := by linarith
  have hL0 : 0≤L := by linarith
  have hT0 : 0≤S.logParameter := by linarith [S.logParameter_ge_one]
  have hR0 : 0≤S.geometricHeight := by linarith [S.geometricHeight_ge_one]
  have hcoarse : V≤C*h*H^d := hproduct.trans (by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (shortBasisFactor_le_uniform hρ) hh0) (pow_pos hH _).le)
  have hVexp : V≤Real.exp (K*h) := by
    have hv := height_product_exponential_envelope hdr hcoarse hC0 hH hh
      (show 0≤(r : ℝ)+4 by positivity) hlogH
    apply hv.trans
    apply Real.exp_le_exp.mpr
    have hr : (0 : ℝ)≤r := Nat.cast_nonneg _
    unfold K quotientLogEnvelope C
    nlinarith
  have hWexp : W≤Real.exp (K*h) := hWb.trans (Real.exp_le_exp.mpr (by
    apply mul_le_mul_of_nonneg_right _ hh0
    have hr : 0≤(r : ℝ)*((r : ℝ)+4) := by positivity
    change (r : ℝ)+1≤C+1+(r : ℝ)*((r : ℝ)+4)+((r : ℝ)+1)
    linarith))
  have hBexp : S.coeffBound≤Real.exp h := S.coeffBound_le_exp_logParameter.trans (Real.exp_le_exp.mpr hTh)
  have hbudgets := quotient_exponential_budgets hellr ht hρ
    (show 0≤S.coeffBound by linarith [S.coeffBound_ge_four]) hW hV1 hh hK hBexp hWexp hVexp
  obtain ⟨S',_,_,hVS,hBS,hforms⟩ := exists_reduced_rational_system S p hdet c hc hspan M hM
  have hQZ : Q*L≤Z := by
    unfold Z balancedQuotientConstant
    have hh' : 0≤C*L^2 := by positivity
    change Q*L≤C*L^2+Q*L+1
    linarith
  have hCZ : C*L^2≤Z := by
    change C*L^2≤C*L^2+Q*L+1
    nlinarith
  have hQh : Q*h≤Z*S.logParameter := by
    calc
      _ ≤ Q*(L*S.logParameter) := mul_le_mul_of_nonneg_left hhT hQ
      _ = Q*L*S.logParameter := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hQZ hT0
  refine ⟨S',?_,?_,?_⟩
  · have hroot : V^(1/(d : ℝ))≤C*H*h :=
      geometric_root_le_of_coarse_product hd hV0 hC1 hH.le hh hcoarse
    change S'.heightProduct^(1/(d : ℝ))≤_
    rw [hVS]
    apply hroot.trans
    calc
      _ ≤ C*(L*S.geometricHeight*S.logParameter)*(L*S.logParameter) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hHT hC0) hhT hh0 (by positivity)
      _ = (C*L^2)*S.geometricHeight*S.logParameter^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCZ hR0) (sq_nonneg _)
  · change Real.log (S'.coeffBound*S'.heightProduct)≤_
    rw [hBS,hVS]
    exact hbudgets.1.trans hQh
  · intro δ hδ hs j
    apply (hforms δ hs j).trans
    exact mul_le_mul_of_nonneg_right (hbudgets.2.trans (Real.exp_le_exp.mpr hQh)) hδ

/-- Increasing the uniform loss constant preserves quantitative descent. -/
theorem RationalRankReduction.mono {r t : ℕ} {K K' : ℝ}
    (hred : RationalRankReduction r t K) (hKK' : K≤K') :
    RationalRankReduction r t K' := by
  intro S δ hδ hsmall hδtiny
  have hR : 0≤S.geometricHeight := by linarith [S.geometricHeight_ge_one]
  have hT : 0≤S.logParameter := by linarith [S.logParameter_ge_one]
  have htiny : δ≤Real.exp (-(K*S.geometricHeight*S.logParameter^3)) := by
    apply hδtiny.trans
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK' hR) (pow_nonneg hT _)
  obtain ⟨ρ,d,S',hρpos,hρ,hd,hdρ,hroot,hlog,hforms⟩ := hred S δ hδ hsmall htiny
  refine ⟨ρ,d,S',hρpos,hρ,hd,hdρ,?_,?_,?_⟩
  · exact hroot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK' hR) (sq_nonneg _))
  · exact hlog.trans (mul_le_mul_of_nonneg_right hKK' hT)
  · intro i
    exact (hforms i).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKK' hT)) hδ)

end Laguerre.Multiform
