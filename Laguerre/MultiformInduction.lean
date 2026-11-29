import Laguerre.MultiformSystems

/-!
# Strong rank induction for simultaneous logarithms

A quantitative reduction to fewer independent logarithms implies a
simultaneous lower bound with logarithmic exponent `4*r`. Finite lower-rank
families admit one common coefficient, and an explicit loss calculation
absorbs the reduced heights, coefficient logarithms, and form amplification.

This module proves the induction step. The nonsquare rank-reduction premise
must be supplied by the auxiliary-polynomial construction and its numerical
parameter estimates; it is not postulated as a theorem here.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset
open scoped Classical

/-- Quantitative rank reduction sufficient for the weak simultaneous estimate.
Every datum and every loss is explicit; this predicate is not an axiom. -/
def RationalRankReduction (r t : ℕ) (K : ℝ) : Prop :=
  ∀ S : RationalLogSystem r t, ∀ δ : ℝ, 0≤δ → (∀ i,|S.form i|≤δ) →
    δ≤Real.exp (-(K*S.geometricHeight*S.logParameter^3)) →
    ∃ (ρ d : ℕ) (S' : RationalLogSystem ρ d),
      1≤ρ ∧ ρ<r ∧ 1≤d ∧ d≤ρ ∧
      S'.geometricHeight≤K*S.geometricHeight*S.logParameter^2 ∧
      S'.logParameter≤K*S.logParameter ∧
      ∀ i,|S'.form i|≤Real.exp (K*S.logParameter)*δ

/-- A fixed increase of the logarithmic exponent absorbs the complete
polynomial height and coefficient loss of a lower-rank system. -/
theorem rank_loss_budget {r ρ : ℕ} (hρ : ρ<r)
    {x h x' h' K C : ℝ} (hx : 1≤x) (hh : 1≤h) (_hx' : 0≤x') (hh' : 0≤h')
    (hK : 1≤K) (hC : 0≤C) (hroot : x'≤K*x*h^2) (hlog : h'≤K*h) :
    K*h+C*x'*h'^(4*ρ)≤(C*K^(4*r+1)+K)*x*h^(4*r) := by
  have hx0 : 0≤x := by linarith
  have hh0 : 0≤h := by linarith
  have hK0 : 0≤K := by linarith
  have hnew : C*x'*h'^(4*ρ)≤C*K^(4*r+1)*x*h^(4*r) := by
    have hp := pow_le_pow_left₀ hh' hlog (4*ρ)
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hroot hC) hp
      (pow_nonneg hh' _) (by positivity)
    have he : C*(K*x*h^2)*(K*h)^(4*ρ)=C*K^(4*ρ+1)*x*h^(4*ρ+2) := by
      rw [mul_pow,pow_add,pow_add,pow_one]
      ring
    rw [he] at hm
    apply hm.trans
    have hkpow := pow_le_pow_right₀ hK (show 4*ρ+1≤4*r+1 by omega)
    have hhpow := pow_le_pow_right₀ hh (show 4*ρ+2≤4*r by omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkpow hC) hx0) hhpow (by positivity) (by positivity)
  have hsmall : K*h≤K*x*h^(4*r) := by
    have hp : h≤h^(4*r) := by
      simpa only [pow_one] using pow_le_pow_right₀ hh (show 1≤4*r by omega)
    have hm := mul_le_mul_of_nonneg_left hp hK0
    have hxmul := mul_le_mul_of_nonneg_right hx (show 0≤K*h^(4*r) by positivity)
    nlinarith only [hm,hxmul]
  nlinarith only [hnew,hsmall]

/-- Finite lower-rank families admit one common positive coefficient,
without changing their individual logarithmic exponents. -/
theorem exists_uniform_lower_rank_coefficient (r : ℕ)
    (h : ∀ ρ,ρ<r → ∀ d,1≤d → d≤ρ →
      ∃ C : ℝ,0<C ∧ RationalMultiformEstimate ρ d C (4*ρ)) :
    ∃ C : ℝ,1≤C ∧ ∀ ρ,ρ<r → ∀ d,1≤d → d≤ρ →
      RationalMultiformEstimate ρ d C (4*ρ) := by
  let ι := Fin r × Fin (r+1)
  have hex (i : ι) : ∃ C : ℝ,0<C ∧
      ((1≤(i.2 : ℕ) ∧ (i.2 : ℕ)≤(i.1 : ℕ)) →
        RationalMultiformEstimate i.1 i.2 C (4*(i.1 : ℕ))) := by
    by_cases hi : 1≤(i.2 : ℕ) ∧ (i.2 : ℕ)≤(i.1 : ℕ)
    · obtain ⟨C,hC,hE⟩ := h i.1 i.1.isLt i.2 hi.1 hi.2
      exact ⟨C,hC,fun _ => hE⟩
    · exact ⟨1,by norm_num,fun hi' => (hi hi').elim⟩
  choose C hC hE using hex
  let C0 : ℝ := 1+∑ i : ι,|C i|
  have hC0 : 1≤C0 := by
    dsimp only [C0]
    have hh : 0≤∑ i : ι,|C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    linarith
  have hle (i : ι) : C i≤C0 := by
    have hh := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
    have hc := le_abs_self (C i)
    dsimp only [C0]
    linarith
  refine ⟨C0,hC0,?_⟩
  intro ρ hρ d hd hdρ
  let i : ι := (⟨ρ,hρ⟩,⟨d,by omega⟩)
  exact (hE i ⟨hd,hdρ⟩).mono_constant (hle i)

/-- Strong rank induction from the actual quantitative reduction step.
The coefficient may depend on rank and form count; the logarithmic exponent
is the explicit integer `4*r`. -/
theorem rational_multiform_estimates_of_rank_reduction
    (hred : ∀ r t,1≤t → t<r → ∃ K : ℝ,1≤K ∧ RationalRankReduction r t K) :
    ∀ r t,1≤t → t≤r → ∃ C : ℝ,0<C ∧ RationalMultiformEstimate r t C (4*r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      intro t ht htr
      by_cases heq : t=r
      · subst t
        let C : ℝ := (r : ℝ)*(r.factorial : ℝ)+r+2
        have hC : 0<C := by unfold C; positivity
        exact ⟨C,hC,(square_rationalMultiformEstimate ht).mono_exponent hC.le (by omega)⟩
      have hlt : t<r := lt_of_le_of_ne htr heq
      obtain ⟨K,hK,hstep⟩ := hred r t ht hlt
      obtain ⟨C,hC,hprior⟩ := exists_uniform_lower_rank_coefficient r (fun ρ hρ d hd hdρ => ih ρ hρ d hd hdρ)
      let Cbig : ℝ := C*K^(4*r+1)+K+1
      have hCbig : 0<Cbig := by unfold Cbig; positivity
      refine ⟨Cbig,hCbig,?_⟩
      intro S
      have hx := S.geometricHeight_ge_one
      have hy := S.logParameter_ge_one
      by_contra! hsmall
      let δ := Real.exp (-(Cbig*S.geometricHeight*S.logParameter^(4*r)))
      have hδ : 0≤δ := (Real.exp_pos _).le
      have hCK : K≤Cbig := by
        unfold Cbig
        have hh : 0≤C*K^(4*r+1) := by positivity
        linarith
      have hδsmall : δ≤Real.exp (-(K*S.geometricHeight*S.logParameter^3)) := by
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        have hp := pow_le_pow_right₀ S.logParameter_ge_one (show 3≤4*r by omega)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hCK
          (by linarith [S.geometricHeight_ge_one])) hp (by positivity)
          (by positivity)
      obtain ⟨ρ,d,S',hρpos,hρ,hd,hdρ,hroot,hlog,hforms⟩ := hstep S δ hδ hsmall hδsmall
      obtain ⟨i,hi⟩ := hprior ρ hρ d hd hdρ S'
      have hbudget := rank_loss_budget (C:=C) hρ S.geometricHeight_ge_one S.logParameter_ge_one
        (by linarith [S'.geometricHeight_ge_one]) (by linarith [S'.logParameter_ge_one])
        hK (by linarith) hroot hlog
      have hupper : Real.exp (K*S.logParameter)*δ≤
          Real.exp (-(C*S'.geometricHeight*S'.logParameter^(4*ρ))) := by
        rw [show δ=Real.exp (-(Cbig*S.geometricHeight*S.logParameter^(4*r))) from rfl,
          ←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmain : 0≤S.geometricHeight*S.logParameter^(4*r) := by
          have hx := S.geometricHeight_ge_one
          have hy := S.logParameter_ge_one
          positivity
        dsimp only [Cbig]
        nlinarith only [hbudget,hmain]
      exact (not_lt_of_ge ((hforms i).trans hupper)) hi

/-- A finite rank range has one absolute coefficient and one exponent. -/
theorem rational_multiform_estimates_up_to_of_rank_reduction
    (hred : ∀ r t,1≤t → t<r → ∃ K : ℝ,1≤K ∧ RationalRankReduction r t K)
    (R : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ r,r≤R → ∀ t,1≤t → t≤r →
      RationalMultiformEstimate r t C (4*R) := by
  obtain ⟨C,hC,hest⟩ := exists_uniform_lower_rank_coefficient (R+1)
    (fun r _ t ht htr => rational_multiform_estimates_of_rank_reduction hred r t ht htr)
  refine ⟨C,by linarith,?_⟩
  intro r hr t ht htr
  exact (hest r (by omega) t ht htr).mono_exponent (by linarith) (by omega)

end Laguerre.Multiform
