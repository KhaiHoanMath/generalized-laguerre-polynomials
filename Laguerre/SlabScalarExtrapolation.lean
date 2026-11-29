import Laguerre.SlabAuxiliaryDerivatives
import Laguerre.MultiformExtrapolation

/-!
# Arithmetic separation and perturbation for the scalar slab construction

At every integer node, a single explicitly bounded denominator clears all
mixed derivative values. A nonzero value therefore has an explicit lower
bound, independent of the auxiliary coefficients. Analytic growth and
perturbation bounds retain the thin logarithmic phase.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

theorem log_commonDenominator {r : ℕ} (p M : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (X : ℕ) :
    Real.log (commonDenominator p M X:ℝ)=
      (X:ℝ)*∑ i, (M i:ℝ)*Real.log (p i) := by
  have heq : clearedMonomial p M X (0 : Fin r → ℤ) 0=commonDenominator p M X := by
    simp [clearedMonomial,clearingExponent,commonDenominator]
    apply prod_congr rfl
    intro i _
    rw [←Nat.cast_mul,Int.toNat_natCast]
  have hh := log_clearedMonomial p M hp X (0 : Fin r → ℤ) 0
    (by intro i; simp) (by simp)
  simpa only [heq,Int.cast_zero,zero_mul,add_zero] using hh

theorem commonDenominator_le_exp {r : ℕ} (p M : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (X : ℕ) {U : ℝ}
    (hU : (∑ i, (M i:ℝ)*Real.log (p i))≤U) :
    (commonDenominator p M X:ℝ)≤Real.exp ((X:ℝ)*U) := by
  have hpos : (0:ℝ)<commonDenominator p M X := by
    exact_mod_cast commonDenominator_pos p M hp X
  apply (Real.log_le_iff_le_exp hpos).mp
  rw [log_commonDenominator p M hp X]
  exact mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)

/-- Exact clearing of a complete rational mixed-derivative value. -/
theorem commonDenominator_mul_derivativeValue {r D X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ) (hp : ∀ i, 0<p i)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (z : CoefficientIndex D S → ℤ)
    (e : Work.BW.AuxEqnIdx r X T) :
    (commonDenominator p M X:ℚ)*(∑ lm, derivativeRow p γ e lm*(z lm:ℚ))=
      ((∑ lm, clearedDerivativeRow p M γ e lm*z lm:ℤ):ℚ) := by
  rw [mul_sum]
  simp only [Int.cast_sum,Int.cast_mul]
  apply sum_congr rfl
  intro lm _
  rw [←mul_assoc,commonDenominator_mul_derivativeRow p M hp hS γ e lm]

/-- Rational discreteness gives a lower bound without a coefficient-height
factor: the arithmetic cost is just the denominator of the signed support. -/
theorem norm_derivativeValue_lower {r D X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ) (hp : ∀ i, 0<p i)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (z : CoefficientIndex D S → ℤ)
    (e : Work.BW.AuxEqnIdx r X T) {U : ℝ}
    (hU : (∑ i, (M i:ℝ)*Real.log (p i))≤U)
    (hne : (∑ lm, derivativeRow p γ e lm*(z lm:ℚ))≠0) :
    Real.exp (-((X:ℝ)*U))≤
      ‖((∑ lm, derivativeRow p γ e lm*(z lm:ℚ)):ℂ)‖ := by
  let I : ℤ := ∑ lm, clearedDerivativeRow p M γ e lm*z lm
  have heq := commonDenominator_mul_derivativeValue p M hp hS γ z e
  have hden : (commonDenominator p M X:ℚ)≠0 := by
    exact_mod_cast (commonDenominator_pos p M hp X).ne'
  have hI : I≠0 := by
    intro hi
    change (commonDenominator p M X:ℚ)*(∑ lm, derivativeRow p γ e lm*(z lm:ℚ))=
      (I:ℚ) at heq
    rw [hi,Int.cast_zero] at heq
    exact hne ((mul_eq_zero.mp heq).resolve_left hden)
  have hone : (1:ℝ)≤‖(I:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hI
  have hc := congrArg (fun a : ℚ => (a:ℂ)) heq
  have hnorm := congrArg (fun a : ℂ => ‖a‖) hc
  simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,norm_mul,
    Complex.norm_natCast] at hnorm
  have hnorm' : (commonDenominator p M X:ℝ)*
      ‖((∑ lm, derivativeRow p γ e lm*(z lm:ℚ)):ℂ)‖=‖(I:ℂ)‖ := by
    simpa only [I,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,
      Int.cast_sum,Int.cast_mul] using hnorm
  have hbound := commonDenominator_le_exp p M hp X hU
  have hmul := mul_le_mul_of_nonneg_right hbound
    (norm_nonneg ((∑ lm, derivativeRow p γ e lm*(z lm:ℚ)):ℂ))
  rw [Real.exp_neg,←one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  nlinarith [hnorm',hone]

theorem norm_centeredMixedFunction_at_integer_lower {r D X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ) (hp : ∀ i, 0<p i)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (z : CoefficientIndex D S → ℤ)
    (e : Work.BW.AuxEqnIdx r X T) {U : ℝ}
    (hU : (∑ i, (M i:ℝ)*Real.log (p i))≤U)
    (hne : centeredMixedFunction (fun i => (Real.log (p i):ℂ))
      z γ e.2.1.1 e.2.1.2 e.1≠0) :
    Real.exp (-((X:ℝ)*U))≤
      ‖centeredMixedFunction (fun i => (Real.log (p i):ℂ))
        z γ e.2.1.1 e.2.1.2 e.1‖ := by
  rw [centeredMixedFunction_at_integer p hp z γ e] at hne ⊢
  apply norm_derivativeValue_lower p M hp hS γ z e hU
  intro hz
  apply hne
  exact_mod_cast hz

theorem differentiable_centeredMixedFunction {r D : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ : Fin r → ℂ)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t₀ : ℕ) (t : Fin (r-1) → ℕ) :
    Differentiable ℂ (centeredMixedFunction ℓ z γ t₀ t) := by
  unfold centeredMixedFunction
  fun_prop

theorem norm_mixed_coefficient_le {r D T : ℕ}
    {S : Finset (Fin r → ℤ)} (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    {H G : ℝ} (hG : 1≤G) (hD : (D:ℝ)≤G)
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G) (ht : t₀+∑ j, t j≤T)
    (lm : CoefficientIndex D S) :
    ‖(z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*
      (∏ j, (γ j lm.2:ℂ)^(t j))‖≤Real.exp H*G^T := by
  have hm := abs_derivativeMoment_le lm.1 D T 1 t₀ t (fun j => γ j lm.2)
    hG (le_refl (1:ℝ)) (Nat.le_of_lt_succ lm.1.2) hD (by norm_num) ht
    (hγ lm.2 lm.2.2)
  have heq : (z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*
      (∏ j, (γ j lm.2:ℂ)^(t j))=
      (z lm:ℂ)*(derivativeMoment lm.1 1 t₀ t (fun j => γ j lm.2):ℂ) := by
    simp only [derivativeMoment,Int.cast_mul,Int.cast_natCast,
      Int.cast_pow,one_pow,mul_one,Int.cast_prod]
    ring
  rw [heq,norm_mul,Complex.norm_intCast,Complex.norm_intCast]
  apply mul_le_mul (hz lm) (by simpa only [one_pow,mul_one] using hm)
    (abs_nonneg _) (Real.exp_nonneg _)

/-- Every mixed function retains the slab phase in its analytic growth. -/
theorem norm_centeredMixedFunction_le {r D T : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ : Fin r → ℂ)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    {H G E : ℝ} (hG : 1≤G) (hD : (D:ℝ)≤G)
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G) (ht : t₀+∑ j, t j≤T)
    (hphase : ∀ v∈S, ‖∑ i, (v i:ℂ)*ℓ i‖≤E) (w : ℂ) :
    ‖centeredMixedFunction ℓ z γ t₀ t w‖≤
      ((D:ℝ)+1)*S.card*Real.exp H*G^T*(max 1 ‖w‖)^D*Real.exp (‖w‖*E) := by
  have hterm (lm : CoefficientIndex D S) :
      ‖(z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*w^((lm.1:ℕ)-t₀)*
        (∏ j, (γ j lm.2:ℂ)^(t j))*
        Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)‖≤
      Real.exp H*G^T*(max 1 ‖w‖)^D*Real.exp (‖w‖*E) := by
    have hc := norm_mixed_coefficient_le z γ t₀ t hG hD hz hγ ht lm
    have hp : ‖w‖^((lm.1:ℕ)-t₀)≤(max 1 ‖w‖)^D :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by have := lm.1.2; omega))
    have he : ‖Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)‖≤
        Real.exp (‖w‖*E) := by
      apply (Complex.norm_exp_le_exp_norm _).trans
      apply Real.exp_le_exp.mpr
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hphase lm.2 lm.2.2) (norm_nonneg _)
    have heq : (z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*w^((lm.1:ℕ)-t₀)*
        (∏ j, (γ j lm.2:ℂ)^(t j))=
      ((z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*(∏ j, (γ j lm.2:ℂ)^(t j)))*
        w^((lm.1:ℕ)-t₀) := by ring
    rw [heq,norm_mul,norm_mul,norm_pow]
    exact mul_le_mul (mul_le_mul hc hp (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (by linarith : 0≤G) _)))
      he (norm_nonneg _) (by positivity)
  unfold centeredMixedFunction
  calc
    _ ≤ ∑ lm, ‖(z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*w^((lm.1:ℕ)-t₀)*
        (∏ j, (γ j lm.2:ℂ)^(t j))*
        Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)‖ := norm_sum_le _ _
    _ ≤ ∑ _lm : CoefficientIndex D S,
        Real.exp H*G^T*(max 1 ‖w‖)^D*Real.exp (‖w‖*E) :=
      sum_le_sum (fun lm _ => hterm lm)
    _ = _ := by
      simp only [sum_const,card_univ,card_coefficients,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring

theorem norm_exp_sub_le_of_small_difference (a b : ℂ) {E δ : ℝ}
    (hb : ‖b‖≤E) (hd : ‖a-b‖≤δ) (hδ : δ≤1) :
    ‖Complex.exp a-Complex.exp b‖≤2*δ*Real.exp E := by
  have heq : Complex.exp a-Complex.exp b=
      Complex.exp b*(Complex.exp (a-b)-1) := by
    rw [mul_sub_one,←Complex.exp_add,add_sub_cancel]
  have hδ0 : 0≤δ := (norm_nonneg _).trans hd
  rw [heq,norm_mul]
  have hb' : ‖Complex.exp b‖≤Real.exp E :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hb)
  have hd' : ‖Complex.exp (a-b)-1‖≤2*δ :=
    (Complex.norm_exp_sub_one_le (hd.trans hδ)).trans
      (mul_le_mul_of_nonneg_left hd (by norm_num))
  exact (mul_le_mul hb' hd' (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)

/-- Perturbing the logarithmic curve by a small scalar form changes every
mixed function by an explicit linear factor in the phase perturbation. -/
theorem norm_centeredMixedFunction_sub_le {r D T : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ ℓ' : Fin r → ℂ)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    {H G E δ : ℝ} (hG : 1≤G) (hD : (D:ℝ)≤G)
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G) (ht : t₀+∑ j, t j≤T)
    (hphase : ∀ v∈S, ‖∑ i, (v i:ℂ)*ℓ i‖≤E)
    (hdiff : ∀ v∈S, ‖∑ i, (v i:ℂ)*(ℓ' i-ℓ i)‖≤δ)
    (w : ℂ) (hnear : ‖w‖*δ≤1) :
    ‖centeredMixedFunction ℓ' z γ t₀ t w-centeredMixedFunction ℓ z γ t₀ t w‖≤
      ((D:ℝ)+1)*S.card*Real.exp H*G^T*(max 1 ‖w‖)^D*
        Real.exp (‖w‖*E)*(2*‖w‖*δ) := by
  let q : CoefficientIndex D S → ℂ := fun lm =>
    (z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*w^((lm.1:ℕ)-t₀)*
      (∏ j, (γ j lm.2:ℂ)^(t j))
  have hq (lm : CoefficientIndex D S) :
      ‖q lm‖≤Real.exp H*G^T*(max 1 ‖w‖)^D := by
    have hc := norm_mixed_coefficient_le z γ t₀ t hG hD hz hγ ht lm
    have hp : ‖w‖^((lm.1:ℕ)-t₀)≤(max 1 ‖w‖)^D :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by have := lm.1.2; omega))
    have heq : q lm=
        ((z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*(∏ j, (γ j lm.2:ℂ)^(t j)))*
          w^((lm.1:ℕ)-t₀) := by dsimp [q]; ring
    rw [heq,norm_mul,norm_pow]
    exact mul_le_mul hc hp (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (by linarith : 0≤G) _))
  have hexp (lm : CoefficientIndex D S) :
      ‖Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ' i)-
        Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)‖≤
      2*(‖w‖*δ)*Real.exp (‖w‖*E) := by
    apply norm_exp_sub_le_of_small_difference
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hphase lm.2 lm.2.2) (norm_nonneg _)
    · rw [←mul_sub]
      have heq : (∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ' i)-
          (∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)=
          ∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*(ℓ' i-ℓ i) := by
        simp only [mul_sub,sum_sub_distrib]
      rw [heq,norm_mul]
      exact mul_le_mul_of_nonneg_left (hdiff lm.2 lm.2.2) (norm_nonneg _)
    · exact hnear
  change ‖(∑ lm, q lm*Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ' i))-
      (∑ lm, q lm*Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i))‖≤_
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ lm, ‖q lm*Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ' i)-
        q lm*Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)‖ := norm_sum_le _ _
    _ ≤ ∑ _lm : CoefficientIndex D S,
        (Real.exp H*G^T*(max 1 ‖w‖)^D)*(2*(‖w‖*δ)*Real.exp (‖w‖*E)) := by
      apply sum_le_sum
      intro lm _
      rw [←mul_sub,norm_mul]
      exact mul_le_mul (hq lm) (hexp lm) (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [sum_const,card_univ,card_coefficients,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring

end Laguerre.Slab
