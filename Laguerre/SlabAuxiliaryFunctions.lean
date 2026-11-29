import Laguerre.SlabAuxiliaryPolynomial

/-!
# Analytic realization of logarithmic-slab auxiliary polynomials

The translated integer polynomial represents a centered exponential sum.
Factoring out the translation preserves the small logarithmic phase, so
the centered function grows with the slab width rather than the sum of
the coordinate-degree logarithms. These are exact realization and growth
lemmas; no logarithmic lower bound is assumed or asserted.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

/-- The centered exponential polynomial retains the signed slab exponents. -/
def centeredFunction {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (z : CoefficientIndex D S → ℤ) (w : ℂ) : ℂ :=
  ∑ lm, (z lm:ℂ)*w^(lm.1:ℕ)*
    Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)

theorem differentiable_centeredFunction {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (z : CoefficientIndex D S → ℤ) :
    Differentiable ℂ (centeredFunction ℓ z) := by
  unfold centeredFunction
  fun_prop

/-- The centered auxiliary function has the slab-width growth bound. -/
theorem norm_centeredFunction_le {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (z : CoefficientIndex D S → ℤ) {H E : ℝ}
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hphase : ∀ v∈S, ‖∑ i, (v i:ℂ)*ℓ i‖≤E) (w : ℂ) :
    ‖centeredFunction ℓ z w‖≤
      ((D:ℝ)+1)*S.card*Real.exp H*(max 1 ‖w‖)^D*Real.exp (‖w‖*E) := by
  have hm (lm : CoefficientIndex D S) :
      ‖(z lm:ℂ)*w^(lm.1:ℕ)*
        Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)‖≤
      Real.exp H*(max 1 ‖w‖)^D*Real.exp (‖w‖*E) := by
    have hp : ‖w‖^(lm.1:ℕ)≤(max 1 ‖w‖)^D :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ lm.1.2))
    have he : ‖Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)‖≤
        Real.exp (‖w‖*E) := by
      apply (Complex.norm_exp_le_exp_norm _).trans
      apply Real.exp_le_exp.mpr
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hphase lm.2 lm.2.2) (norm_nonneg _)
    simp only [norm_mul,norm_pow,Complex.norm_intCast]
    exact mul_le_mul
      (mul_le_mul (hz lm) hp (pow_nonneg (norm_nonneg _) _)
        (Real.exp_nonneg _)) he (norm_nonneg _)
        (mul_nonneg (Real.exp_nonneg _)
          (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
  calc
    _ ≤ ∑ lm, ‖(z lm:ℂ)*w^(lm.1:ℕ)*
        Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)‖ := norm_sum_le _ _
    _ ≤ ∑ _lm : CoefficientIndex D S,
        Real.exp H*(max 1 ‖w‖)^D*Real.exp (‖w‖*E) :=
      sum_le_sum (fun lm _ => hm lm)
    _ = _ := by
      simp only [sum_const,card_univ,card_coefficients,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring

/-- Real logarithmic slab bounds are exactly the complex phase norm bounds. -/
theorem norm_real_logarithmic_phase {r : ℕ} (a : Fin r → ℝ)
    (v : Fin r → ℤ) :
    ‖∑ i, (v i:ℂ)*(a i:ℂ)‖=|∑ i, (v i:ℝ)*a i| := by
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
    Real.norm_eq_abs] using
    Complex.norm_real (∑ i, (v i:ℝ)*a i)

/-- On the exponential curve, translating the integer support contributes
one nonvanishing exponential factor and leaves the centered function. -/
theorem fAt_slabPolynomial {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (M : Fin r → ℕ)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (z : CoefficientIndex D S → ℤ) (w : ℂ) :
    Work.BW.fAt ℓ (MvPolynomial.map (Int.castRingHom ℂ) (slabPolynomial M z)) w=
      Complex.exp (w*∑ i, (M i:ℂ)*ℓ i)*centeredFunction ℓ z w := by
  have hcast (lm : CoefficientIndex D S) (i : Fin r) :
      (shiftedExponent M lm i.succ:ℂ)=((lm.2:Fin r → ℤ) i:ℂ)+(M i:ℂ) := by
    rw [shiftedExponent_succ]
    have hnonneg : 0≤(lm.2:Fin r → ℤ) i+(M i:ℤ) := by
      have hh := (abs_le.mp (hS lm.2 lm.2.2 i)).1
      omega
    have hh := Int.toNat_of_nonneg hnonneg
    have hc : (((lm.2:Fin r → ℤ) i+(M i:ℤ)).toNat:ℂ)=
        (((lm.2:Fin r → ℤ) i+(M i:ℤ)):ℂ) := by exact_mod_cast hh
    simpa only [Int.cast_add,Int.cast_natCast] using hc
  have hmono (lm : CoefficientIndex D S) :
      MvPolynomial.eval (Work.BW.ptC ℓ w)
        (MvPolynomial.monomial (shiftedExponent M lm) (z lm:ℂ))=
      Complex.exp (w*∑ i, (M i:ℂ)*ℓ i)*
        ((z lm:ℂ)*w^(lm.1:ℕ)*
          Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)) := by
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succ]
    simp only [Work.BW.ptC,Fin.cons_zero,Fin.cons_succ,shiftedExponent_zero]
    have hp : (∏ i : Fin r, Complex.exp (w*ℓ i)^shiftedExponent M lm i.succ)=
        Complex.exp (w*∑ i, (M i:ℂ)*ℓ i)*
          Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i) := by
      simp_rw [←Complex.exp_nat_mul,hcast]
      rw [←Complex.exp_sum,←Complex.exp_add]
      congr 1
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    rw [hp]
    ring
  rw [map_slabPolynomial]
  simp only [Work.BW.fAt,slabPolynomial,map_sum]
  change (∑ lm, MvPolynomial.eval (Work.BW.ptC ℓ w)
    (MvPolynomial.monomial (shiftedExponent M lm) (z lm:ℂ)))=_
  simp_rw [hmono]
  rw [←mul_sum]
  rfl

theorem fAt_slabPolynomial_eq_zero_iff {r D : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ : Fin r → ℂ) (M : Fin r → ℕ)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (z : CoefficientIndex D S → ℤ) (w : ℂ) :
    Work.BW.fAt ℓ (MvPolynomial.map (Int.castRingHom ℂ) (slabPolynomial M z)) w=0 ↔
      centeredFunction ℓ z w=0 := by
  rw [fAt_slabPolynomial ℓ M hS z w]
  exact mul_eq_zero_iff_left (Complex.exp_ne_zero _)

/-- Integer interpolation nodes turn the exponential Laurent monomial into
the exact rational monomial used by the arithmetic construction. -/
theorem exp_integer_logarithmic_phase {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (v : Fin r → ℤ) (x : ℤ) :
    Complex.exp ((x:ℂ)*∑ i, (v i:ℂ)*(Real.log (p i):ℂ))=
      (rationalMonomial p v x:ℂ) := by
  have heq : (x:ℂ)*(∑ i, (v i:ℂ)*(Real.log (p i):ℂ))=
      ∑ i, ((v i*x:ℤ):ℂ)*(Real.log (p i):ℂ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  rw [heq,Complex.exp_sum]
  simp only [rationalMonomial,Rat.cast_prod,Rat.cast_zpow,Rat.cast_natCast]
  apply prod_congr rfl
  intro i _
  rw [Complex.exp_int_mul]
  congr 1
  rw [←Complex.ofReal_exp,Real.exp_log (by exact_mod_cast hp i : (0:ℝ)<p i)]
  simp only [Complex.ofReal_natCast]

/-- The mixed moment function, retaining the centered logarithmic phase.
It is the explicit ordinary/Euler derivative expression used in the rows. -/
def centeredMixedFunction {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ)
    (t₀ : ℕ) (t : Fin (r-1) → ℕ) (w : ℂ) : ℂ :=
  ∑ lm, (z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*w^((lm.1:ℕ)-t₀)*
    (∏ j, (γ j lm.2:ℂ)^(t j))*
    Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)

theorem centeredMixedFunction_at_integer {r D X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p : Fin r → ℕ) (hp : ∀ i, 0<p i)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ)
    (e : Work.BW.AuxEqnIdx r X T) :
    centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ e.2.1.1 e.2.1.2 e.1=
      ((∑ lm, derivativeRow p γ e lm*(z lm:ℚ)):ℂ) := by
  simp only [centeredMixedFunction]
  apply sum_congr rfl
  intro lm _
  rw [exp_integer_logarithmic_phase p hp]
  simp only [derivativeRow,derivativeMoment,Rat.cast_mul,Rat.cast_intCast,
    Rat.cast_natCast,Rat.cast_pow,Rat.cast_prod,
    Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_prod]
  ring

/-- The kernel equations give exact zeros of every mixed moment function at
every prescribed interpolation node. -/
theorem centeredMixedFunction_eq_zero_of_kernel {r D X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p : Fin r → ℕ) (hp : ∀ i, 0<p i)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ)
    (hker : ∀ e : Work.BW.AuxEqnIdx r X T,
      ∑ lm, derivativeRow p γ e lm*(z lm:ℚ)=0)
    (e : Work.BW.AuxEqnIdx r X T) :
    centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ e.2.1.1 e.2.1.2 e.1=0 := by
  rw [centeredMixedFunction_at_integer p hp z γ e]
  exact_mod_cast hker e

end Laguerre.Slab
