import Laguerre.SlabScalarExtrapolation

/-!
# Taylor bounds along a projected logarithmic curve

When the logarithmic direction lies in the span of the prescribed invariant
directions, ordinary differentiation of the centered auxiliary function is
an exact linear combination of its next mixed derivatives. This supplies
Taylor bounds for the scalar interpolation step without a rectangular
multi-index count or an unproved analytic estimate.
-/

noncomputable section
namespace Laguerre.Slab
open Finset
open scoped Classical

theorem prod_pow_update_succ {J : Type*} [Fintype J] [DecidableEq J]
    (a : J → ℂ) (t : J → ℕ) (j : J) :
    (∏ i, a i^(Function.update t j (t j+1) i))=a j*∏ i, a i^(t i) := by
  have hp (i : J) : a i^(Function.update t j (t j+1) i)=
      a i^(t i)*(if i=j then a j else 1) := by
    by_cases hi : i=j
    · subst i
      simp only [Function.update_self,if_true,pow_succ]
    · simp only [Function.update_of_ne hi,hi,if_false,mul_one]
  simp_rw [hp]
  rw [prod_mul_distrib]
  simp only [prod_ite_eq',mem_univ,if_true]
  ring

def mixedTerm {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    (lm : CoefficientIndex D S) (w : ℂ) : ℂ :=
  (z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ)*w^((lm.1:ℕ)-t₀)*
    (∏ j, (γ j lm.2:ℂ)^(t j))*
    Complex.exp (w*∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)

theorem mixedTerm_update {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    (lm : CoefficientIndex D S) (w : ℂ) (j : Fin (r-1)) :
    mixedTerm ℓ z γ t₀ (Function.update t j (t j+1)) lm w=
      (γ j lm.2:ℂ)*mixedTerm ℓ z γ t₀ t lm w := by
  unfold mixedTerm
  rw [prod_pow_update_succ (fun j => (γ j lm.2:ℂ)) t j]
  ring

theorem hasDerivAt_mixedTerm {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ : Fin r → ℂ) (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    (lm : CoefficientIndex D S) (w : ℂ) :
    HasDerivAt (mixedTerm ℓ z γ t₀ t lm)
      (mixedTerm ℓ z γ (t₀+1) t lm w+
        (∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)*mixedTerm ℓ z γ t₀ t lm w) w := by
  have hp := (hasDerivAt_id w).pow ((lm.1:ℕ)-t₀)
  have he := ((hasDerivAt_id w).mul_const
    (∑ i, ((lm.2:Fin r → ℤ) i:ℂ)*ℓ i)).cexp
  have hh := ((hp.const_mul ((z lm:ℂ)*((lm.1:ℕ).descFactorial t₀:ℂ))).mul_const
    (∏ j, (γ j lm.2:ℂ)^(t j))).mul he
  apply hh.congr_deriv
  have hsub : (lm.1:ℕ)-(t₀+1)=(lm.1:ℕ)-t₀-1 := by omega
  simp only [mixedTerm,Nat.descFactorial_succ,Nat.cast_mul,hsub,one_mul,
    id_eq,Pi.pow_apply]
  ring

/-- Exact derivative recurrence on a logarithmic direction in the span of
the Euler directions. -/
theorem hasDerivAt_centeredMixedFunction_of_phase_span {r D : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ : Fin r → ℂ)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (a : Fin (r-1) → ℂ)
    (hspan : ∀ v∈S, (∑ i, (v i:ℂ)*ℓ i)=∑ j, a j*(γ j v:ℂ))
    (t₀ : ℕ) (t : Fin (r-1) → ℕ) (w : ℂ) :
    HasDerivAt (centeredMixedFunction ℓ z γ t₀ t)
      (centeredMixedFunction ℓ z γ (t₀+1) t w+
        ∑ j, a j*centeredMixedFunction ℓ z γ t₀
          (Function.update t j (t j+1)) w) w := by
  have ht (lm : CoefficientIndex D S) :
      HasDerivAt (mixedTerm ℓ z γ t₀ t lm)
        (mixedTerm ℓ z γ (t₀+1) t lm w+
          ∑ j, a j*mixedTerm ℓ z γ t₀ (Function.update t j (t j+1)) lm w) w := by
    apply (hasDerivAt_mixedTerm ℓ z γ t₀ t lm w).congr_deriv
    rw [hspan lm.2 lm.2.2,sum_mul]
    simp only [mixedTerm_update]
    congr 1
    exact sum_congr rfl (fun j _ => by ring)
  have hh := HasDerivAt.sum (u:=univ) (fun lm _ => ht lm)
  have hfun : (∑ lm, mixedTerm ℓ z γ t₀ t lm)=centeredMixedFunction ℓ z γ t₀ t := by
    funext v
    simp only [Finset.sum_apply,centeredMixedFunction,mixedTerm]
  rw [hfun] at hh
  apply hh.congr_deriv
  rw [sum_add_distrib]
  change (∑ lm, mixedTerm ℓ z γ (t₀+1) t lm w)+
    (∑ lm, ∑ j, a j*mixedTerm ℓ z γ t₀ (Function.update t j (t j+1)) lm w)=_
  rw [sum_comm]
  simp only [←mul_sum]
  rfl

theorem deriv_centeredMixedFunction_of_phase_span {r D : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ : Fin r → ℂ)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (a : Fin (r-1) → ℂ)
    (hspan : ∀ v∈S, (∑ i, (v i:ℂ)*ℓ i)=∑ j, a j*(γ j v:ℂ))
    (t₀ : ℕ) (t : Fin (r-1) → ℕ) :
    deriv (centeredMixedFunction ℓ z γ t₀ t)=
      fun w => centeredMixedFunction ℓ z γ (t₀+1) t w+
        ∑ j, a j*centeredMixedFunction ℓ z γ t₀
          (Function.update t j (t j+1)) w := by
  funext w
  exact (hasDerivAt_centeredMixedFunction_of_phase_span ℓ z γ a hspan t₀ t w).deriv

theorem sum_update_succ {J : Type*} [Fintype J] [DecidableEq J]
    (t : J → ℕ) (j : J) :
    (∑ i, Function.update t j (t j+1) i)=(∑ i, t i)+1 := by
  have hp (i : J) : Function.update t j (t j+1) i=t i+(if i=j then 1 else 0) := by
    by_cases hi : i=j
    · subst i
      simp
    · simp [hi]
  simp_rw [hp]
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true]

/-- Iterating the exact recurrence costs only the corresponding sum of
direction norms. The multiplicity condition is total order throughout. -/
theorem norm_iteratedDeriv_centeredMixedFunction_le {r D T : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ : Fin r → ℂ)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (a : Fin (r-1) → ℂ)
    (hspan : ∀ v∈S, (∑ i, (v i:ℂ)*ℓ i)=∑ j, a j*(γ j v:ℂ))
    (w : ℂ) {K : ℝ} (hK : 0≤K)
    (hbound : ∀ s₀ : ℕ, ∀ s : Fin (r-1) → ℕ, s₀+∑ j, s j≤T →
      ‖centeredMixedFunction ℓ z γ s₀ s w‖≤K)
    (m t₀ : ℕ) (t : Fin (r-1) → ℕ) (ht : t₀+(∑ j, t j)+m≤T) :
    ‖iteratedDeriv m (centeredMixedFunction ℓ z γ t₀ t) w‖≤
      (1+∑ j, ‖a j‖)^m*K := by
  induction m generalizing t₀ t with
  | zero =>
      simpa only [iteratedDeriv_zero,pow_zero,one_mul] using hbound t₀ t (by omega)
  | succ m ih =>
      have hd0 : ContDiffAt ℂ m (centeredMixedFunction ℓ z γ (t₀+1) t) w :=
        (differentiable_centeredMixedFunction ℓ z γ (t₀+1) t).contDiff.contDiffAt
      have hdj (j : Fin (r-1)) :
          ContDiffAt ℂ m (fun x => a j*centeredMixedFunction ℓ z γ t₀
            (Function.update t j (t j+1)) x) w := by
        exact ((differentiable_centeredMixedFunction ℓ z γ t₀
          (Function.update t j (t j+1))).const_mul (a j)).contDiff.contDiffAt
      have hds : ContDiffAt ℂ m (fun x => ∑ j, a j*centeredMixedFunction ℓ z γ t₀
          (Function.update t j (t j+1)) x) w := by
        apply ContDiffAt.sum
        intro j _
        exact hdj j
      rw [iteratedDeriv_succ',deriv_centeredMixedFunction_of_phase_span ℓ z γ a hspan,
        iteratedDeriv_fun_add hd0 hds,iteratedDeriv_fun_sum (fun j _ => hdj j)]
      simp_rw [iteratedDeriv_const_mul_field]
      have h0 := ih (t₀+1) t (by omega)
      have hj (j : Fin (r-1)) := ih t₀ (Function.update t j (t j+1)) (by
        rw [sum_update_succ]
        omega)
      calc
        _ ≤ ‖iteratedDeriv m (centeredMixedFunction ℓ z γ (t₀+1) t) w‖+
            ‖∑ j, a j*iteratedDeriv m
              (centeredMixedFunction ℓ z γ t₀ (Function.update t j (t j+1))) w‖ :=
          norm_add_le _ _
        _ ≤ ‖iteratedDeriv m (centeredMixedFunction ℓ z γ (t₀+1) t) w‖+
            ∑ j, ‖a j‖ * ‖iteratedDeriv m
              (centeredMixedFunction ℓ z γ t₀ (Function.update t j (t j+1))) w‖ := by
          apply add_le_add_right
          simpa only [norm_mul] using norm_sum_le univ
            (fun j => a j*iteratedDeriv m
              (centeredMixedFunction ℓ z γ t₀ (Function.update t j (t j+1))) w)
        _ ≤ (1+∑ j, ‖a j‖)^m*K+∑ j, ‖a j‖*((1+∑ j, ‖a j‖)^m*K) :=
          add_le_add h0 (sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (hj j) (norm_nonneg _)))
        _ = _ := by rw [←sum_mul,pow_succ]; ring

/-- The Taylor coefficient bound retains the factorial denominator exactly. -/
theorem norm_taylorC_centeredMixedFunction_le {r D T : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ : Fin r → ℂ)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (a : Fin (r-1) → ℂ)
    (hspan : ∀ v∈S, (∑ i, (v i:ℂ)*ℓ i)=∑ j, a j*(γ j v:ℂ))
    (w : ℂ) {K : ℝ} (hK : 0≤K)
    (hbound : ∀ s₀ : ℕ, ∀ s : Fin (r-1) → ℕ, s₀+∑ j, s j≤T →
      ‖centeredMixedFunction ℓ z γ s₀ s w‖≤K)
    (m t₀ : ℕ) (t : Fin (r-1) → ℕ) (ht : t₀+(∑ j, t j)+m≤T) :
    ‖Work.BW.taylorC (centeredMixedFunction ℓ z γ t₀ t) m w‖≤
      ((1+∑ j, ‖a j‖)^m*K)/(m.factorial:ℝ) := by
  rw [Work.BW.taylorC,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    (norm_iteratedDeriv_centeredMixedFunction_le ℓ z γ a hspan w hK hbound m t₀ t ht)
    (Nat.cast_nonneg _)

end Laguerre.Slab
