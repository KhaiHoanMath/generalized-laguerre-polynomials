import Laguerre.SlabIntegerExtrapolation

/-!
# Scalar slab extrapolation at a real target

This analytic step allows a target inside the integer grid, provided that it
is separated from the grid by one half. In the dyadic argument the target is
an odd half-integer and its arithmetic separation is supplied by the norm
in the multiquadratic field. The grid, growth, and Taylor estimates here are
proved from the actual slab data.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

theorem real_target_mixed_extrapolate {r D T X Tp : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ ℓ' : Fin r → ℂ)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (a : Fin (r-1) → ℂ)
    (hspan : ∀ v∈S, (∑ i, (v i:ℂ)*ℓ' i)=∑ j, a j*(γ j v:ℂ))
    {H G E δ R L Y Uout V Gap : ℝ}
    (hG : 1≤G) (hD : (D:ℝ)≤G) (hE : 0≤E) (hδ : 0≤δ)
    (hX : 1≤X) (hY : 1≤Y) (hXL : (X:ℝ)+1≤L) (hYL : Y≤L)
    (hR : 2*L≤R) (hnear : R*δ≤1)
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G)
    (hphase : ∀ v∈S, ‖∑ i, (v i:ℂ)*ℓ i‖≤E)
    (hdiff : ∀ v∈S, ‖∑ i, (v i:ℂ)*(ℓ' i-ℓ i)‖≤δ)
    (hzero : ∀ l : ℤ, |l|≤(X:ℤ) → ∀ t₀ : ℕ,
      ∀ t : Fin (r-1) → ℕ, t₀+∑ j, t j≤T →
      centeredMixedFunction ℓ z γ t₀ t l=0)
    (hclose : mixedGrowth D T S.card H G E Y*(2*Y*δ)≤Real.exp (-Gap)/2)
    (hboundary : mixedGrowth D T S.card H G (E+δ) R≤Real.exp Uout)
    (hlocal : (1+∑ j, ‖a j‖)^Tp*
      (mixedGrowth D T S.card H G E X*(2*(X:ℝ)*δ))≤Real.exp V)
    (houter : Uout+Gap+3*Real.log 2 <
      (Tp+1 : ℝ)*(2*X+1)*Real.log (R/L))
    (hinner : Real.log ((2*X+1 : ℝ)*(Tp+1))+V+Gap+Real.log 2+
      4*(Tp+1 : ℝ)*L < -Real.log 2)
    (x : ℝ) (hx : |x|≤Y)
    (hsep : ∀ l : ℤ, |l|≤(X:ℤ) → (1/2:ℝ)≤|x-l|)
    (t₀ : ℕ) (t : Fin (r-1) → ℕ) (ht : t₀+(∑ j, t j)+Tp≤T)
    (hgap : centeredMixedFunction ℓ z γ t₀ t x≠0 →
      Real.exp (-Gap)≤‖centeredMixedFunction ℓ z γ t₀ t x‖) :
    centeredMixedFunction ℓ z γ t₀ t x=0 := by
  have ht' : t₀+∑ j, t j≤T := by omega
  have hXr : (1:ℝ)≤X := by exact_mod_cast hX
  have hXR : (X:ℝ)≤R := by linarith
  have hYR : Y≤R := by linarith
  have hphase' := norm_projected_phase_le ℓ ℓ' hphase hdiff
  let K : ℝ := mixedGrowth D T S.card H G E X*(2*(X:ℝ)*δ)
  have hK : 0≤K := by
    apply mul_nonneg
    · exact mixedGrowth_nonneg _ _ _ _ _ (by linarith) (Nat.cast_nonneg _)
    · positivity
  have hA : 1≤1+∑ j, ‖a j‖ := by
    have : 0≤∑ j, ‖a j‖ := sum_nonneg (fun j _ => norm_nonneg _)
    linarith
  apply real_target_grid_discrete_zero
    (centeredMixedFunction ℓ' z γ t₀ t)
    (differentiable_centeredMixedFunction ℓ' z γ t₀ t)
    X Tp hX L hXL R hR x (hx.trans hYL) hsep
    (centeredMixedFunction ℓ z γ t₀ t x) Uout V Gap hgap
  · apply (norm_centeredMixedFunction_sub_le_mixedGrowth
      ℓ ℓ' z γ t₀ t hG hD hE hY hδ
      ((mul_le_mul_of_nonneg_right hYR hδ).trans hnear)
      hz hγ ht' hphase hdiff x (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx)).trans
    exact hclose
  · intro w hw
    exact (norm_centeredMixedFunction_le_mixedGrowth ℓ' z γ t₀ t hG hD
      (add_nonneg hE hδ) (by linarith) hz hγ ht' hphase' w hw.le).trans hboundary
  · intro l hl m hm
    have hlr : ‖(l:ℂ)‖≤(X:ℝ) := by
      rw [Complex.norm_intCast]
      exact_mod_cast hl
    have hb : ∀ s₀ : ℕ, ∀ u : Fin (r-1) → ℕ, s₀+∑ j, u j≤T →
        ‖centeredMixedFunction ℓ' z γ s₀ u l‖≤K := by
      intro s₀ u hu
      have he := norm_centeredMixedFunction_sub_le_mixedGrowth
        ℓ ℓ' z γ s₀ u hG hD hE hXr hδ
        ((mul_le_mul_of_nonneg_right hXR hδ).trans hnear)
        hz hγ hu hphase hdiff l hlr
      rw [hzero l hl s₀ u hu,sub_zero] at he
      exact he
    have hc := norm_taylorC_centeredMixedFunction_le ℓ' z γ a hspan l hK hb
      m t₀ t (by omega)
    have hfact : (1:ℝ)≤m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hpow := pow_le_pow_right₀ hA hm
    calc
      _ ≤ (1+∑ j, ‖a j‖)^m*K/(m.factorial:ℝ) := hc
      _ ≤ (1+∑ j, ‖a j‖)^m*K := div_le_self (by positivity) hfact
      _ ≤ (1+∑ j, ‖a j‖)^Tp*K := mul_le_mul_of_nonneg_right hpow hK
      _ ≤ Real.exp V := hlocal
  · exact houter
  · have hr := Laguerre.Multiform.log_gridRatioBound_le_four_mul hX
      (by linarith : (X:ℝ)≤L)
    have hm := mul_le_mul_of_nonneg_left hr (show 0≤(Tp+1:ℝ) by positivity)
    nlinarith only [hinner,hm]

end Laguerre.Slab
