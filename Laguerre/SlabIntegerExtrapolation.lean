import Laguerre.SlabProjectedTaylor
import Laguerre.SlabProjectedCurve
import Laguerre.SlabGridGeometry

/-!
# Scalar extrapolation for a logarithmic slab

The result in this file derives a larger grid of exact rational zeros from
the actual smaller-grid mixed jets. All analytic estimates are calculated
from the slab support, the coefficient bound, and the projected logarithmic
curve. The remaining hypotheses are explicit real inequalities between the
chosen numerical parameters.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

/-- The growth bound before taking logarithms. -/
def mixedGrowth (D T N : ℕ) (H G E R : ℝ) : ℝ :=
  ((D:ℝ)+1)*N*Real.exp H*G^T*R^D*Real.exp (R*E)

theorem mixedGrowth_nonneg (D T N : ℕ) (H E : ℝ) {G R : ℝ}
    (hG : 0≤G) (hR : 0≤R) : 0≤mixedGrowth D T N H G E R := by
  unfold mixedGrowth
  positivity

theorem norm_centeredMixedFunction_le_mixedGrowth {r D T : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ : Fin r → ℂ)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    {H G E R : ℝ} (hG : 1≤G) (hD : (D:ℝ)≤G) (hE : 0≤E)
    (hR : 1≤R) (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G) (ht : t₀+∑ j, t j≤T)
    (hphase : ∀ v∈S, ‖∑ i, (v i:ℂ)*ℓ i‖≤E)
    (w : ℂ) (hw : ‖w‖≤R) :
    ‖centeredMixedFunction ℓ z γ t₀ t w‖≤mixedGrowth D T S.card H G E R := by
  apply (norm_centeredMixedFunction_le ℓ z γ t₀ t hG hD hz hγ ht hphase w).trans
  unfold mixedGrowth
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (max_le hR hw) _)
      (by positivity)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw hE)
  · positivity
  · positivity

theorem norm_centeredMixedFunction_sub_le_mixedGrowth {r D T : ℕ}
    {S : Finset (Fin r → ℤ)} (ℓ ℓ' : Fin r → ℂ)
    (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    {H G E R δ : ℝ} (hG : 1≤G) (hD : (D:ℝ)≤G) (hE : 0≤E)
    (hR : 1≤R) (hδ : 0≤δ) (hnear : R*δ≤1)
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G) (ht : t₀+∑ j, t j≤T)
    (hphase : ∀ v∈S, ‖∑ i, (v i:ℂ)*ℓ i‖≤E)
    (hdiff : ∀ v∈S, ‖∑ i, (v i:ℂ)*(ℓ' i-ℓ i)‖≤δ)
    (w : ℂ) (hw : ‖w‖≤R) :
    ‖centeredMixedFunction ℓ' z γ t₀ t w-centeredMixedFunction ℓ z γ t₀ t w‖≤
      mixedGrowth D T S.card H G E R*(2*R*δ) := by
  apply (norm_centeredMixedFunction_sub_le ℓ ℓ' z γ t₀ t hG hD hz hγ ht
    hphase hdiff w ((mul_le_mul_of_nonneg_right hw hδ).trans hnear)).trans
  apply mul_le_mul
  · unfold mixedGrowth
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (max_le hR hw) _) (by positivity)
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw hE)
    · positivity
    · positivity
  · nlinarith
  · positivity
  · exact mixedGrowth_nonneg _ _ _ _ _ (by linarith) (by linarith)

theorem norm_projected_phase_le {r : ℕ} {S : Finset (Fin r → ℤ)}
    (ℓ ℓ' : Fin r → ℂ) {E δ : ℝ}
    (hphase : ∀ v∈S, ‖∑ i, (v i:ℂ)*ℓ i‖≤E)
    (hdiff : ∀ v∈S, ‖∑ i, (v i:ℂ)*(ℓ' i-ℓ i)‖≤δ) :
    ∀ v∈S, ‖∑ i, (v i:ℂ)*ℓ' i‖≤E+δ := by
  intro v hv
  have heq : (∑ i, (v i:ℂ)*ℓ' i)=
      (∑ i, (v i:ℂ)*ℓ i)+(∑ i, (v i:ℂ)*(ℓ' i-ℓ i)) := by
    simp only [mul_sub,sum_sub_distrib]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (hphase v hv) (hdiff v hv))

/-- One genuine integer-grid extrapolation step. The larger-grid value is
rational, and its explicit denominator supplies the discreteness estimate.
The three magnitude hypotheses and the two logarithmic inequalities are
solely numerical conditions on the selected parameters. -/
theorem integer_grid_mixed_extrapolate {r D T X Y Tp : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ) (hp : ∀ i, 0<p i)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (ℓ' : Fin r → ℂ) (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (a : Fin (r-1) → ℂ)
    (hspan : ∀ v∈S, (∑ i, (v i:ℂ)*ℓ' i)=∑ j, a j*(γ j v:ℂ))
    {H G E δ U R Uout V : ℝ}
    (hG : 1≤G) (hD : (D:ℝ)≤G) (hE : 0≤E) (hδ : 0≤δ)
    (hX : 1≤X) (hXY : X+1≤Y) (hR : 2*(Y:ℝ)≤R) (hnear : R*δ≤1)
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G)
    (hphase : ∀ v∈S, ‖∑ i, (v i:ℂ)*(Real.log (p i):ℂ)‖≤E)
    (hdiff : ∀ v∈S,
      ‖∑ i, (v i:ℂ)*(ℓ' i-(Real.log (p i):ℂ))‖≤δ)
    (hU : (∑ i, (M i:ℝ)*Real.log (p i))≤U)
    (hzero : ∀ l : ℤ, |l|≤(X:ℤ) → ∀ t₀ : ℕ,
      ∀ t : Fin (r-1) → ℕ, t₀+∑ j, t j≤T →
      centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ t₀ t l=0)
    (hclose : mixedGrowth D T S.card H G E Y*(2*(Y:ℝ)*δ)≤
      Real.exp (-((Y:ℝ)*U))/2)
    (hboundary : mixedGrowth D T S.card H G (E+δ) R≤Real.exp Uout)
    (hlocal : (1+∑ j, ‖a j‖)^Tp*
      (mixedGrowth D T S.card H G E X*(2*(X:ℝ)*δ))≤Real.exp V)
    (houter : Uout+(Y:ℝ)*U+3*Real.log 2 <
      (Tp+1 : ℝ)*(2*X+1)*Real.log (R/Y))
    (hinner : Real.log ((2*X+1 : ℝ)*(Tp+1))+V+(Y:ℝ)*U+Real.log 2+
      4*(Tp+1 : ℝ)*Y < -Real.log 2)
    (s : ℤ) (hs : |s|≤(Y:ℤ)) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    (ht : t₀+(∑ j, t j)+Tp≤T) :
    centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ t₀ t s=0 := by
  have ht' : t₀+∑ j, t j≤T := by omega
  by_cases hsX : |s|≤(X:ℤ)
  · exact hzero s hsX t₀ t ht'
  have hXr : (1:ℝ)≤X := by exact_mod_cast hX
  have hYr : (1:ℝ)≤Y := by exact_mod_cast (show 1≤Y by omega)
  have hXYr : (X:ℝ)+1≤Y := by exact_mod_cast hXY
  have hXR : (X:ℝ)≤R := by linarith
  have hYR : (Y:ℝ)≤R := by linarith
  have hsYr : |(s:ℝ)|≤Y := by exact_mod_cast hs
  have hsXr : (X:ℝ) < |(s:ℝ)| := by exact_mod_cast (lt_of_not_ge hsX)
  have hphase' := norm_projected_phase_le (fun i => (Real.log (p i):ℂ)) ℓ'
    hphase hdiff
  let K : ℝ := mixedGrowth D T S.card H G E X*(2*(X:ℝ)*δ)
  have hK : 0≤K := by
    apply mul_nonneg
    · exact mixedGrowth_nonneg _ _ _ _ _ (by linarith) (Nat.cast_nonneg _)
    · positivity
  have hA : 1≤1+∑ j, ‖a j‖ := by
    have : 0≤∑ j, ‖a j‖ := sum_nonneg (fun j _ => norm_nonneg _)
    linarith
  apply Laguerre.Multiform.integer_grid_discrete_zero_radius
    (centeredMixedFunction ℓ' z γ t₀ t)
    (differentiable_centeredMixedFunction ℓ' z γ t₀ t)
    X Tp hX Y hXYr R hR s hsYr hsXr
    (centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ t₀ t s)
    Uout V ((Y:ℝ)*U)
  · intro hne
    let e : Work.BW.AuxEqnIdx r Y T :=
      (⟨s,mem_Icc.mpr (abs_le.mp hs)⟩,⟨(t₀,t),ht'⟩)
    exact norm_centeredMixedFunction_at_integer_lower p M hp hS γ z e hU hne
  · apply (norm_centeredMixedFunction_sub_le_mixedGrowth
      (fun i => (Real.log (p i):ℂ)) ℓ' z γ t₀ t hG hD hE hYr hδ
      ((mul_le_mul_of_nonneg_right hYR hδ).trans hnear)
      hz hγ ht' hphase hdiff s (by simpa only [Complex.norm_intCast] using hsYr)).trans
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
        (fun i => (Real.log (p i):ℂ)) ℓ' z γ s₀ u hG hD hE hXr hδ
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
  · exact hinner

theorem odd_grid_mixed_extrapolate {r D T X Y Tp : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ) (hp : ∀ i, 0<p i)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (ℓ' : Fin r → ℂ) (z : CoefficientIndex D S → ℤ)
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) (a : Fin (r-1) → ℂ)
    (hspan : ∀ v∈S, (∑ i, (v i:ℂ)*ℓ' i)=∑ j, a j*(γ j v:ℂ))
    {H G E δ U R Uout V : ℝ}
    (hG : 1≤G) (hD : (D:ℝ)≤G) (hE : 0≤E) (hδ : 0≤δ)
    (hX : 2≤X) (hXeven : Even X) (hXY : X+1≤Y) (hR : 2*(Y:ℝ)≤R) (hnear : R*δ≤1)
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G)
    (hphase : ∀ v∈S, ‖∑ i, (v i:ℂ)*(Real.log (p i):ℂ)‖≤E)
    (hdiff : ∀ v∈S,
      ‖∑ i, (v i:ℂ)*(ℓ' i-(Real.log (p i):ℂ))‖≤δ)
    (hU : (∑ i, (M i:ℝ)*Real.log (p i))≤U)
    (hzero : ∀ l : ℤ, Odd l → |l|≤(X:ℤ) → ∀ t₀ : ℕ,
      ∀ t : Fin (r-1) → ℕ, t₀+∑ j, t j≤T →
      centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ t₀ t l=0)
    (hclose : mixedGrowth D T S.card H G E Y*(2*(Y:ℝ)*δ)≤
      Real.exp (-((Y:ℝ)*U))/2)
    (hboundary : mixedGrowth D T S.card H G (E+δ) R≤Real.exp Uout)
    (hlocal : (1+∑ j, ‖a j‖)^Tp*
      (mixedGrowth D T S.card H G E X*(2*(X:ℝ)*δ))≤Real.exp V)
    (houter : Uout+(Y:ℝ)*U+3*Real.log 2 <
      (Tp+1 : ℝ)*(X)*Real.log (R/Y))
    (hinner : Real.log ((X : ℝ)*(Tp+1))+V+(Y:ℝ)*U+Real.log 2+
      4*(Tp+1 : ℝ)*Y < -Real.log 2)
    (s : ℤ) (hs : |s|≤(Y:ℤ)) (t₀ : ℕ) (t : Fin (r-1) → ℕ)
    (ht : t₀+(∑ j, t j)+Tp≤T) :
    centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ t₀ t s=0 := by
  have ht' : t₀+∑ j, t j≤T := by omega
  by_cases hsX : Odd s ∧ |s|≤(X:ℤ)
  · exact hzero s hsX.1 hsX.2 t₀ t ht'
  have hXr : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hYr : (1:ℝ)≤Y := by exact_mod_cast (show 1≤Y by omega)
  have hXYr : (X:ℝ)+1≤Y := by exact_mod_cast hXY
  have hXR : (X:ℝ)≤R := by linarith
  have hYR : (Y:ℝ)≤R := by linarith
  have hsYr : |(s:ℝ)|≤Y := by exact_mod_cast hs
  have hphase' := norm_projected_phase_le (fun i => (Real.log (p i):ℂ)) ℓ'
    hphase hdiff
  let K : ℝ := mixedGrowth D T S.card H G E X*(2*(X:ℝ)*δ)
  have hK : 0≤K := by
    apply mul_nonneg
    · exact mixedGrowth_nonneg _ _ _ _ _ (by linarith) (Nat.cast_nonneg _)
    · positivity
  have hA : 1≤1+∑ j, ‖a j‖ := by
    have : 0≤∑ j, ‖a j‖ := sum_nonneg (fun j _ => norm_nonneg _)
    linarith
  apply real_target_odd_grid_discrete_zero
    (centeredMixedFunction ℓ' z γ t₀ t)
    (differentiable_centeredMixedFunction ℓ' z γ t₀ t)
    X Tp hX hXeven Y hXYr R hR (s:ℝ) hsYr
    (by
      intro l hlo hl
      apply integer_separation_of_ne
      intro he
      apply hsX
      simpa only [he] using And.intro hlo hl)
    (centeredMixedFunction (fun i => (Real.log (p i):ℂ)) z γ t₀ t s)
    Uout V ((Y:ℝ)*U)
  · intro hne
    let e : Work.BW.AuxEqnIdx r Y T :=
      (⟨s,mem_Icc.mpr (abs_le.mp hs)⟩,⟨(t₀,t),ht'⟩)
    exact norm_centeredMixedFunction_at_integer_lower p M hp hS γ z e hU hne
  · apply (norm_centeredMixedFunction_sub_le_mixedGrowth
      (fun i => (Real.log (p i):ℂ)) ℓ' z γ t₀ t hG hD hE hYr hδ
      ((mul_le_mul_of_nonneg_right hYR hδ).trans hnear)
      hz hγ ht' hphase hdiff s (by simpa only [Complex.norm_intCast] using hsYr)).trans
    exact hclose
  · intro w hw
    exact (norm_centeredMixedFunction_le_mixedGrowth ℓ' z γ t₀ t hG hD
      (add_nonneg hE hδ) (by linarith) hz hγ ht' hphase' w hw.le).trans hboundary
  · intro l hlo hl m hm
    have hlr : ‖(l:ℂ)‖≤(X:ℝ) := by
      rw [Complex.norm_intCast]
      exact_mod_cast hl
    have hb : ∀ s₀ : ℕ, ∀ u : Fin (r-1) → ℕ, s₀+∑ j, u j≤T →
        ‖centeredMixedFunction ℓ' z γ s₀ u l‖≤K := by
      intro s₀ u hu
      have he := norm_centeredMixedFunction_sub_le_mixedGrowth
        (fun i => (Real.log (p i):ℂ)) ℓ' z γ s₀ u hG hD hE hXr hδ
        ((mul_le_mul_of_nonneg_right hXR hδ).trans hnear)
        hz hγ hu hphase hdiff l hlr
      rw [hzero l hlo hl s₀ u hu,sub_zero] at he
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
  · have hr := log_oddGridRatioBound_le_four_mul hX (by linarith : (X:ℝ)≤Y)
    have hm := mul_le_mul_of_nonneg_left hr (show 0≤(Tp+1:ℝ) by positivity)
    nlinarith only [hinner,hm]

end Laguerre.Slab
