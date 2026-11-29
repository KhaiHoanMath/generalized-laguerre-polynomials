import Laguerre.MultiformAuxiliaryRows
import Laguerre.MultiformExtrapolation
import Laguerre.MultiformTaylorBounds

/-!
# Propagating multiform auxiliary vanishing

Uniform coefficient, logarithm, and derivative bounds are combined with the
signed-grid interpolation theorem. Integer mixed derivatives at rational
orbit points are discrete, so a sufficiently close projected exponential
curve forces vanishing on a larger grid. The theorem states every remaining
numerical inequality explicitly and applies in arbitrary codimension.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset MvPolynomial Work.BW
open scoped Classical

/-- Uniform mixed-derivative growth from coefficient mass and a degree box. -/
def mixedGrowthBound {r : ℕ} (D : Fin (r+1) → ℕ) (A : Fin r → ℝ)
    (W M R : ℝ) (T : ℕ) : ℝ :=
  (max 1 (W*∑ i,(D i : ℝ)))^T * M * (max 1 R)^(D 0) *
    Real.exp (R*∑ i : Fin r,(D i.succ : ℝ)*A i)

/-- The corresponding first-order logarithm perturbation error. -/
def mixedErrorBound {r : ℕ} (D : Fin (r+1) → ℕ) (A : Fin r → ℝ)
    (W M R ε : ℝ) (T : ℕ) : ℝ :=
  (2*R*ε*∑ i : Fin r,(D i.succ : ℝ))*mixedGrowthBound D A W M R T

theorem mixedGrowthBound_nonneg {r : ℕ} (D : Fin (r+1) → ℕ) (A : Fin r → ℝ)
    (W M R : ℝ) (T : ℕ) (hM : 0≤M) : 0≤mixedGrowthBound D A W M R T := by
  unfold mixedGrowthBound
  positivity

theorem mixedGrowthBound_mono_mass_order {r : ℕ} (D : Fin (r+1) → ℕ)
    (A : Fin r → ℝ) (W R : ℝ) {M M' : ℝ} (hM : 0≤M) (hMM' : M≤M')
    {T T' : ℕ} (hT : T≤T') :
    mixedGrowthBound D A W M R T ≤ mixedGrowthBound D A W M' R T' := by
  unfold mixedGrowthBound
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul (pow_le_pow_right₀ (le_max_left _ _) hT) hMM' hM (by positivity)

theorem norm_fAt_applyW_le_uniform {r q : ℕ}
    (w : Fin q → Fin (r+1) → ℂ) (t : Fin q → ℕ)
    (ℓ : Fin r → ℂ) (P : MvPolynomial (Fin (r+1)) ℂ)
    (D : Fin (r+1) → ℕ) (hdeg : ∀ i,P.degreeOf i≤D i)
    (A : Fin r → ℝ) (hℓ : ∀ i,‖ℓ i‖≤A i)
    {W M R : ℝ} (hW : 0≤W) (hw : ∀ k i,‖w k i‖≤W)
    (hM : mvCoefficientMass P≤M) (z : ℂ) (hz : ‖z‖≤R)
    (T : ℕ) (ht : ∑ k,t k≤T) :
    ‖fAt ℓ (applyW w t P) z‖≤mixedGrowthBound D A W M R T := by
  have hR : 0≤R := (norm_nonneg z).trans hz
  have hM0 : 0≤M := (mvCoefficientMass_nonneg P).trans hM
  have hh := norm_fAt_applyW_le w t ℓ P D hdeg hW hw z
  have hpow : (W*∑ i,(D i : ℝ))^(∑ k,t k) ≤
      (max 1 (W*∑ i,(D i : ℝ)))^T :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) ht)
  have hmax : (max 1 ‖z‖)^(D 0)≤(max 1 R)^(D 0) :=
    pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hz) _
  have hsum : (∑ i : Fin r,(D i.succ : ℝ)*‖ℓ i‖)≤
      ∑ i : Fin r,(D i.succ : ℝ)*A i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hℓ i) (Nat.cast_nonneg _))
  have he : Real.exp (‖z‖*∑ i : Fin r,(D i.succ : ℝ)*‖ℓ i‖)≤
      Real.exp (R*∑ i : Fin r,(D i.succ : ℝ)*A i) :=
    Real.exp_le_exp.mpr (mul_le_mul hz hsum (by positivity) hR)
  unfold mixedGrowthBound
  exact hh.trans (mul_le_mul
    (mul_le_mul (mul_le_mul hpow hM (mvCoefficientMass_nonneg P) (by positivity))
      hmax (by positivity) (by positivity)) he (by positivity) (by positivity))

theorem norm_fAt_applyW_sub_le_uniform {r q : ℕ}
    (w : Fin q → Fin (r+1) → ℂ) (t : Fin q → ℕ)
    (ℓ ℓ' : Fin r → ℂ) (P : MvPolynomial (Fin (r+1)) ℂ)
    (D : Fin (r+1) → ℕ) (hdeg : ∀ i,P.degreeOf i≤D i)
    (A : Fin r → ℝ) (hℓ : ∀ i,‖ℓ i‖≤A i)
    {W M R ε : ℝ} (hW : 0≤W) (hw : ∀ k i,‖w k i‖≤W)
    (hM : mvCoefficientMass P≤M) (z : ℂ) (hz : ‖z‖≤R)
    (hε : 0≤ε) (hdiff : ∀ i,‖ℓ' i-ℓ i‖≤ε)
    (hsmall : R*ε*∑ i : Fin r,(D i.succ : ℝ)≤1)
    (T : ℕ) (ht : ∑ k,t k≤T) :
    ‖fAt ℓ' (applyW w t P) z-fAt ℓ (applyW w t P) z‖≤
      mixedErrorBound D A W M R ε T := by
  have hR : 0≤R := (norm_nonneg z).trans hz
  have hM0 : 0≤M := (mvCoefficientMass_nonneg P).trans hM
  have hh := norm_fAt_applyW_sub_fAt_applyW_le w t ℓ ℓ' P D hdeg A hℓ z hz
    hε hdiff hsmall hW hw
  have hpow : (W*∑ i,(D i : ℝ))^(∑ k,t k) ≤
      (max 1 (W*∑ i,(D i : ℝ)))^T :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) ht)
  have hp : (W*∑ i,(D i : ℝ))^(∑ k,t k)*mvCoefficientMass P ≤
      (max 1 (W*∑ i,(D i : ℝ)))^T*M :=
    mul_le_mul hpow hM (mvCoefficientMass_nonneg P) (by positivity)
  unfold mixedErrorBound mixedGrowthBound
  have hb := mul_le_mul_of_nonneg_left hp
    (show 0≤2*R*ε*∑ i : Fin r,(D i.succ : ℝ) by positivity)
  have hb' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (show 0≤(max 1 R)^(D 0) by positivity))
    (Real.exp_pos (R*∑ i : Fin r,(D i.succ : ℝ)*A i)).le
  exact hh.trans (by simpa only [mul_assoc] using hb')

theorem norm_taylor_applyW_le_uniform {r q : ℕ}
    (w : Fin q → Fin (r+1) → ℂ) (t : Fin q → ℕ)
    (ℓ ℓ' : Fin r → ℂ) (P : MvPolynomial (Fin (r+1)) ℂ)
    (D : Fin (r+1) → ℕ) (hdeg : ∀ i,P.degreeOf i≤D i)
    (A : Fin r → ℝ) (hℓ : ∀ i,‖ℓ i‖≤A i)
    {W M R ε : ℝ} (hW : 0≤W) (hw : ∀ k i,‖w k i‖≤W)
    (hM : mvCoefficientMass P≤M) (z : ℂ) (hz : ‖z‖≤R)
    (hε : 0≤ε) (hdiff : ∀ i,‖ℓ' i-ℓ i‖≤ε)
    (hsmall : R*ε*∑ i : Fin r,(D i.succ : ℝ)≤1)
    (T0 T Tp m : ℕ) (ht : ∑ k,t k≤T) (hm : m≤Tp) (hbudget : Tp+T≤T0)
    (hvan : ∀ u : Fin q → ℕ, ∑ k,u k≤T0 → fAt ℓ (applyW w u P) z=0)
    (hspan : (Fin.cons 1 ℓ' : Fin (r+1) → ℂ)∈Submodule.span ℂ (Set.range w)) :
    ‖taylorC (fAt ℓ' (applyW w t P)) m z‖≤
      (max 1 (curveDerivativeWeight ℓ' D))^Tp*mixedErrorBound D A W M R ε T := by
  have hR : 0≤R := (norm_nonneg z).trans hz
  have hM0 : 0≤M := (mvCoefficientMass_nonneg P).trans hM
  have hh := norm_taylorC_fAt_applyW_le_of_mixed_vanishing w t ℓ ℓ' P D hdeg A hℓ z hz
    hε hdiff hsmall hW hw T0 hvan hspan m (by omega)
  have hcpow : curveDerivativeWeight ℓ' D^m≤(max 1 (curveDerivativeWeight ℓ' D))^Tp :=
    (pow_le_pow_left₀ (curveDerivativeWeight_nonneg _ _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hm)
  have hpow : (W*∑ i,(D i : ℝ))^(∑ k,t k) ≤
      (max 1 (W*∑ i,(D i : ℝ)))^T :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) ht)
  have hp := mul_le_mul (mul_le_mul hcpow hpow (by positivity) (by positivity)) hM
    (mvCoefficientMass_nonneg P) (by positivity)
  have hb := mul_le_mul_of_nonneg_left hp
    (show 0≤2*R*ε*∑ i : Fin r,(D i.succ : ℝ) by positivity)
  have hb' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (show 0≤(max 1 R)^(D 0) by positivity))
    (Real.exp_pos (R*∑ i : Fin r,(D i.succ : ℝ)*A i)).le
  unfold mixedErrorBound mixedGrowthBound
  exact hh.trans (by nlinarith only [hb'])

/-- Initial rational mixed vanishing propagates to a larger signed grid
under explicit growth, perturbation, and interpolation inequalities. -/
theorem propagate_integer_auxiliary_vanishing {r q : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (D : Fin (r+1) → ℕ)
    (hdeg : ∀ i,P.degreeOf i≤D i) (w : Fin q → Fin (r+1) → ℤ)
    (a b : Fin r → ℕ) (ha : ∀ i,0<a i) (hb : ∀ i,0<b i)
    (A : Fin r → ℝ) (hA : ∀ i,0≤A i)
    (haA : ∀ i,Real.log (a i : ℝ)≤A i) (hbA : ∀ i,Real.log (b i : ℝ)≤A i)
    (ℓ' : Fin r → ℂ) {W M ε : ℝ} (hW : 0≤W)
    (hw : ∀ k i,|(w k i : ℝ)|≤W)
    (hM : mvCoefficientMass (MvPolynomial.map (Int.castRingHom ℂ) P)≤M)
    (hε : 0≤ε) (hdiff : ∀ i,‖ℓ' i-(orbitLog a b i : ℂ)‖≤ε)
    (hspan : (Fin.cons 1 ℓ' : Fin (r+1) → ℂ)∈
      Submodule.span ℂ (Set.range (fun k i => (w k i : ℂ))))
    (S T0 T Tp : ℕ) (hS : 1≤S) (hbudget : Tp+T≤T0)
    (hvan : ∀ s : ℤ,|s|≤S → ∀ t : Fin q → ℕ,∑ k,t k≤T0 →
      MvPolynomial.eval (rationalOrbitPoint a b s)
        (applyW (fun k i => (w k i : ℂ)) t (MvPolynomial.map (Int.castRingHom ℂ) P))=0)
    (L U V G : ℝ) (hSL : (S : ℝ)+1≤L)
    (hsmall : 2*L*ε*∑ i : Fin r,(D i.succ : ℝ)≤1)
    (hG : 2*L*∑ i : Fin r,(D i.succ : ℝ)*A i≤G)
    (hUb : mixedGrowthBound D (fun i => A i+ε) W M (2*L) T≤Real.exp U)
    (hVb : (max 1 (curveDerivativeWeight ℓ' D))^Tp*
      mixedErrorBound D A W M S ε T≤Real.exp V)
    (hclose : mixedErrorBound D A W M L ε T≤Real.exp (-G)/2)
    (houter : U+G+3*Real.log 2<(Tp+1 : ℝ)*(2*S+1)*Real.log 2)
    (hinner : Real.log ((2*S+1 : ℝ)*(Tp+1))+V+G+Real.log 2+
      4*(Tp+1 : ℝ)*L < -Real.log 2) :
    ∀ s : ℤ,|(s : ℝ)|≤L → ∀ t : Fin q → ℕ,∑ k,t k≤T →
      MvPolynomial.eval (rationalOrbitPoint a b s)
        (applyW (fun k i => (w k i : ℂ)) t (MvPolynomial.map (Int.castRingHom ℂ) P))=0 := by
  let PC := MvPolynomial.map (Int.castRingHom ℂ) P
  let wC : Fin q → Fin (r+1) → ℂ := fun k i => (w k i : ℂ)
  let ℓ : Fin r → ℂ := fun i => (orbitLog a b i : ℂ)
  have hdegC (i : Fin (r+1)) : PC.degreeOf i≤D i := by
    rw [degreeOf_map_intCast_complex]
    exact hdeg i
  have hwC (k i) : ‖wC k i‖≤W := by simpa only [wC,Complex.norm_intCast] using hw k i
  have hℓ (i) : ‖ℓ i‖≤A i := norm_orbitLog_le a b ha hb A haA hbA i
  have hℓ' (i) : ‖ℓ' i‖≤A i+ε := by
    calc
      _ = ‖(ℓ' i-ℓ i)+ℓ i‖ := by rw [sub_add_cancel]
      _ ≤ ‖ℓ' i-ℓ i‖+‖ℓ i‖ := norm_add_le _ _
      _ ≤ ε+A i := add_le_add (hdiff i) (hℓ i)
      _ = _ := by ring
  have hL : 0<L := by have : (0 : ℝ)≤S := Nat.cast_nonneg S; linarith
  have hsmallR (R : ℝ) (hR : R≤2*L) : R*ε*∑ i : Fin r,(D i.succ : ℝ)≤1 := by
    apply le_trans _ hsmall
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR hε) (by positivity)
  intro s hs t ht
  by_cases hs0 : |s|≤S
  · exact hvan s hs0 t (by omega)
  have hsS : (S : ℝ)< |(s : ℝ)| := by
    have hh : (S : ℤ)< |s| := lt_of_not_ge hs0
    exact_mod_cast hh
  let f : ℂ → ℂ := fAt ℓ' (applyW wC t PC)
  let g : ℂ := MvPolynomial.eval (rationalOrbitPoint a b s) (applyW wC t PC)
  have hfg : fAt ℓ (applyW wC t PC) (s : ℂ)=g := by
    unfold fAt
    rw [ptC_orbitLog a b ha hb s]
  have hgap : g≠0 → Real.exp (-G)≤‖g‖ := by
    intro hne
    have hg := norm_applyW_rationalOrbit_ge_exp_of_log_le w t P D hdeg a b ha hb s A haA hbA hne
    apply le_trans _ hg
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have heabs : (s.natAbs : ℝ)=|(s : ℝ)| := by
      simpa only [Int.cast_natCast,Int.cast_abs] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs s)
    rw [heabs]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ)≤2))
      (show 0≤∑ i : Fin r,(D i.succ : ℝ)*A i from
        Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hA i)))
    exact hh.trans hG
  have hclose' : ‖f s-g‖≤Real.exp (-G)/2 := by
    have hh := norm_fAt_applyW_sub_le_uniform wC t ℓ ℓ' PC D hdegC A hℓ hW hwC hM
      (s : ℂ) (by simpa only [Complex.norm_intCast] using hs) hε hdiff
      (hsmallR L (by linarith)) T ht
    rw [hfg] at hh
    exact hh.trans hclose
  have hU' (z : ℂ) (hz : ‖z‖=2*L) : ‖f z‖≤Real.exp U :=
    (norm_fAt_applyW_le_uniform wC t ℓ' PC D hdegC (fun i => A i+ε) hℓ'
      hW hwC hM z hz.le T ht).trans hUb
  have hV' (l : ℤ) (hl : |l|≤S) (m : ℕ) (hm : m≤Tp) :
      ‖taylorC f m l‖≤Real.exp V := by
    have hvl (u : Fin q → ℕ) (hu : ∑ k,u k≤T0) : fAt ℓ (applyW wC u PC) (l : ℂ)=0 := by
      unfold fAt
      rw [ptC_orbitLog a b ha hb l]
      exact hvan l hl u hu
    have hlR : ‖(l : ℂ)‖≤(S : ℝ) := by
      rw [Complex.norm_intCast]
      exact_mod_cast hl
    exact (norm_taylor_applyW_le_uniform wC t ℓ ℓ' PC D hdegC A hℓ hW hwC hM
      (l : ℂ) hlR hε hdiff (hsmallR S (by linarith)) T0 T Tp m ht hm hbudget hvl hspan).trans hVb
  exact integer_grid_discrete_zero f (Work.BW.differentiable_fAt _ _) S Tp hS L hSL s hs hsS
    g U V G hgap hclose' hU' hV' houter hinner

end Laguerre.Multiform
