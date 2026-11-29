import Laguerre.MultiformPropagation

/-!
# An explicit error budget for multiform propagation

Coefficient mass, mixed-derivative growth, the rational discreteness gap,
and the signed-grid interpolation losses are collected into one explicit
exponent. An error bounded by its negative exponential satisfies all the
perturbation and inner-contour requirements. The outer-contour inequality
is retained as the single remaining growth-versus-vanishing condition.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset MvPolynomial Work.BW
open scoped Classical

def propagationDerivativeBound {r : ℕ} (D : Fin (r+1) → ℕ)
    (A : Fin r → ℝ) (W : ℝ) : ℝ :=
  max 1 (max (W*∑ i,(D i : ℝ))
    ((D 0 : ℝ)+∑ i : Fin r,(D i.succ : ℝ)*(A i+1)))

def propagationGrowthExponent {r : ℕ} (D : Fin (r+1) → ℕ)
    (A : Fin r → ℝ) (W Mlog L : ℝ) (T : ℕ) : ℝ :=
  Mlog+(T : ℝ)*Real.log (propagationDerivativeBound D A W)+
    (D 0 : ℝ)*Real.log (2*L)+2*L*∑ i : Fin r,(D i.succ : ℝ)*(A i+1)

def propagationArithmeticExponent {r : ℕ} (D : Fin (r+1) → ℕ)
    (A : Fin r → ℝ) (L : ℝ) : ℝ :=
  2*L*∑ i : Fin r,(D i.succ : ℝ)*A i

def propagationErrorCost {r : ℕ} (D : Fin (r+1) → ℕ)
    (A : Fin r → ℝ) (W Mlog L : ℝ) (S T Tp : ℕ) : ℝ :=
  propagationGrowthExponent D A W Mlog L T+
    propagationArithmeticExponent D A L+
    (Tp : ℝ)*Real.log (propagationDerivativeBound D A W)+
    4*(Tp+1 : ℝ)*L+Real.log ((2*S+1 : ℝ)*(Tp+1))+
    Real.log (8*L*(1+∑ i : Fin r,(D i.succ : ℝ)))+1

def propagationTaylorExponent {r : ℕ} (D : Fin (r+1) → ℕ)
    (A : Fin r → ℝ) (L : ℝ) (S Tp : ℕ) : ℝ :=
  -propagationArithmeticExponent D A L-4*(Tp+1 : ℝ)*L-
    Real.log ((2*S+1 : ℝ)*(Tp+1))-2*Real.log 2-1

theorem propagationDerivativeBound_ge_one {r : ℕ} (D : Fin (r+1) → ℕ)
    (A : Fin r → ℝ) (W : ℝ) : 1≤propagationDerivativeBound D A W :=
  le_max_left _ _

private theorem scalar_propagation_cost_bounds
    (U G C L n Z ε : ℝ) (Tp : ℕ)
    (hU : 0≤U) (hG : 0≤G) (hC : 1≤C) (hL : 1≤L)
    (hn : 0≤n) (hZ : 1≤Z) (hε : 0≤ε)
    (hcost : ε≤Real.exp (-(U+G+(Tp : ℝ)*Real.log C+
      4*(Tp+1 : ℝ)*L+Real.log Z+Real.log (8*L*(1+n))+1))) :
    ε≤1 ∧ 2*L*ε*n≤1 ∧
    2*L*ε*n*Real.exp U≤Real.exp (-G)/2 ∧
    C^Tp*(2*L*ε*n*Real.exp U)≤
      Real.exp (-G-4*(Tp+1 : ℝ)*L-Real.log Z-2*Real.log 2-1) := by
  let F := 8*L*(1+n)
  let K := U+G+(Tp : ℝ)*Real.log C+4*(Tp+1 : ℝ)*L+Real.log Z+Real.log F+1
  have hL0 : 0≤L := zero_le_one.trans hL
  have hF : 1≤F := by dsimp [F]; nlinarith
  have hFpos : 0<F := lt_of_lt_of_le zero_lt_one hF
  have hlogC : 0≤Real.log C := Real.log_nonneg hC
  have hlogZ : 0≤Real.log Z := Real.log_nonneg hZ
  have hlogF : 0≤Real.log F := Real.log_nonneg hF
  have hTp : (0 : ℝ)≤Tp := Nat.cast_nonneg Tp
  have hp : 0≤(Tp : ℝ)*Real.log C := mul_nonneg hTp hlogC
  have hterm : 0≤4*(Tp+1 : ℝ)*L := by positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hKF : Real.log F≤K := by dsimp [K]; linarith
  have hKUG : U+G+Real.log F≤K := by dsimp [K]; linarith
  have hεK : ε≤Real.exp (-K) := hcost
  have hε1 : ε≤1 := hεK.trans (by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hK))
  have hFe : F*ε≤1 := by
    calc
      _ ≤ F*Real.exp (-K) := mul_le_mul_of_nonneg_left hεK hFpos.le
      _ = Real.exp (Real.log F-K) := by rw [Real.exp_sub,Real.exp_log hFpos,Real.exp_neg]; ring
      _ ≤ 1 := by simpa using Real.exp_le_exp.mpr (sub_nonpos.mpr hKF)
  have hFeU : F*ε*Real.exp U≤Real.exp (-G) := by
    calc
      _ ≤ F*Real.exp (-K)*Real.exp U := by gcongr
      _ = Real.exp (Real.log F-K+U) := by
        rw [Real.exp_add,Real.exp_sub,Real.exp_log hFpos,Real.exp_neg]
        ring
      _ ≤ Real.exp (-G) := Real.exp_le_exp.mpr (by linarith)
  have hFquarter : 2*L*n≤F/4 := by dsimp [F]; nlinarith
  have hsmall : 2*L*ε*n≤1 := by
    have hh := mul_le_mul_of_nonneg_right hFquarter hε
    nlinarith
  have hclose : 2*L*ε*n*Real.exp U≤Real.exp (-G)/2 := by
    have hh := mul_le_mul_of_nonneg_right hFquarter (mul_nonneg hε (Real.exp_pos U).le)
    have he := (Real.exp_pos (-G)).le
    nlinarith
  have hCpos : 0<C := lt_of_lt_of_le zero_lt_one hC
  have hCexp : C^Tp=Real.exp ((Tp : ℝ)*Real.log C) := by
    rw [Real.exp_nat_mul,Real.exp_log hCpos]
  have hFeUT : C^Tp*(F*ε*Real.exp U)≤
      Real.exp (-G-4*(Tp+1 : ℝ)*L-Real.log Z-1) := by
    calc
      _ ≤ C^Tp*(F*Real.exp (-K)*Real.exp U) := by gcongr
      _ = Real.exp (-G-4*(Tp+1 : ℝ)*L-Real.log Z-1) := by
        rw [hCexp,←Real.exp_log hFpos]
        simp only [←Real.exp_add]
        congr 1
        dsimp [K]
        ring
  have hfour : Real.exp (2*Real.log 2)=4 := by
    rw [show (2 : ℝ)=((2 : ℕ) : ℝ) from rfl,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    norm_num
  refine ⟨hε1,hsmall,hclose,?_⟩
  have hh := mul_le_mul_of_nonneg_right hFquarter
    (show 0≤C^Tp*ε*Real.exp U by positivity)
  have htarget : Real.exp (-G-4*(Tp+1 : ℝ)*L-Real.log Z-2*Real.log 2-1)=
      Real.exp (-G-4*(Tp+1 : ℝ)*L-Real.log Z-1)/4 := by
    rw [show -G-4*(Tp+1 : ℝ)*L-Real.log Z-2*Real.log 2-1 =
      (-G-4*(Tp+1 : ℝ)*L-Real.log Z-1)-(2*Real.log 2) by ring,
      Real.exp_sub,hfour]
  rw [htarget]
  nlinarith

theorem propagationGrowthExponent_nonneg {r : ℕ} (D : Fin (r+1) → ℕ)
    (A : Fin r → ℝ) (W Mlog L : ℝ) (T : ℕ)
    (hA : ∀ i,0≤A i) (hMlog : 0≤Mlog) (hL : 1≤L) :
    0≤propagationGrowthExponent D A W Mlog L T := by
  have hC := Real.log_nonneg (propagationDerivativeBound_ge_one D A W)
  have hlogL : 0≤Real.log (2*L) := Real.log_nonneg (by linarith)
  have hsum : 0≤∑ i : Fin r,(D i.succ : ℝ)*(A i+1) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [hA i]))
  unfold propagationGrowthExponent
  positivity

theorem mixedGrowthBound_le_propagationGrowthExponent {r : ℕ}
    (D : Fin (r+1) → ℕ) (A A' : Fin r → ℝ) (W M Mlog L R : ℝ) (T : ℕ)
    (hA' : ∀ i,0≤A' i) (hAA' : ∀ i,A' i≤A i+1)
    (hM : 0≤M) (hMlog : M≤Real.exp Mlog) (hL : 1≤L)
    (_hR : 0≤R) (hRL : R≤2*L) :
    mixedGrowthBound D A' W M R T≤
      Real.exp (propagationGrowthExponent D A W Mlog L T) := by
  let C := propagationDerivativeBound D A W
  have hC : 1≤C := propagationDerivativeBound_ge_one D A W
  have hCpos : 0<C := lt_of_lt_of_le zero_lt_one hC
  have hbase : max 1 (W*∑ i,(D i : ℝ))≤C :=
    max_le hC ((le_max_left _ _).trans (le_max_right _ _))
  have hLpos : 0<2*L := by linarith
  have hmax : max 1 R≤2*L := max_le (by linarith) hRL
  have hsum : (∑ i : Fin r,(D i.succ : ℝ)*A' i)≤
      ∑ i : Fin r,(D i.succ : ℝ)*(A i+1) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hAA' i) (Nat.cast_nonneg _))
  have hs0 : 0≤∑ i : Fin r,(D i.succ : ℝ)*A' i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hA' i))
  have hexp : Real.exp (R*∑ i : Fin r,(D i.succ : ℝ)*A' i)≤
      Real.exp (2*L*∑ i : Fin r,(D i.succ : ℝ)*(A i+1)) :=
    Real.exp_le_exp.mpr (mul_le_mul hRL hsum hs0 hLpos.le)
  have hpowC : C^T=Real.exp ((T : ℝ)*Real.log C) := by
    rw [Real.exp_nat_mul,Real.exp_log hCpos]
  have hpowL : (2*L)^(D 0)=Real.exp ((D 0 : ℝ)*Real.log (2*L)) := by
    rw [Real.exp_nat_mul,Real.exp_log hLpos]
  unfold mixedGrowthBound
  calc
    _ ≤ C^T*Real.exp Mlog*(2*L)^(D 0)*
        Real.exp (2*L*∑ i : Fin r,(D i.succ : ℝ)*(A i+1)) := by
      apply mul_le_mul _ hexp (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hmax _) (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _) hMlog hM (by positivity)
    _ = _ := by
      rw [hpowC,hpowL]
      simp only [←Real.exp_add]
      congr 1
      unfold propagationGrowthExponent
      dsimp [C]
      ring

theorem mixedErrorBound_le_propagationGrowthExponent {r : ℕ}
    (D : Fin (r+1) → ℕ) (A : Fin r → ℝ) (W M Mlog L R ε : ℝ) (T : ℕ)
    (hA : ∀ i,0≤A i) (hM : 0≤M) (hMlog : M≤Real.exp Mlog)
    (hL : 1≤L) (hR : 0≤R) (hRL : R≤L) (hε : 0≤ε) :
    mixedErrorBound D A W M R ε T≤
      2*L*ε*(∑ i : Fin r,(D i.succ : ℝ))*
        Real.exp (propagationGrowthExponent D A W Mlog L T) := by
  have hL0 : 0≤L := zero_le_one.trans hL
  have hg := mixedGrowthBound_le_propagationGrowthExponent D A A W M Mlog L R T
    hA (fun i => by linarith) hM hMlog hL hR (by linarith)
  unfold mixedErrorBound
  apply mul_le_mul _ hg (mixedGrowthBound_nonneg D A W M R T hM) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRL (by norm_num : (0 : ℝ)≤2)) hε) (by positivity)

/-- The explicit negative-exponential error bound supplies every inner
and perturbation hypothesis of the propagation theorem. -/
theorem propagation_numerical_bounds {r : ℕ}
    (D : Fin (r+1) → ℕ) (A : Fin r → ℝ) (W M Mlog L ε : ℝ)
    (S T Tp : ℕ) (ℓ' : Fin r → ℂ)
    (hA : ∀ i,0≤A i) (hM : 0≤M) (hMlog : M≤Real.exp Mlog)
    (hMlog0 : 0≤Mlog) (hSL : (S : ℝ)+1≤L) (hε : 0≤ε)
    (hcost : ε≤Real.exp (-propagationErrorCost D A W Mlog L S T Tp))
    (hℓ' : ∀ i,‖ℓ' i‖≤A i+ε) :
    ε≤1 ∧
    2*L*ε*(∑ i : Fin r,(D i.succ : ℝ))≤1 ∧
    mixedGrowthBound D (fun i => A i+ε) W M (2*L) T≤
      Real.exp (propagationGrowthExponent D A W Mlog L T) ∧
    (max 1 (curveDerivativeWeight ℓ' D))^Tp*
      mixedErrorBound D A W M S ε T≤
        Real.exp (propagationTaylorExponent D A L S Tp) ∧
    mixedErrorBound D A W M L ε T≤
      Real.exp (-propagationArithmeticExponent D A L)/2 ∧
    Real.log ((2*S+1 : ℝ)*(Tp+1))+propagationTaylorExponent D A L S Tp+
      propagationArithmeticExponent D A L+Real.log 2+4*(Tp+1 : ℝ)*L < -Real.log 2 := by
  have hS0 : (0 : ℝ)≤S := Nat.cast_nonneg S
  have hL : 1≤L := by linarith
  have hL0 : 0≤L := zero_le_one.trans hL
  have hU := propagationGrowthExponent_nonneg D A W Mlog L T hA hMlog0 hL
  have hG : 0≤propagationArithmeticExponent D A L := by
    unfold propagationArithmeticExponent
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hA i)))
  have hZ : (1 : ℝ)≤(2*S+1 : ℝ)*(Tp+1) := by
    have hTp : (0 : ℝ)≤Tp := Nat.cast_nonneg Tp
    nlinarith
  obtain ⟨hε1,hsmall,hclose,hTaylor⟩ := scalar_propagation_cost_bounds
    (propagationGrowthExponent D A W Mlog L T) (propagationArithmeticExponent D A L)
    (propagationDerivativeBound D A W) L (∑ i : Fin r,(D i.succ : ℝ))
    ((2*S+1 : ℝ)*(Tp+1)) ε Tp hU hG
    (propagationDerivativeBound_ge_one D A W) hL (by positivity) hZ hε hcost
  have hcurve : max 1 (curveDerivativeWeight ℓ' D)≤propagationDerivativeBound D A W := by
    apply max_le (propagationDerivativeBound_ge_one D A W)
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    unfold curveDerivativeWeight
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left ((hℓ' i).trans (by linarith)) (Nat.cast_nonneg _)
  refine ⟨hε1,hsmall,?_,?_,?_,?_⟩
  · exact mixedGrowthBound_le_propagationGrowthExponent D A (fun i => A i+ε)
      W M Mlog L (2*L) T (fun i => add_nonneg (hA i) hε)
      (fun i => by linarith) hM hMlog hL (by positivity) le_rfl
  · apply le_trans _ hTaylor
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hcurve _)
      (mixedErrorBound_le_propagationGrowthExponent D A W M Mlog L S ε T
        hA hM hMlog hL hS0 (by linarith) hε)
      ?_ (pow_nonneg (zero_le_one.trans (propagationDerivativeBound_ge_one D A W)) _)
    unfold mixedErrorBound
    exact mul_nonneg (by positivity) (mixedGrowthBound_nonneg D A W M S T hM)
  · exact (mixedErrorBound_le_propagationGrowthExponent D A W M Mlog L L ε T
      hA hM hMlog hL hL0 le_rfl hε).trans hclose
  · unfold propagationTaylorExponent
    linarith

/-- Propagation with one explicit logarithmic-error cost and one
outer-contour inequality. All other numerical hypotheses of the general
propagation theorem are proved by the budget above. -/
theorem propagate_integer_auxiliary_vanishing_of_cost {r q : ℕ}
    (P : MvPolynomial (Fin (r+1)) ℤ) (D : Fin (r+1) → ℕ)
    (hdeg : ∀ i,P.degreeOf i≤D i) (w : Fin q → Fin (r+1) → ℤ)
    (a b : Fin r → ℕ) (ha : ∀ i,0<a i) (hb : ∀ i,0<b i)
    (A : Fin r → ℝ) (hA : ∀ i,0≤A i)
    (haA : ∀ i,Real.log (a i : ℝ)≤A i) (hbA : ∀ i,Real.log (b i : ℝ)≤A i)
    (ℓ' : Fin r → ℂ) {W Mlog : ℝ} (hW : 0≤W)
    (hw : ∀ k i,|(w k i : ℝ)|≤W) (hMlog : 0≤Mlog)
    (hM : mvCoefficientMass (MvPolynomial.map (Int.castRingHom ℂ) P)≤Real.exp Mlog)
    (hspan : (Fin.cons 1 ℓ' : Fin (r+1) → ℂ)∈
      Submodule.span ℂ (Set.range (fun k i => (w k i : ℂ))))
    (S T0 T Tp : ℕ) (hS : 1≤S) (hbudget : Tp+T≤T0)
    (hvan : ∀ s : ℤ,|s|≤S → ∀ t : Fin q → ℕ,∑ k,t k≤T0 →
      MvPolynomial.eval (rationalOrbitPoint a b s)
        (applyW (fun k i => (w k i : ℂ)) t (MvPolynomial.map (Int.castRingHom ℂ) P))=0)
    (L : ℝ) (hSL : (S : ℝ)+1≤L)
    (hdiff : ∀ i,‖ℓ' i-(orbitLog a b i : ℂ)‖≤
      Real.exp (-propagationErrorCost D A W Mlog L S T Tp))
    (houter : propagationGrowthExponent D A W Mlog L T+
      propagationArithmeticExponent D A L+3*Real.log 2 <
        (Tp+1 : ℝ)*(2*S+1)*Real.log 2) :
    ∀ s : ℤ,|(s : ℝ)|≤L → ∀ t : Fin q → ℕ,∑ k,t k≤T →
      MvPolynomial.eval (rationalOrbitPoint a b s)
        (applyW (fun k i => (w k i : ℂ)) t (MvPolynomial.map (Int.castRingHom ℂ) P))=0 := by
  let ε := Real.exp (-propagationErrorCost D A W Mlog L S T Tp)
  have hε : 0≤ε := (Real.exp_pos _).le
  have hℓ' : ∀ i,‖ℓ' i‖≤A i+ε := by
    intro i
    calc
      _ = ‖(ℓ' i-(orbitLog a b i : ℂ))+(orbitLog a b i : ℂ)‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖ℓ' i-(orbitLog a b i : ℂ)‖+‖(orbitLog a b i : ℂ)‖ := norm_add_le _ _
      _ ≤ ε+A i := add_le_add (hdiff i) (norm_orbitLog_le a b ha hb A haA hbA i)
      _ = _ := by ring
  obtain ⟨_hε1,hsmall,hUb,hVb,hclose,hinner⟩ := propagation_numerical_bounds
    D A W (Real.exp Mlog) Mlog L ε S T Tp ℓ' hA (Real.exp_pos _).le
    le_rfl hMlog hSL hε le_rfl hℓ'
  exact propagate_integer_auxiliary_vanishing P D hdeg w a b ha hb A hA haA hbA ℓ'
    hW hw hM hε hdiff hspan S T0 T Tp hS hbudget hvan L
    (propagationGrowthExponent D A W Mlog L T) (propagationTaylorExponent D A L S Tp)
    (propagationArithmeticExponent D A L) hSL hsmall le_rfl hUb hVb hclose houter hinner

end Laguerre.Multiform
