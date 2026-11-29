import Laguerre.SlabStateAnalysis
import Laguerre.SlabHalfDiscreteness
import Laguerre.SlabAnalyticBudgets
import Laguerre.SlabStageBounds

/-!
# The numerically controlled scalar half-step

The actual multiquadratic gap and the analytic scalar interpolation
theorem are combined here. A sufficiently long integer grid forces
all requested odd half-integer values to vanish.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

set_option maxHeartbeats 800000 in
theorem controlled_half_grid_zero {n T X q : ℕ} (hr : 2≤n+1)
    (p M : Fin (n+1) → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (b : Fin (n+1) → ℤ) (k : Fin (n+1))
    {L0 X0 G E β w Y : ℝ} (hG : 1≤G)
    (P : MvPolynomial (Fin (n+1+1)) ℤ) (a : Fin (n+1+1) →₀ ℕ)
    (hdata : StateAnalysis p M b k L0 X0 G E P a)
    (hT : (T:ℝ)≤10*((n+1:ℝ)+2)*L0)
    (hP : 1≤L0*X0) (hX : 2≤X) (hq : 1≤q) (hw : 0≤w) (hwq : w≤q)
    (hPX : 4*(2:ℝ)^(n+1)*(L0*X0)≤w*X)
    (hqX : (q:ℝ)*X≤12*(2:ℝ)^(n+1)*(L0*X0))
    (hXcap : (X:ℝ)≤8*(2:ℝ)^(n+1)*(L0*X0))
    (hβ : 2≤β) (hlogβlo : 20*(n+1:ℝ)≤Real.log β)
    (hlogβhi : Real.log β≤40*(n+1:ℝ)) (hβE : β*E≤2*w)
    (hweight : (∑ i, (M i:ℝ)*Real.log (p i))≤(n+1:ℝ)*w)
    (hlogA : (q:ℝ)*Real.log (1+∑ i, Real.log (p i))≤2*(L0*X0))
    (hsmall : ‖scalarLogForm b (fun i => (Real.log (p i):ℂ))‖≤
      Real.exp (-(stageErrorBudget (n+1) (L0*X0)+2*L0)))
    (hY : 1≤Y) (hYX : Y≤2*X) (hYw : Y*w≤2*(L0*X0))
    (hzero : ∀ l : ℤ, |l|≤(X:ℤ) → ∀ t₀ : ℕ, ∀ t : Fin n → ℕ,
      t₀+∑ j, t j≤T →
      centeredMixedFunction (fun i => (Real.log (p i):ℂ)) (anchoredCoefficients P a)
        (fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j))) t₀ t l=0)
    (s : ℤ) (hs : Odd s) (hsY : |(s:ℝ)|≤2*Y)
    (t : Fin n → ℕ) (ht : (∑ j, t j)+q≤T) :
    centeredMixedFunction (fun i => (Real.log (p i):ℂ)) (anchoredCoefficients P a)
      (fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j)))
      0 t ((s:ℂ)/2)=0 := by
  let ℓ : Fin (n+1) → ℂ := fun i => (Real.log (p i):ℂ)
  let ℓ' := projectedLogarithms b k ℓ
  let γ : Fin n → (Fin (n+1) → ℤ) → ℤ :=
    fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j))
  let α : Fin n → ℂ := projectionCoefficients b k ℓ
  let A : ℝ := 1+∑ i, Real.log (p i)
  let K : ℝ := 4*(n+1:ℝ)*L0*X0
  let Gap : ℝ := 32*(2:ℝ)^(n+1)*(n+1:ℝ)*(L0*X0)
  let Z := stageErrorBudget (n+1) (L0*X0)
  have hXr : (2:ℝ)≤X := by exact_mod_cast hX
  have hqr : (1:ℝ)≤q := by exact_mod_cast hq
  have hr0 : (0:ℝ)≤(n+1:ℝ) := by positivity
  have hpow : (1:ℝ)≤(2:ℝ)^(n+1) := one_le_pow₀ (by norm_num)
  have hA : 1≤A := by
    have hh : 0≤∑ i, Real.log (p i:ℝ) := sum_nonneg (fun i _ =>
      Real.log_nonneg (by exact_mod_cast (hp i).one_lt.le))
    dsimp [A]
    linarith
  have hK0 : 0≤K := by dsimp [K]; nlinarith [mul_nonneg hr0 (show 0≤L0*X0 by linarith)]
  have hbase := hdata.base_growth T hT
  have hPX' : 2*(L0*X0)≤w*X := by
    have hh := mul_nonneg (sub_nonneg.mpr hpow) (show 0≤L0*X0 by linarith)
    nlinarith
  have hGap : Gap≤8*((n+1:ℕ):ℝ)*X*w := by
    have hh := mul_le_mul_of_nonneg_left hPX (show 0≤8*(n+1:ℝ) by positivity)
    dsimp [Gap]
    push_cast
    nlinarith only [hh]
  have hnum := scalar_stage_numerical_bounds (n+1) hr (L0*X0) X q w K Gap (2*X) β E
    (2*X+1) A hP hXr hqr hw hwq hPX'
    hqX hXcap (by dsimp [K]; push_cast; ring_nf; exact le_rfl) hGap
    (by linarith) (by rfl) hβ
    (by simpa only [Nat.cast_add,Nat.cast_one] using hlogβlo)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hlogβhi) hdata.phase_nonneg hβE
    (by linarith) (by linarith) hlogA
  obtain ⟨houter,hinner,hclose,hnear⟩ := hnum
  have hR : 2*(2*(X:ℝ))≤β*(2*X) := by nlinarith
  have hboundary := pure_projectedGrowth_le_exp (E:=E) hbase hnear
  have hlocal := pure_taylorGrowth_le_exp (E:=E) (Tp:=q) hbase (by linarith : 0≤G)
    (by linarith : (0:ℝ)<X) (Real.exp_nonneg (-Z)) (le_refl (Real.exp (-Z)))
    (show 0≤1+∑ j, ‖α j‖ by positivity) hdata.projection_norm (by linarith : 0<A)
  have hcloseness : mixedGrowth 0 T (anchoredSupport P a).card
      (3*(n+1:ℝ)*L0*X0) G E Y*(2*Y*Real.exp (-Z))≤Real.exp (-Gap)/2 := by
    apply (pure_perturbationGrowth_le_exp hbase (by linarith : 0<Y)
      (Real.exp_nonneg (-Z)) (le_refl (Real.exp (-Z)))).trans
    apply (Real.exp_le_exp.mpr (hclose Y hY hYX)).trans_eq
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have hgap : centeredMixedFunction ℓ (anchoredCoefficients P a) γ 0 t ((s:ℂ)/2)≠0 →
      Real.exp (-Gap)≤‖centeredMixedFunction ℓ (anchoredCoefficients P a) γ 0 t ((s:ℂ)/2)‖ := by
    intro hne
    have hh := norm_centeredMixedFunction_half_lower p M hp hinj hdata.coordinates
      (anchoredCoefficients P a) γ t hG hK0 hdata.coefficients hdata.eigenvalues
      (show (∑ j, t j)≤T by omega) hbase hweight s hne
    apply (Real.exp_le_exp.mpr ?_).trans hh
    have hsabs : (s.natAbs:ℝ)≤2*Y := by
      simpa only [Nat.cast_natAbs,Int.cast_abs] using hsY
    have hb1 := mul_le_mul_of_nonneg_right hsabs hw
    have hb2 := mul_le_mul_of_nonneg_left (show (s.natAbs:ℝ)*w≤4*(L0*X0) by
      nlinarith [hb1,hYw]) hr0
    dsimp [Gap,K]
    nlinarith [mul_le_mul_of_nonneg_left hb2 (show 0≤5*(2:ℝ)^(n+1) by positivity)]
  have hout := real_target_mixed_extrapolate (r:=n+1) (D:=0) (T:=T) (X:=X) (Tp:=q)
    ℓ ℓ' (anchoredCoefficients P a) γ α
    (fun v _ => hdata.span v) hG (by norm_num; linarith) hdata.phase_nonneg
    (Real.exp_nonneg (-Z)) (by omega : 1≤X) hY (by linarith : (X:ℝ)+1≤2*X)
    hYX hR hnear hdata.coefficients hdata.eigenvalues hdata.phase
    (hdata.small_error Z hsmall) hzero hcloseness hboundary hlocal houter hinner
    ((s:ℝ)/2) (by rw [abs_div]; norm_num; linarith)
    (fun l _ => odd_half_integer_separation s hs l) 0 t
    (by convert ht using 1 <;> simp only [zero_add] <;> rfl)
    (by simpa only [Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_ofNat] using hgap)
  convert hout using 1 <;>
    simp only [ℓ,γ,Nat.add_sub_cancel,Complex.ofReal_div,Complex.ofReal_intCast,
      Complex.ofReal_ofNat] <;> rfl

end Laguerre.Slab
