import Laguerre.SlabStateAnalysis
import Laguerre.SlabAnalyticBudgets
import Laguerre.SlabStageBounds

/-!
# Numerically controlled integer and odd-grid propagation

The anchored state estimates and the scalar stage budget discharge all
analytic magnitude conditions. Each step doubles the integer radius
and spends exactly the specified Taylor order.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

/-- A scalar stage carries integer zeros to the doubled integer grid. -/
theorem controlled_integer_grid_zero {n T X q : ℕ} (hr : 2≤n+1)
    (p M : Fin (n+1) → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (b : Fin (n+1) → ℤ) (k : Fin (n+1))
    {L0 X0 G E β w : ℝ} (hG : 1≤G)
    (P : MvPolynomial (Fin (n+1+1)) ℤ) (a : Fin (n+1+1) →₀ ℕ)
    (hdata : StateAnalysis p M b k L0 X0 G E P a)
    (hT : (T:ℝ)≤10*((n+1:ℝ)+2)*L0)
    (hP : 1≤L0*X0) (hX : 2≤X) (hq : 1≤q) (hw : 0≤w) (hwq : w≤q)
    (hPX : 2*(L0*X0)≤w*X)
    (hqX : (q:ℝ)*X≤12*(2:ℝ)^(n+1)*(L0*X0))
    (hXcap : (X:ℝ)≤8*(2:ℝ)^(n+1)*(L0*X0))
    (hβ : 2≤β) (hlogβlo : 20*(n+1:ℝ)≤Real.log β)
    (hlogβhi : Real.log β≤40*(n+1:ℝ)) (hβE : β*E≤2*w)
    (hweight : (∑ i, (M i:ℝ)*Real.log (p i))≤(n+1:ℝ)*w)
    (hlogA : (q:ℝ)*Real.log (1+∑ i, Real.log (p i))≤2*(L0*X0))
    (hsmall : ‖scalarLogForm b (fun i => (Real.log (p i):ℂ))‖≤
      Real.exp (-(stageErrorBudget (n+1) (L0*X0)+2*L0)))
    (hzero : ∀ l : ℤ, |l|≤(X:ℤ) → ∀ t₀ : ℕ, ∀ t : Fin n → ℕ,
      t₀+∑ j, t j≤T →
      centeredMixedFunction (fun i => (Real.log (p i):ℂ)) (anchoredCoefficients P a)
        (fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j))) t₀ t l=0)
    (s : ℤ) (hs : |s|≤(2*X:ℕ)) (t₀ : ℕ) (t : Fin n → ℕ)
    (ht : t₀+(∑ j, t j)+q≤T) :
    centeredMixedFunction (fun i => (Real.log (p i):ℂ)) (anchoredCoefficients P a)
      (fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j))) t₀ t s=0 := by
  let ℓ : Fin (n+1) → ℂ := fun i => (Real.log (p i):ℂ)
  let ℓ' := projectedLogarithms b k ℓ
  let γ : Fin n → (Fin (n+1) → ℤ) → ℤ :=
    fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j))
  let α : Fin n → ℂ := projectionCoefficients b k ℓ
  let A : ℝ := 1+∑ i, Real.log (p i)
  let K : ℝ := 4*(n+1:ℝ)*L0*X0
  let Gap : ℝ := (2*X)*(n+1:ℝ)*w
  let Z := stageErrorBudget (n+1) (L0*X0)
  have hXr : (2:ℝ)≤X := by exact_mod_cast hX
  have hqr : (1:ℝ)≤q := by exact_mod_cast hq
  have hA : 1≤A := by
    have hh : 0≤∑ i, Real.log (p i:ℝ) := sum_nonneg (fun i _ =>
      Real.log_nonneg (by exact_mod_cast (hp i).one_lt.le))
    dsimp [A]
    linarith
  have hbase := hdata.base_growth T hT
  have hnum := scalar_stage_numerical_bounds (n+1) hr (L0*X0) X q w K Gap (2*X) β E
    (2*X+1) A hP hXr hqr hw hwq hPX hqX hXcap
    (by dsimp [K]; push_cast; ring_nf; exact le_rfl)
    (by dsimp [Gap]; push_cast; nlinarith only [mul_nonneg (show 0≤(n+1:ℝ)*(X:ℝ) by positivity) hw])
    (by linarith) (by rfl) hβ
    (by simpa only [Nat.cast_add,Nat.cast_one] using hlogβlo)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hlogβhi)
    hdata.phase_nonneg hβE (by linarith) (by linarith) hlogA
  obtain ⟨houter,hinner,hclose,hnear⟩ := hnum
  have hR : 2*((2*X:ℕ):ℝ)≤β*(2*X) := by
    push_cast
    nlinarith only [hβ,hXr,mul_nonneg (show 0≤β-2 by linarith) (show 0≤(X:ℝ) by positivity)]
  have hboundary := pure_projectedGrowth_le_exp (E:=E) hbase hnear
  have hlocal := pure_taylorGrowth_le_exp (Tp:=q) (E:=E) hbase (by linarith : 0≤G)
    (by linarith : (0:ℝ)<X) (Real.exp_nonneg (-Z)) (le_refl (Real.exp (-Z)))
    (show 0≤1+∑ j, ‖α j‖ by positivity) hdata.projection_norm (by linarith : 0<A)
  have hcloseness : mixedGrowth 0 T (anchoredSupport P a).card
      (3*(n+1:ℝ)*L0*X0) G E (2*X)*(2*(2*X)*Real.exp (-Z))≤
      Real.exp (-((2*X)*((n+1:ℝ)*w)))/2 := by
    apply (pure_perturbationGrowth_le_exp hbase (by linarith : (0:ℝ)<2*X)
      (Real.exp_nonneg (-Z)) (le_refl (Real.exp (-Z)))).trans
    apply (Real.exp_le_exp.mpr (hclose (2*X) (by linarith) le_rfl)).trans_eq
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)]
    dsimp [Gap]
    congr 2
    ring
  apply integer_grid_mixed_extrapolate (X:=X) (Y:=2*X) (Tp:=q)
    p M (fun i => (hp i).pos) hdata.coordinates ℓ' (anchoredCoefficients P a) γ α
    (fun v _ => hdata.span v) hG (by norm_num; linarith) hdata.phase_nonneg
    (Real.exp_nonneg (-Z)) (by omega : 1≤X) (by omega) hR hnear
    hdata.coefficients hdata.eigenvalues hdata.phase
    (hdata.small_error Z hsmall) hweight hzero
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hcloseness)
    hboundary hlocal
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat,Gap,K,A,Z,mul_assoc] using houter)
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat,Gap,K,A,Z,mul_assoc] using hinner)
    s hs t₀ t ht

/-- A scalar stage carries odd-integer zeros to the doubled integer grid. -/
theorem controlled_odd_grid_zero {n T X q : ℕ} (hr : 2≤n+1)
    (p M : Fin (n+1) → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (b : Fin (n+1) → ℤ) (k : Fin (n+1))
    {L0 X0 G E β w : ℝ} (hG : 1≤G)
    (P : MvPolynomial (Fin (n+1+1)) ℤ) (a : Fin (n+1+1) →₀ ℕ)
    (hdata : StateAnalysis p M b k L0 X0 G E P a)
    (hT : (T:ℝ)≤10*((n+1:ℝ)+2)*L0)
    (hP : 1≤L0*X0) (hX : 2≤X) (hXeven : Even X) (hq : 1≤q) (hw : 0≤w) (hwq : w≤q)
    (hPX : 2*(L0*X0)≤w*X)
    (hqX : (q:ℝ)*X≤12*(2:ℝ)^(n+1)*(L0*X0))
    (hXcap : (X:ℝ)≤8*(2:ℝ)^(n+1)*(L0*X0))
    (hβ : 2≤β) (hlogβlo : 20*(n+1:ℝ)≤Real.log β)
    (hlogβhi : Real.log β≤40*(n+1:ℝ)) (hβE : β*E≤2*w)
    (hweight : (∑ i, (M i:ℝ)*Real.log (p i))≤(n+1:ℝ)*w)
    (hlogA : (q:ℝ)*Real.log (1+∑ i, Real.log (p i))≤2*(L0*X0))
    (hsmall : ‖scalarLogForm b (fun i => (Real.log (p i):ℂ))‖≤
      Real.exp (-(stageErrorBudget (n+1) (L0*X0)+2*L0)))
    (hzero : ∀ l : ℤ, Odd l → |l|≤(X:ℤ) → ∀ t₀ : ℕ, ∀ t : Fin n → ℕ,
      t₀+∑ j, t j≤T →
      centeredMixedFunction (fun i => (Real.log (p i):ℂ)) (anchoredCoefficients P a)
        (fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j))) t₀ t l=0)
    (s : ℤ) (hs : |s|≤(2*X:ℕ)) (t₀ : ℕ) (t : Fin n → ℕ)
    (ht : t₀+(∑ j, t j)+q≤T) :
    centeredMixedFunction (fun i => (Real.log (p i):ℂ)) (anchoredCoefficients P a)
      (fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j))) t₀ t s=0 := by
  let ℓ : Fin (n+1) → ℂ := fun i => (Real.log (p i):ℂ)
  let ℓ' := projectedLogarithms b k ℓ
  let γ : Fin n → (Fin (n+1) → ℤ) → ℤ :=
    fun j => integerEulerValue (hyperplaneDirection b k (k.succAbove j))
  let α : Fin n → ℂ := projectionCoefficients b k ℓ
  let A : ℝ := 1+∑ i, Real.log (p i)
  let K : ℝ := 4*(n+1:ℝ)*L0*X0
  let Gap : ℝ := (2*X)*(n+1:ℝ)*w
  let Z := stageErrorBudget (n+1) (L0*X0)
  have hXr : (2:ℝ)≤X := by exact_mod_cast hX
  have hqr : (1:ℝ)≤q := by exact_mod_cast hq
  have hA : 1≤A := by
    have hh : 0≤∑ i, Real.log (p i:ℝ) := sum_nonneg (fun i _ =>
      Real.log_nonneg (by exact_mod_cast (hp i).one_lt.le))
    dsimp [A]
    linarith
  have hbase := hdata.base_growth T hT
  have hnum := scalar_stage_numerical_bounds (n+1) hr (L0*X0) X q w K Gap (2*X) β E
    X A hP hXr hqr hw hwq hPX hqX hXcap
    (by dsimp [K]; push_cast; ring_nf; exact le_rfl)
    (by dsimp [Gap]; push_cast; nlinarith only [mul_nonneg (show 0≤(n+1:ℝ)*(X:ℝ) by positivity) hw])
    (by linarith) (by rfl) hβ
    (by simpa only [Nat.cast_add,Nat.cast_one] using hlogβlo)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hlogβhi)
    hdata.phase_nonneg hβE (by linarith) (by linarith) hlogA
  obtain ⟨houter,hinner,hclose,hnear⟩ := hnum
  have hR : 2*((2*X:ℕ):ℝ)≤β*(2*X) := by
    push_cast
    nlinarith only [hβ,hXr,mul_nonneg (show 0≤β-2 by linarith) (show 0≤(X:ℝ) by positivity)]
  have hboundary := pure_projectedGrowth_le_exp (E:=E) hbase hnear
  have hlocal := pure_taylorGrowth_le_exp (Tp:=q) (E:=E) hbase (by linarith : 0≤G)
    (by linarith : (0:ℝ)<X) (Real.exp_nonneg (-Z)) (le_refl (Real.exp (-Z)))
    (show 0≤1+∑ j, ‖α j‖ by positivity) hdata.projection_norm (by linarith : 0<A)
  have hcloseness : mixedGrowth 0 T (anchoredSupport P a).card
      (3*(n+1:ℝ)*L0*X0) G E (2*X)*(2*(2*X)*Real.exp (-Z))≤
      Real.exp (-((2*X)*((n+1:ℝ)*w)))/2 := by
    apply (pure_perturbationGrowth_le_exp hbase (by linarith : (0:ℝ)<2*X)
      (Real.exp_nonneg (-Z)) (le_refl (Real.exp (-Z)))).trans
    apply (Real.exp_le_exp.mpr (hclose (2*X) (by linarith) le_rfl)).trans_eq
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)]
    dsimp [Gap]
    congr 2
    ring
  apply odd_grid_mixed_extrapolate (X:=X) (Y:=2*X) (Tp:=q)
    p M (fun i => (hp i).pos) hdata.coordinates ℓ' (anchoredCoefficients P a) γ α
    (fun v _ => hdata.span v) hG (by norm_num; linarith) hdata.phase_nonneg
    (Real.exp_nonneg (-Z)) hX hXeven (by omega) hR hnear
    hdata.coefficients hdata.eigenvalues hdata.phase
    (hdata.small_error Z hsmall) hweight hzero
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hcloseness)
    hboundary hlocal
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat,Gap,K,A,Z,mul_assoc] using houter)
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat,Gap,K,A,Z,mul_assoc] using hinner)
    s hs t₀ t ht

end Laguerre.Slab
