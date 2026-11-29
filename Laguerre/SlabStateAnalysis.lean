import Laguerre.SlabDescentBounds
import Laguerre.SlabProjectedCurve

/-!
# Analytic data supplied by an integral descent state

Anchoring a pure torus polynomial gives the exact signed-support data
used by the scalar extrapolation lemmas. This module collects the
coefficient, eigenvalue, phase, support-count, and projection estimates.
-/

noncomputable section
namespace Laguerre.Slab
open Finset MvPolynomial
open scoped Classical

/-- All analytic hypotheses obtained from one anchored integral state.
The logarithmic directions are the actual prime logarithms. -/
structure StateAnalysis {n : ℕ} (p M : Fin (n+1) → ℕ)
    (b : Fin (n+1) → ℤ) (k : Fin (n+1)) (L X0 G E : ℝ)
    (P : MvPolynomial (Fin (n+1+1)) ℤ) (a : Fin (n+1+1) →₀ ℕ) : Prop where
  zero_mem : (0 : Fin (n+1) → ℤ)∈anchoredSupport P a
  coordinates : ∀ v∈anchoredSupport P a,∀ i,|v i|≤(M i : ℤ)
  phase_nonneg : 0≤E
  phase : ∀ v∈anchoredSupport P a,
    ‖∑ i,(v i : ℂ)*(Real.log (p i) : ℂ)‖≤E
  eigenvalues : ∀ v∈anchoredSupport P a,∀ j : Fin n,
    |(integerEulerValue (hyperplaneDirection b k (k.succAbove j)) v : ℝ)|≤G
  coefficients : ∀ lm : CoefficientIndex 0 (anchoredSupport P a),
    |(anchoredCoefficients P a lm : ℝ)|≤Real.exp (3*(n+1 : ℝ)*L*X0)
  card_bound : ((anchoredSupport P a).card : ℝ)≤(2*L+1)^(n+1)
  base_growth : ∀ T : ℕ,(T : ℝ)≤10*((n+1 : ℝ)+2)*L →
    ((anchoredSupport P a).card : ℝ)*Real.exp (3*(n+1 : ℝ)*L*X0)*G^T≤
      Real.exp (4*(n+1 : ℝ)*L*X0)
  span : ∀ v : Fin (n+1) → ℤ,
    (∑ i,(v i : ℂ)*projectedLogarithms b k (fun i=>(Real.log (p i) : ℂ)) i)=
      ∑ j,projectionCoefficients b k (fun i=>(Real.log (p i) : ℂ)) j*
        (integerEulerValue (hyperplaneDirection b k (k.succAbove j)) v : ℂ)
  projection_norm : 1+(∑ j,‖projectionCoefficients b k (fun i=>(Real.log (p i) : ℂ)) j‖)≤
    1+∑ i,Real.log (p i)
  small_error : ∀ Z : ℝ,
    ‖scalarLogForm b (fun i=>(Real.log (p i) : ℂ))‖≤Real.exp (-(Z+2*L)) →
    ∀ v∈anchoredSupport P a,
      ‖∑ i,(v i : ℂ)*(projectedLogarithms b k (fun i=>(Real.log (p i) : ℂ)) i-
        (Real.log (p i) : ℂ))‖≤Real.exp (-Z)

/-- The available logarithmic allowances pay for support cardinality
and all mixed-derivative eigenvalues, leaving a full rank-weighted
height unit of room. -/
theorem state_base_growth_bound {r T : ℕ} (hr : 2≤r)
    {L X0 G N : ℝ} (hL : 1≤L) (hX0 : 1≤X0) (hG : 1≤G)
    (hN : 0<N) (hcard : N≤(2*L+1)^r)
    (hlogG : Real.log G≤X0/100) (hlogL : Real.log (2*L+1)≤X0/100)
    (hT : (T : ℝ)≤10*((r : ℝ)+2)*L) :
    N*Real.exp (3*(r : ℝ)*L*X0)*G^T≤Real.exp (4*(r : ℝ)*L*X0) := by
  have hrR : (2 : ℝ)≤r := by exact_mod_cast hr
  have hr0 : (0 : ℝ)≤r := by positivity
  have hL0 : 0≤L := by linarith
  have hX00 : 0≤X0 := by linarith
  have hlogG0 : 0≤Real.log G := Real.log_nonneg hG
  have hlogN : Real.log N≤(r : ℝ)*X0/100 := by
    have h := Real.log_le_log hN hcard
    rw [Real.log_pow] at h
    have hscale := mul_le_mul_of_nonneg_left hlogL hr0
    nlinarith only [h,hscale]
  have hderiv : (T : ℝ)*Real.log G≤((r : ℝ)+2)*L*X0/10 := by
    have h1 := mul_le_mul_of_nonneg_right hT hlogG0
    have h2 := mul_le_mul_of_nonneg_left hlogG
      (show 0≤10*((r : ℝ)+2)*L by positivity)
    nlinarith only [h1,h2]
  have hLX : X0≤L*X0 := by nlinarith only [hL,hX00]
  have hscale := mul_le_mul_of_nonneg_left hLX hr0
  have hrLX : 2*(L*X0)≤(r : ℝ)*(L*X0) :=
    mul_le_mul_of_nonneg_right hrR (mul_nonneg hL0 hX00)
  have hnonneg : 0≤(r : ℝ)*L*X0 := by positivity
  have hbudget : Real.log N+3*(r : ℝ)*L*X0+(T : ℝ)*Real.log G≤
      4*(r : ℝ)*L*X0 := by
    nlinarith only [hlogN,hderiv,hscale,hrLX,hnonneg]
  calc
    _=Real.exp (Real.log N+3*(r : ℝ)*L*X0+(T : ℝ)*Real.log G) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log hN,Real.exp_nat_mul,
        Real.exp_log (by linarith : 0<G)]
    _≤_ := Real.exp_le_exp.mpr hbudget

/-- A descent state supplies every scalar analytic bound needed for
the integer, odd-integer, and half-integer propagation steps. -/
theorem DescentState.stateAnalysis {n : ℕ} (hr : 2≤n+1)
    (p M : Fin (n+1) → ℕ) (hp : ∀ i,(p i).Prime)
    (b : Fin (n+1) → ℤ) (k : Fin (n+1)) (hk : b k≠0)
    {L X0 B G E : ℝ} (hL : 1≤L) (hX0 : 1≤X0) (hB : 1≤B)
    (hb : ∀ i,|(b i : ℝ)|≤B) (hG : 1≤G) (hBL : 4*B*L≤G)
    (hlogG : Real.log G≤X0/100) (hlogL : Real.log (2*L+1)≤X0/100)
    (hM : ∀ i,(M i : ℝ)≤2*L)
    (D : DescentState (n+1) (fun i=>(Real.log (p i) : ℂ)) M E
      (3*(n+1 : ℝ)*L*X0))
    (a : Fin (n+1+1) →₀ ℕ) (ha : a∈D.polynomial.support) :
    StateAnalysis p M b k L X0 G E D.polynomial a := by
  have hS (v : Fin (n+1) → ℤ) (hv : v∈anchoredSupport D.polynomial a) (i : Fin (n+1)) :
      |v i|≤(M i : ℤ) :=
    anchoredSupport_coordinate_bound D.polynomial a ha M D.degrees v hv i
  have hSR (v : Fin (n+1) → ℤ) (hv : v∈anchoredSupport D.polynomial a) (i : Fin (n+1)) :
      |(v i : ℝ)|≤2*L := by
    have h : |(v i : ℝ)|≤(M i : ℝ) := by exact_mod_cast hS v hv i
    exact h.trans (hM i)
  have hzero : (0 : Fin (n+1) → ℤ)∈anchoredSupport D.polynomial a :=
    anchoredSupport_zero D.polynomial a ha
  have hcard : ((anchoredSupport D.polynomial a).card : ℝ)≤(2*L+1)^(n+1) := by
    have hfloor : ∀ i,M i≤⌊2*L⌋₊ := fun i=>Nat.le_floor (hM i)
    have hnat := (anchoredSupport_card_le D.polynomial a).trans (D.support_card_le hfloor)
    have hreal : ((anchoredSupport D.polynomial a).card : ℝ)≤((⌊2*L⌋₊ : ℝ)+1)^(n+1) := by
      exact_mod_cast hnat
    exact hreal.trans (pow_le_pow_left₀ (by positivity)
      (by linarith [Nat.floor_le (by linarith : 0≤2*L)]) _)
  refine ⟨hzero,hS,?_,?_,?_,?_,hcard,?_,?_,?_,?_⟩
  · have h := D.diameter a ha a ha
    simpa using h
  · exact anchoredSupport_phase_bound D.polynomial a ha _ E D.diameter
  · intro v hv j
    rw [integerEulerValue_hyperplaneDirection]
    have hh := abs_orthogonalMoment_le b k (k.succAbove j) v
      (by linarith : 0≤B) hb (hSR v hv)
    exact hh.trans (by nlinarith only [hBL])
  · exact anchoredCoefficients_bound D.polynomial D.pure a D.mass
  · intro T hT
    simpa only [Nat.cast_add,Nat.cast_one] using
      state_base_growth_bound hr hL hX0 hG
        (by exact_mod_cast Finset.card_pos.mpr ⟨0,hzero⟩) hcard hlogG hlogL
        (show (T : ℝ)≤10*((↑(n+1) : ℝ)+2)*L by
          simpa only [Nat.cast_add,Nat.cast_one] using hT)
  · exact phase_projection_span b k hk _
  · have hh := one_add_sum_norm_projectionCoefficients_le b k hk
      (fun i=>(Real.log (p i) : ℂ))
    simpa only [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (show (1 : ℝ)≤p _ by exact_mod_cast (hp _).one_le))] using hh
  · intro Z hsmall v hv
    have hpivot : 1≤|(b k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hdiff := norm_phase_projection_difference_le b k
      (fun i=>(Real.log (p i) : ℂ)) v (hSR v hv k)
    have hL0 : 0≤2*L := by linarith
    have hbound := div_le_self
      (mul_nonneg hL0 (norm_nonneg (scalarLogForm b (fun i=>(Real.log (p i) : ℂ))))) hpivot
    have hExp : 2*L≤Real.exp (2*L) := by
      have hh := Real.add_one_le_exp (2*L)
      linarith
    calc
      _≤(2*L)*‖scalarLogForm b (fun i=>(Real.log (p i) : ℂ))‖ := hdiff.trans hbound
      _≤(2*L)*Real.exp (-(Z+2*L)) := mul_le_mul_of_nonneg_left hsmall hL0
      _≤Real.exp (2*L)*Real.exp (-(Z+2*L)) :=
        mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
      _=Real.exp (-Z) := by rw [←Real.exp_add]; congr 1; ring

end Laguerre.Slab
