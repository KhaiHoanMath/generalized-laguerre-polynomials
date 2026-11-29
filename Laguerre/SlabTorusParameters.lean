import Laguerre.SlabTorusAuxiliary
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Exponential-rank dimension and initial-height budgets for torus slabs

The exact Euler multi-index count retains its factorial denominator. This
cancels the apparent rank power and gives an absolute exponential base for
the degree scale. Coordinate-box counting then bounds the actual auxiliary
polynomial coefficient mass, including both Siegel and support-cardinality
costs, before dyadic parity descent begins.
-/

noncomputable section
namespace Laguerre.Slab
open Finset
open scoped Classical

/-- An elementary factorial lower bound, obtained from one term of the
exponential series and `exp 1 < 3`. -/
theorem factorial_ge_third_power (q : ℕ) :
    ((q : ℝ)/3)^q≤(q.factorial : ℝ) := by
  have hf : (0 : ℝ)<q.factorial := by exact_mod_cast Nat.factorial_pos q
  have hs := Real.pow_div_factorial_le_exp (q : ℝ) (Nat.cast_nonneg q) q
  have he : Real.exp (q : ℝ)≤(3 : ℝ)^q := by
    calc
      _ = Real.exp ((q : ℝ)*1) := by rw [mul_one]
      _ = (Real.exp 1)^q := by rw [Real.exp_nat_mul]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hh := (div_le_iff₀ hf).mp (hs.trans he)
  rw [div_pow]
  exact (div_le_iff₀ (by positivity : (0 : ℝ)<3^q)).mpr (by nlinarith only [hh])

/-- The factorial cancels the apparent rank power in a total-order
multi-index count. -/
theorem choose_le_third_ratio_pow (q n : ℕ) (hq : 1≤q) :
    (n.choose q : ℝ)≤(3*(n : ℝ)/(q : ℝ))^q := by
  have hq0 : (0 : ℝ)<q := by exact_mod_cast (show 0<q by omega)
  calc
    _ ≤ (n : ℝ)^q/(q.factorial : ℝ) := Nat.choose_le_pow_div q n
    _ ≤ (n : ℝ)^q/(((q : ℝ)/3)^q) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_ge_third_power q)
    _ = _ := by
      rw [←div_pow]
      congr 1
      field_simp

/-- The pure-torus equation count for the full dyadic derivative budget
has an absolute exponential base; there is no residual factor `r^r`. -/
theorem torus_binomial_bound {r T : ℕ} (hr : 2≤r) {L : ℝ} (hL : 1≤L)
    (hT : (T : ℝ)≤10*((r : ℝ)+2)*L) :
    ((T+(r-1)).choose (r-1) : ℝ)≤(128*L)^(r-1) := by
  let q := r-1
  have hq : 1≤q := by dsimp [q]; omega
  have hq0 : (0 : ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hqr : (q : ℝ)+1=r := by dsimp [q]; exact_mod_cast (Nat.sub_add_cancel (by omega : 1≤r))
  have hq1 : (1 : ℝ)≤q := by exact_mod_cast hq
  have hL0 : 0≤L := by linarith
  have hnum : ((T+q : ℕ) : ℝ)≤41*(q : ℝ)*L := by
    have hqL : (q : ℝ)≤q*L := le_mul_of_one_le_right hq0.le hL
    have hscale : 10*((r : ℝ)+2)+q≤41*q := by linarith
    have hm := mul_le_mul_of_nonneg_right hscale hL0
    push_cast
    nlinarith only [hT,hqL,hm]
  have hratio : 3*((T+q : ℕ) : ℝ)/(q : ℝ)≤128*L := by
    apply (div_le_iff₀ hq0).mpr
    have hm := mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ)≤3)
    have hp : 0≤(q : ℝ)*L := by positivity
    nlinarith only [hm,hp]
  exact (choose_le_third_ratio_pow q (T+q) hq).trans
    (pow_le_pow_left₀ (by positivity) hratio q)

theorem rank_add_one_le_two_pow (r : ℕ) : (r : ℝ)+1≤(2 : ℝ)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      rw [Nat.cast_add,Nat.cast_one,pow_succ]
      have hr : (0 : ℝ)≤r := Nat.cast_nonneg r
      nlinarith

/-- A degree scale exponential in rank suffices for the reduced-index
Siegel count, uniformly in the prime heights and coefficient logarithms. -/
theorem torus_initial_dimension_bound {r X T : ℕ} (hr : 2≤r)
    {L X0 b Ω : ℝ} (hL : 1≤L) (hX0 : 1≤X0) (hb : 1≤b) (hΩ : 0≤Ω)
    (hX : (X : ℝ)≤2*X0) (hT : (T : ℝ)≤10*((r : ℝ)+2)*L)
    (hscale : (512*b)^r*Ω*X0≤L) :
    (2 : ℝ)*(2*(X : ℝ)+1)*((T+(r-1)).choose (r-1) : ℝ)*
      (2*b)^r*((r : ℝ)+1)*Ω≤L^r := by
  have hL0 : 0≤L := by linarith
  have hX00 : 0≤X0 := by linarith
  have hb0 : 0≤b := by linarith
  have hbin := torus_binomial_bound hr hL hT
  have hpoint : 2*(2*(X : ℝ)+1)≤10*X0 := by linarith
  have h128 : 10*(128 : ℝ)^(r-1)≤(128 : ℝ)^r := by
    have he : r=(r-1)+1 := by omega
    conv_rhs => rw [he,pow_succ]
    have hh : 0≤(128 : ℝ)^(r-1) := by positivity
    nlinarith
  have hcoeff : 10*(128 : ℝ)^(r-1)*(2*b)^r*((r : ℝ)+1)≤(512*b)^r := by
    calc
      _ ≤ (128 : ℝ)^r*(2*b)^r*(2 : ℝ)^r :=
        mul_le_mul (mul_le_mul_of_nonneg_right h128 (by positivity))
          (rank_add_one_le_two_pow r) (by positivity) (by positivity)
      _ = _ := by rw [←mul_pow,←mul_pow]; congr 1; ring
  calc
    _ ≤ (10*X0)*(128*L)^(r-1)*(2*b)^r*((r : ℝ)+1)*Ω := by
      apply mul_le_mul_of_nonneg_right _ hΩ
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hpoint hbin (by positivity) (by positivity)
    _ = (10*(128 : ℝ)^(r-1)*(2*b)^r*((r : ℝ)+1))*Ω*X0*L^(r-1) := by
      rw [mul_pow]
      ring
    _ ≤ (512*b)^r*Ω*X0*L^(r-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeff hΩ) hX00) (pow_nonneg hL0 _)
    _ ≤ L*L^(r-1) := mul_le_mul_of_nonneg_right hscale (pow_nonneg hL0 _)
    _ = _ := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤r)]

/-- The number of integer exponent vectors in a coordinate box has the
expected product bound, even when the finite support is selected later. -/
theorem card_integer_coordinate_box_le {r : ℕ} (S : Finset (Fin r → ℤ))
    {V : ℝ} (hV : 0≤V) (hS : ∀ v∈S,∀ i,|(v i : ℝ)|≤V) :
    (S.card : ℝ)≤(2*V+1)^r := by
  let M := ⌊V⌋₊
  let P := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(M : ℤ)) M)
  have hsub : S⊆P := by
    intro v hv
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_Icc.mpr (abs_le.mp (integer_abs_le_nat_floor (v i) (hS v hv i)))
  have hinterval : (Finset.Icc (-(M : ℤ)) M).card=2*M+1 := by
    rw [Int.card_Icc]
    omega
  have hP : P.card=(2*M+1)^r := by
    simp only [P,Fintype.card_piFinset,hinterval,prod_const,card_univ,Fintype.card_fin]
  have hcard := Finset.card_le_card hsub
  rw [hP] at hcard
  have hc : (S.card : ℝ)≤(2*(M : ℝ)+1)^r := by exact_mod_cast hcard
  apply hc.trans
  apply pow_le_pow_left₀ (by positivity)
  have hf : (M : ℝ)≤V := Nat.floor_le hV
  linarith

/-- A convenient logarithmic cardinality bound for every nonempty
prime-weighted slab; no lower support-cardinality estimate is needed. -/
theorem log_card_prime_slab_le {r : ℕ} (S : Finset (Fin r → ℤ))
    (hS0 : (0 : Fin r → ℤ)∈S) (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime)
    {L : ℝ} (hL : 0≤L)
    (hS : ∀ v∈S,∀ i,|(v i : ℝ)|≤L/(2*Real.log (p i))) :
    Real.log S.card≤(r : ℝ)*Real.log (2*L+1) := by
  have hlog2 : (1 : ℝ)/2<Real.log 2 := by
    have hh := Real.lt_log_one_add_of_pos (x:=(1 : ℝ)) (by norm_num)
    norm_num at hh
    linarith
  have hcoord (v : Fin r → ℤ) (hv : v∈S) (i : Fin r) : |(v i : ℝ)|≤L := by
    have hlog : Real.log 2≤Real.log (p i) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (hp i).two_le)
    exact (hS v hv i).trans (div_le_self hL (by linarith))
  have hcard := card_integer_coordinate_box_le S hL hcoord
  have hN : (0 : ℝ)<S.card := by exact_mod_cast Finset.card_pos.mpr ⟨0,hS0⟩
  calc
    _ ≤ Real.log ((2*L+1)^r) := Real.log_le_log hN hcard
    _ = _ := Real.log_pow _ _

/-- The original coefficient and support costs fit one rank-linear mass
budget once the logarithm of the derivative size is covered by the node scale. -/
theorem torus_initial_mass_exponent_le {r X T : ℕ} (hr : 2≤r)
    (S : Finset (Fin r → ℤ)) (hS0 : (0 : Fin r → ℤ)∈S)
    (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime)
    {L X0 b G : ℝ} (hL : 1≤L) (hX0 : 1≤X0) (hb : 1≤b) (hG : 1≤G)
    (hX : (X : ℝ)≤2*X0) (hT : (T : ℝ)≤10*((r : ℝ)+2)*L)
    (hlogG : Real.log G≤X0)
    (hS : ∀ v∈S,∀ i,|(v i : ℝ)|≤L/(2*Real.log (p i))) :
    rowHeightBudget 0 X T G ((r : ℝ)*L/2) (L/b^r)+2*Real.log S.card≤
      32*(r : ℝ)*L*X0 := by
  have hr2 : (2 : ℝ)≤r := by exact_mod_cast hr
  have hr0 : (0 : ℝ)≤r := by positivity
  have hL0 : 0≤L := by linarith
  have hX00 : 0≤X0 := by linarith
  have hb0 : 0≤b := by linarith
  have hlogG0 : 0≤Real.log G := Real.log_nonneg hG
  have hT20 : (T : ℝ)≤20*(r : ℝ)*L := by
    have hm := mul_le_mul_of_nonneg_right (show 10*((r : ℝ)+2)≤20*r by linarith) hL0
    exact hT.trans hm
  have hderiv : (T : ℝ)*Real.log G≤20*(r : ℝ)*L*X0 :=
    mul_le_mul hT20 hlogG hlogG0 (by positivity)
  have hE : L/b^r≤L := div_le_self hL0 (one_le_pow₀ hb)
  have hsum : (r : ℝ)*L/2+L/b^r≤(r : ℝ)*L := by
    have hm := mul_le_mul_of_nonneg_right hr2 hL0
    linarith
  have hden : (X : ℝ)*((r : ℝ)*L/2+L/b^r)≤2*(r : ℝ)*L*X0 := by
    have hm := mul_le_mul hX hsum (by positivity) (by positivity)
    nlinarith only [hm]
  have hlogN := log_card_prime_slab_le S hS0 p hp hL0 hS
  have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ)<2*L+1)
  have hcard0 : Real.log S.card≤2*(r : ℝ)*L := by
    have hm := mul_le_mul_of_nonneg_left hlog hr0
    nlinarith only [hlogN,hm]
  have hcard : 2*Real.log S.card≤4*(r : ℝ)*L*X0 := by
    have hm := mul_le_mul_of_nonneg_left hX0 (show 0≤4*(r : ℝ)*L by positivity)
    nlinarith only [hcard0,hm]
  have hnonneg : 0≤(r : ℝ)*L*X0 := by positivity
  simp only [rowHeightBudget,Nat.cast_zero,zero_mul,add_zero]
  nlinarith only [hderiv,hden,hcard,hnonneg]

/-- A small logarithmic coefficient budget gives the sharper initial
mass exponent used by the scalar extrapolation parameters. -/
theorem torus_initial_mass_exponent_le_three {r X T : ℕ} (hr : 2≤r)
    (S : Finset (Fin r → ℤ)) (hS0 : (0 : Fin r → ℤ)∈S)
    (p : Fin r → ℕ) (hp : ∀ i,(p i).Prime)
    {L X0 b G : ℝ} (hL : 1≤L) (hX0 : 1≤X0) (hb : 1≤b) (hG : 1≤G)
    (hX : (X : ℝ)≤2*X0) (hT : (T : ℝ)≤10*((r : ℝ)+2)*L)
    (hlogG : Real.log G≤X0/100) (hlogL : Real.log (2*L+1)≤X0/100)
    (hS : ∀ v∈S,∀ i,|(v i : ℝ)|≤L/(2*Real.log (p i))) :
    rowHeightBudget 0 X T G ((r : ℝ)*L/2) (L/b^r)+2*Real.log S.card≤
      3*(r : ℝ)*L*X0 := by
  have hr2 : (2 : ℝ)≤r := by exact_mod_cast hr
  have hr0 : (0 : ℝ)≤r := by positivity
  have hL0 : 0≤L := by linarith
  have hX00 : 0≤X0 := by linarith
  have hb0 : 0≤b := by linarith
  have hlogG0 : 0≤Real.log G := Real.log_nonneg hG
  have hT20 : (T : ℝ)≤20*(r : ℝ)*L := by
    have hm := mul_le_mul_of_nonneg_right (show 10*((r : ℝ)+2)≤20*r by linarith) hL0
    exact hT.trans hm
  have hderiv : (T : ℝ)*Real.log G≤(r : ℝ)*L*X0/5 := by
    have hm := mul_le_mul hT20 hlogG hlogG0 (by positivity)
    nlinarith only [hm]
  have hE : L/b^r≤L := div_le_self hL0 (one_le_pow₀ hb)
  have hsum : (r : ℝ)*L/2+L/b^r≤(r : ℝ)*L := by
    have hm := mul_le_mul_of_nonneg_right hr2 hL0
    linarith
  have hden : (X : ℝ)*((r : ℝ)*L/2+L/b^r)≤2*(r : ℝ)*L*X0 := by
    have hm := mul_le_mul hX hsum (by positivity) (by positivity)
    nlinarith only [hm]
  have hlogN := log_card_prime_slab_le S hS0 p hp hL0 hS
  have hcard : 2*Real.log S.card≤(r : ℝ)*L*X0/50 := by
    have hm := mul_le_mul_of_nonneg_left hlogL hr0
    have hscale := mul_le_mul_of_nonneg_left hL (show 0≤(r : ℝ)*X0 by positivity)
    nlinarith only [hlogN,hm,hscale]
  have hnonneg : 0≤(r : ℝ)*L*X0 := by positivity
  simp only [rowHeightBudget,Nat.cast_zero,zero_mul,add_zero]
  nlinarith only [hderiv,hden,hcard,hnonneg]

/-- The literal integer auxiliary polynomial satisfies the sharp initial
coefficient-mass bound, ready for parity extraction and analytic propagation. -/
theorem coefficientMass_torus_slab_le_three {r X T : ℕ} (hr : 2≤r)
    (S : Finset (Fin r → ℤ)) (hS0 : (0 : Fin r → ℤ)∈S)
    (p M : Fin r → ℕ) (hp : ∀ i,(p i).Prime)
    {L X0 b G : ℝ} (hL : 1≤L) (hX0 : 1≤X0) (hb : 1≤b) (hG : 1≤G)
    (hX : (X : ℝ)≤2*X0) (hT : (T : ℝ)≤10*((r : ℝ)+2)*L)
    (hlogG : Real.log G≤X0/100) (hlogL : Real.log (2*L+1)≤X0/100)
    (hS : ∀ v∈S,∀ i,|(v i : ℝ)|≤L/(2*Real.log (p i)))
    (z : CoefficientIndex 0 S → ℤ)
    (hz : ∀ lm,|(z lm : ℝ)|≤Real.exp
      (rowHeightBudget 0 X T G ((r : ℝ)*L/2) (L/b^r)+Real.log S.card)) :
    Laguerre.mvCoefficientMass
      (MvPolynomial.map (Int.castRingHom ℂ) (slabPolynomial M z))≤
        Real.exp (3*(r : ℝ)*L*X0) := by
  have hm := coefficientMass_slabPolynomial_le M z hz
  simp only [Nat.cast_zero,zero_add,one_mul] at hm
  have hN : (0 : ℝ)<S.card := by exact_mod_cast Finset.card_pos.mpr ⟨0,hS0⟩
  apply hm.trans
  calc
    _ = Real.exp (rowHeightBudget 0 X T G ((r : ℝ)*L/2) (L/b^r)+2*Real.log S.card) := by
      conv_lhs => lhs; rw [←Real.exp_log hN]
      rw [←Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr
      (torus_initial_mass_exponent_le_three hr S hS0 p hp hL hX0 hb hG hX hT hlogG hlogL hS)

end Laguerre.Slab
