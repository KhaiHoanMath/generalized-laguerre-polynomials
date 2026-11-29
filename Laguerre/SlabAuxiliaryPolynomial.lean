import Laguerre.LogarithmSlabCounting
import Laguerre.MultiformSiegel
import Laguerre.MultiformAnalyticBounds

/-!
# Rational auxiliary equations on a logarithmic slab

The exponent supports come from `LogarithmSlabCounting`. Negative exponents
are cleared by one explicit common denominator. Its logarithmic cost is
retained as `X · rL/2`; the small archimedean phase contributes separately
as `X · L/η`. Mixed derivative conditions are indexed by total order,
whose exact cardinality is a binomial coefficient.

This module constructs finite auxiliary data. It does not assert the
subsequent extrapolation, zero estimate, or a Matveev lower bound.
-/

noncomputable section
namespace Laguerre.Slab
open Finset Real
open scoped Classical

/-- A rational Laurent monomial at the integer interpolation node `x`. -/
def rationalMonomial {r : ℕ} (p : Fin r → ℕ) (v : Fin r → ℤ) (x : ℤ) : ℚ :=
  ∏ i, (p i:ℚ)^(v i*x)

/-- One denominator clears every exponent in the coordinate box at every
interpolation node of absolute value at most `X`. -/
def commonDenominator {r : ℕ} (p M : Fin r → ℕ) (X : ℕ) : ℕ :=
  ∏ i, p i^(M i*X)

def clearingExponent {r : ℕ} (M : Fin r → ℕ) (X : ℕ)
    (v : Fin r → ℤ) (x : ℤ) (i : Fin r) : ℤ := (M i*X:ℕ)+v i*x

def clearedMonomial {r : ℕ} (p M : Fin r → ℕ) (X : ℕ)
    (v : Fin r → ℤ) (x : ℤ) : ℕ :=
  ∏ i, p i^(clearingExponent M X v x i).toNat

theorem clearingExponent_nonneg {r : ℕ} (M : Fin r → ℕ) (X : ℕ)
    (v : Fin r → ℤ) (x : ℤ)
    (hv : ∀ i, |v i|≤(M i:ℤ)) (hx : |x|≤(X:ℤ)) (i : Fin r) :
    0≤clearingExponent M X v x i := by
  have hh := mul_le_mul (hv i) hx (abs_nonneg x) (by positivity : (0:ℤ)≤M i)
  rw [←abs_mul] at hh
  have hlo := (abs_le.mp hh).1
  dsimp [clearingExponent]
  linarith

/-- The denominator identity is exact in the rational field. -/
theorem commonDenominator_mul_monomial {r : ℕ} (p M : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (X : ℕ) (v : Fin r → ℤ) (x : ℤ)
    (hv : ∀ i, |v i|≤(M i:ℤ)) (hx : |x|≤(X:ℤ)) :
    (commonDenominator p M X:ℚ)*rationalMonomial p v x=
      (clearedMonomial p M X v x:ℚ) := by
  have hpoint (i : Fin r) : (p i:ℚ)^(M i*X)*(p i:ℚ)^(v i*x)=
      (p i:ℚ)^(clearingExponent M X v x i).toNat := by
    have hpi : (p i:ℚ)≠0 := by exact_mod_cast (hp i).ne'
    have he := Int.toNat_of_nonneg (clearingExponent_nonneg M X v x hv hx i)
    calc
      _ = (p i:ℚ)^(clearingExponent M X v x i) := by
        dsimp [clearingExponent]
        rw [zpow_add₀ hpi, ← Nat.cast_mul, zpow_natCast]
      _ = (p i:ℚ)^((clearingExponent M X v x i).toNat:ℤ) :=
        congrArg (fun t : ℤ => (p i:ℚ)^t) he.symm
      _ = _ := zpow_natCast _ _
  simp only [commonDenominator,rationalMonomial,clearedMonomial,Nat.cast_prod,Nat.cast_pow]
  rw [←prod_mul_distrib]
  exact prod_congr rfl (fun i _ => hpoint i)

theorem commonDenominator_pos {r : ℕ} (p M : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (X : ℕ) : 0<commonDenominator p M X :=
  prod_pos (fun i _ => pow_pos (hp i) _)

theorem clearedMonomial_pos {r : ℕ} (p M : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (X : ℕ) (v : Fin r → ℤ) (x : ℤ) :
    0<clearedMonomial p M X v x := prod_pos (fun i _ => pow_pos (hp i) _)

/-- Clearing a signed exponent box contributes its full arithmetic height;
the slab restriction is preserved as a separate, much smaller phase term. -/
theorem log_clearedMonomial {r : ℕ} (p M : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (X : ℕ) (v : Fin r → ℤ) (x : ℤ)
    (hv : ∀ i, |v i|≤(M i:ℤ)) (hx : |x|≤(X:ℤ)) :
    Real.log (clearedMonomial p M X v x:ℝ)=
      (X:ℝ)*(∑ i, (M i:ℝ)*Real.log (p i))+
        (x:ℝ)*(∑ i, (v i:ℝ)*Real.log (p i)) := by
  have hcast (i : Fin r) : ((clearingExponent M X v x i).toNat:ℝ)=
      (M i:ℝ)*X+(v i:ℝ)*x := by
    have he := Int.toNat_of_nonneg (clearingExponent_nonneg M X v x hv hx i)
    calc
      _ = (clearingExponent M X v x i:ℝ) := by exact_mod_cast he
      _ = _ := by simp only [clearingExponent, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, Nat.cast_mul]
  simp only [clearedMonomial,Nat.cast_prod,Nat.cast_pow]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (hp i).ne'))]
  simp only [Real.log_pow,hcast,add_mul,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

/-- An explicit exponential bound for every cleared monomial in the slab. -/
theorem clearedMonomial_le_exp {r : ℕ} (p M : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (X : ℕ) (v : Fin r → ℤ) (x : ℤ)
    (hv : ∀ i, |v i|≤(M i:ℤ)) (hx : |x|≤(X:ℤ)) {U E : ℝ}
    (hU : (∑ i, (M i:ℝ)*Real.log (p i))≤U)
    (hE : |∑ i, (v i:ℝ)*Real.log (p i)|≤E) :
    (clearedMonomial p M X v x:ℝ)≤Real.exp ((X:ℝ)*(U+E)) := by
  have hpos : (0:ℝ)<clearedMonomial p M X v x := by
    exact_mod_cast clearedMonomial_pos p M hp X v x
  apply (Real.log_le_iff_le_exp hpos).mp
  rw [log_clearedMonomial p M hp X v x hv hx]
  have hxR : |(x:ℝ)|≤(X:ℝ) := by exact_mod_cast hx
  have hmul := mul_le_mul hxR hE (abs_nonneg _) (Nat.cast_nonneg X)
  have hlin := le_abs_self ((x:ℝ)*(∑ i, (v i:ℝ)*Real.log (p i)))
  rw [abs_mul] at hlin
  have hu := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg X)
  nlinarith

/-- Integer moments of an ordinary derivative and commuting Euler derivatives. -/
def derivativeMoment {J : Type*} [Fintype J] (u : ℕ) (x : ℤ)
    (t₀ : ℕ) (t : J → ℕ) (γ : J → ℤ) : ℤ :=
  (u.descFactorial t₀:ℤ)*x^(u-t₀)*∏ j, (γ j)^(t j)

/-- Total derivative order controls the moment by one power of `G`; the
ordinary-variable evaluation contributes separately through `X^D`. -/
theorem abs_derivativeMoment_le {J : Type*} [Fintype J]
    (u D T : ℕ) (x : ℤ) (t₀ : ℕ) (t : J → ℕ) (γ : J → ℤ)
    {G X : ℝ} (hG : 1≤G) (hX : 1≤X) (hu : u≤D)
    (hD : (D:ℝ)≤G) (hx : |(x:ℝ)|≤X)
    (ht : t₀+∑ j, t j≤T) (hγ : ∀ j, |(γ j:ℝ)|≤G) :
    |(derivativeMoment u x t₀ t γ:ℝ)|≤G^T*X^D := by
  have hG0 : 0≤G := le_trans zero_le_one hG
  have hX0 : 0≤X := le_trans zero_le_one hX
  have hfac : (u.descFactorial t₀:ℝ)≤G^t₀ := by
    calc
      _ ≤ (u:ℝ)^t₀ := by exact_mod_cast Nat.descFactorial_le_pow u t₀
      _ ≤ G^t₀ := pow_le_pow_left₀ (Nat.cast_nonneg u)
        ((by exact_mod_cast hu : (u:ℝ)≤D).trans hD) _
  have hxp : |(x:ℝ)|^(u-t₀)≤X^D :=
    (pow_le_pow_left₀ (abs_nonneg _) hx _).trans
      (pow_le_pow_right₀ hX (by omega))
  have hgp : (∏ j, |(γ j:ℝ)|^(t j))≤G^(∑ j, t j) := by
    rw [←Finset.prod_pow_eq_pow_sum]
    exact prod_le_prod (fun j _ => pow_nonneg (abs_nonneg _) _)
      (fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hγ j) _)
  calc
    _ = (u.descFactorial t₀:ℝ)*|(x:ℝ)|^(u-t₀)*∏ j, |(γ j:ℝ)|^(t j) := by
      simp only [derivativeMoment, Int.cast_mul, Int.cast_natCast,
        Int.cast_pow, Int.cast_prod, abs_mul, abs_pow, abs_prod,
        abs_of_nonneg (Nat.cast_nonneg (u.descFactorial t₀) :
          (0:ℝ)≤u.descFactorial t₀)]
    _ ≤ (G^t₀*X^D)*G^(∑ j, t j) :=
      mul_le_mul (mul_le_mul hfac hxp (pow_nonneg (abs_nonneg _) _)
        (pow_nonneg hG0 _)) hgp
        (prod_nonneg (fun j _ => pow_nonneg (abs_nonneg _) _))
        (mul_nonneg (pow_nonneg hG0 _) (pow_nonneg hX0 _))
    _ = G^(t₀+∑ j, t j)*X^D := by rw [pow_add]; ring
    _ ≤ G^T*X^D := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hG ht) (pow_nonneg hX0 _)

/-- The exact number of integer-node mixed derivative conditions. -/
theorem card_derivative_equations (r X T : ℕ) (hr : 1≤r) :
    Fintype.card (Work.BW.AuxEqnIdx r X T)=
      (2*X+1)*(T+r).choose r := by
  rw [Fintype.card_prod, Work.BW.card_multIdx r T hr,
    Fintype.card_coe, Int.card_Icc]
  have hh : ((X:ℤ)+1-(-(X:ℤ))).toNat=2*X+1 := by omega
  rw [hh]

/-- Polynomial-variable exponent and an actual exponent from the finite slab. -/
abbrev CoefficientIndex {r : ℕ} (D : ℕ) (S : Finset (Fin r → ℤ)) :=
  Fin (D+1) × {v : Fin r → ℤ // v∈S}

theorem card_coefficients {r : ℕ} (D : ℕ) (S : Finset (Fin r → ℤ)) :
    Fintype.card (CoefficientIndex D S)=(D+1)*S.card := by
  simp only [CoefficientIndex, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe]

/-- The rational coefficient in the mixed derivative equation at node `e.1`. -/
def derivativeRow {r D X T : ℕ} {S : Finset (Fin r → ℤ)}
    (p : Fin r → ℕ) (γ : Fin (r-1) → (Fin r → ℤ) → ℤ)
    (e : Work.BW.AuxEqnIdx r X T) (lm : CoefficientIndex D S) : ℚ :=
  (derivativeMoment lm.1 e.1 e.2.1.1 e.2.1.2 (fun j => γ j lm.2):ℚ)*
    rationalMonomial p lm.2 e.1

/-- Integer rows obtained by clearing the common rational denominator. -/
def clearedDerivativeRow {r D X T : ℕ} {S : Finset (Fin r → ℤ)}
    (p M : Fin r → ℕ) (γ : Fin (r-1) → (Fin r → ℤ) → ℤ)
    (e : Work.BW.AuxEqnIdx r X T) (lm : CoefficientIndex D S) : ℤ :=
  derivativeMoment lm.1 e.1 e.2.1.1 e.2.1.2 (fun j => γ j lm.2)*
    (clearedMonomial p M X lm.2 e.1:ℤ)

theorem commonDenominator_mul_derivativeRow {r D X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ)
    (e : Work.BW.AuxEqnIdx r X T) (lm : CoefficientIndex D S) :
    (commonDenominator p M X:ℚ)*derivativeRow p γ e lm=
      (clearedDerivativeRow p M γ e lm:ℚ) := by
  have hx : |(e.1:ℤ)|≤(X:ℤ) := abs_le.mpr (mem_Icc.mp e.1.2)
  have hm := commonDenominator_mul_monomial p M hp X lm.2 e.1
    (hS lm.2 lm.2.2) hx
  simp only [derivativeRow, clearedDerivativeRow, Int.cast_mul, Int.cast_natCast]
  rw [mul_left_comm, hm]

/-- The row height retains both the denominator budget `U` and the slab phase
budget `E`. The derivative budget uses total order `T`. -/
def rowHeightBudget (D X T : ℕ) (G U E : ℝ) : ℝ :=
  (T:ℝ)*Real.log G+(D:ℝ)*Real.log (max 1 (X:ℝ))+(X:ℝ)*(U+E)

theorem rowHeightBudget_nonneg (D X T : ℕ) {G U E : ℝ}
    (hG : 1≤G) (hU : 0≤U) (hE : 0≤E) :
    0≤rowHeightBudget D X T G U E := by
  have hg := Real.log_nonneg hG
  have hx := Real.log_nonneg (le_max_left 1 (X:ℝ))
  unfold rowHeightBudget
  positivity

theorem exp_rowHeightBudget (D X T : ℕ) {G U E : ℝ} (hG : 1≤G) :
    Real.exp (rowHeightBudget D X T G U E)=
      G^T*(max 1 (X:ℝ))^D*Real.exp ((X:ℝ)*(U+E)) := by
  have hg : 0<G := lt_of_lt_of_le zero_lt_one hG
  have hx : 0<max 1 (X:ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  simp only [rowHeightBudget, Real.exp_add, Real.exp_nat_mul,
    Real.exp_log hg, Real.exp_log hx]

/-- All cleared mixed-derivative coefficients satisfy the explicit height
budget. Only the small archimedean phase uses the thin-slab hypothesis. -/
theorem abs_clearedDerivativeRow_le {r D X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) {G U E : ℝ}
    (hG : 1≤G) (hD : (D:ℝ)≤G)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G)
    (hU : (∑ i, (M i:ℝ)*Real.log (p i))≤U)
    (hE : ∀ v∈S, |∑ i, (v i:ℝ)*Real.log (p i)|≤E)
    (e : Work.BW.AuxEqnIdx r X T) (lm : CoefficientIndex D S) :
    |(clearedDerivativeRow p M γ e lm:ℝ)|≤
      Real.exp (rowHeightBudget D X T G U E) := by
  have hx : |(e.1:ℤ)|≤(X:ℤ) := abs_le.mpr (mem_Icc.mp e.1.2)
  have hxR : |((e.1:ℤ):ℝ)|≤max 1 (X:ℝ) :=
    (by exact_mod_cast hx : |((e.1:ℤ):ℝ)|≤(X:ℝ)).trans (le_max_right _ _)
  have hm := abs_derivativeMoment_le lm.1 D T e.1 e.2.1.1 e.2.1.2
    (fun j => γ j lm.2) hG (le_max_left 1 (X:ℝ))
    (Nat.le_of_lt_succ lm.1.2) hD hxR e.2.2 (hγ lm.2 lm.2.2)
  have hc := clearedMonomial_le_exp p M hp X lm.2 e.1
    (hS lm.2 lm.2.2) hx hU (hE lm.2 lm.2.2)
  rw [exp_rowHeightBudget D X T hG]
  simp only [clearedDerivativeRow, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (clearedMonomial p M X lm.2 e.1) :
      (0:ℝ)≤clearedMonomial p M X lm.2 e.1)]
  exact mul_le_mul hm hc (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (le_trans zero_le_one hG) _)
      (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))

/-- The actual rational derivative rows have the derived projective-height
bound; no analytic lower-bound or row-height assumption is used. -/
theorem logHeight_derivativeRow_le {r D X T : ℕ}
    {S : Finset (Fin r → ℤ)} (p M : Fin r → ℕ)
    (hp : ∀ i, 0<p i) (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) {G U E : ℝ}
    (hG : 1≤G) (hD : (D:ℝ)≤G) (hU0 : 0≤U) (hE0 : 0≤E)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G)
    (hU : (∑ i, (M i:ℝ)*Real.log (p i))≤U)
    (hE : ∀ v∈S, |∑ i, (v i:ℝ)*Real.log (p i)|≤E)
    (e : Work.BW.AuxEqnIdx r X T) :
    Height.logHeight (derivativeRow (D:=D) (S:=S) p γ e)≤
      rowHeightBudget D X T G U E := by
  have hden : (commonDenominator p M X:ℚ)≠0 := by
    exact_mod_cast (commonDenominator_pos p M hp X).ne'
  have heq : (commonDenominator p M X:ℚ) • derivativeRow (D:=D) (S:=S) p γ e=
      fun lm => (clearedDerivativeRow p M γ e lm:ℚ) := by
    funext lm
    exact commonDenominator_mul_derivativeRow p M hp hS γ e lm
  rw [←Height.logHeight_smul_eq_logHeight _ hden, heq]
  have hh := Work.BW.logHeight_intTuple_le (K:=ℚ) (clearedDerivativeRow p M γ e)
    (Real.one_le_exp_iff.mpr (rowHeightBudget_nonneg D X T hG hU0 hE0))
    (abs_clearedDerivativeRow_le p M hp hS γ hG hD hγ hU hE e)
  simpa only [Module.finrank_self, Nat.cast_one, one_mul, Real.log_exp] using hh

/-- A primitive nonzero integer coefficient vector annihilates every actual
mixed derivative row on the slab. The exact binomial equation count is kept
in the hypothesis, rather than replaced by a rectangular count. -/
theorem exists_integer_slab_kernel {r D X T : ℕ} (hr : 1≤r)
    (S : Finset (Fin r → ℤ)) (hS0 : (0 : Fin r → ℤ)∈S)
    (p M : Fin r → ℕ) (hp : ∀ i, 0<p i)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) {G U E : ℝ}
    (hG : 1≤G) (hD : (D:ℝ)≤G) (hU0 : 0≤U) (hE0 : 0≤E)
    (hγ : ∀ v∈S, ∀ j, |(γ j v:ℝ)|≤G)
    (hU : (∑ i, (M i:ℝ)*Real.log (p i))≤U)
    (hE : ∀ v∈S, |∑ i, (v i:ℝ)*Real.log (p i)|≤E)
    (hcard : 2*((2*X+1)*(T+r).choose r)≤(D+1)*S.card) :
    ∃ z : CoefficientIndex D S → ℤ, z≠0 ∧ univ.gcd z=1 ∧
      (∀ e : Work.BW.AuxEqnIdx r X T,
        ∑ lm, derivativeRow p γ e lm*(z lm:ℚ)=0) ∧
      (∀ lm, |(z lm:ℝ)|≤Real.exp (rowHeightBudget D X T G U E+
        Real.log ((D+1)*S.card))) := by
  have hpos : 0<Fintype.card (CoefficientIndex D S) := by
    rw [card_coefficients]
    exact Nat.mul_pos (Nat.succ_pos _) (card_pos.mpr ⟨0,hS0⟩)
  have hhalf : 2*Fintype.card (Work.BW.AuxEqnIdx r X T)≤
      Fintype.card (CoefficientIndex D S) := by
    rwa [card_derivative_equations r X T hr,card_coefficients]
  obtain ⟨z,hz,hprim,hvan,hbound⟩ :=
    Laguerre.exists_primitive_integer_kernel_bound_of_half_card hpos hhalf
      (derivativeRow p γ) (rowHeightBudget_nonneg D X T hG hU0 hE0)
      (logHeight_derivativeRow_le p M hp hS γ hG hD hU0 hE0 hγ hU hE)
  refine ⟨z,hz,hprim,hvan,?_⟩
  simpa only [card_coefficients,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hbound

/-- The eigenvalue of a scalar logarithmic hyperplane derivative on a Laurent
monomial. For `j ≠ k` this corresponds to `bₖ Xⱼ∂ⱼ - bⱼ Xₖ∂ₖ`. -/
def orthogonalMoment {r : ℕ} (b : Fin r → ℤ) (k j : Fin r)
    (v : Fin r → ℤ) : ℤ := b k*v j-b j*v k

theorem abs_orthogonalMoment_le {r : ℕ} (b : Fin r → ℤ) (k j : Fin r)
    (v : Fin r → ℤ) {B V : ℝ} (hB : 0≤B)
    (hb : ∀ i, |(b i:ℝ)|≤B) (hv : ∀ i, |(v i:ℝ)|≤V) :
    |(orthogonalMoment b k j v:ℝ)|≤2*B*V := by
  simp only [orthogonalMoment,Int.cast_sub,Int.cast_mul]
  calc
    _ ≤ |(b k:ℝ)*(v j:ℝ)|+|(b j:ℝ)*(v k:ℝ)| := abs_sub _ _
    _ = |(b k:ℝ)| * |(v j:ℝ)|+|(b j:ℝ)| * |(v k:ℝ)| := by
      rw [abs_mul,abs_mul]
    _ ≤ B*V+B*V := add_le_add
      (mul_le_mul (hb k) (hv j) (abs_nonneg _) hB)
      (mul_le_mul (hb j) (hv k) (abs_nonneg _) hB)
    _ = _ := by ring

/-- Prime logarithms bound every hyperplane derivative eigenvalue without an
extra rank factor. Thus one can take `G = max 1 (max D (BL/log 2))`. -/
theorem abs_orthogonalMoment_prime_slab_le {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (b : Fin r → ℤ) (k j : Fin r)
    (v : Fin r → ℤ) {B L : ℝ} (hB : 0≤B) (hL : 0≤L)
    (hb : ∀ i, |(b i:ℝ)|≤B)
    (hv : ∀ i, |(v i:ℝ)|≤L/(2*Real.log (p i))) :
    |(orthogonalMoment b k j v:ℝ)|≤B*L/Real.log 2 := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hcoord (i : Fin r) : |(v i:ℝ)|≤L/(2*Real.log 2) := by
    apply (hv i).trans
    apply div_le_div_of_nonneg_left hL (mul_pos (by norm_num) hlog2)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by exact_mod_cast (hp i).two_le))
      (by norm_num)
  have hh := abs_orthogonalMoment_le b k j v hB hb hcoord
  have heq : 2*B*(L/(2*Real.log 2))=B*L/Real.log 2 := by ring
  rwa [heq] at hh

/-- Translate the Laurent exponent support into ordinary nonnegative
polynomial exponents. -/
def shiftedExponent {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (M : Fin r → ℕ) (lm : CoefficientIndex D S) : Fin (r+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Fin.cons (lm.1:ℕ) (fun i => ((lm.2:Fin r → ℤ) i+(M i:ℤ)).toNat))

@[simp] theorem shiftedExponent_zero {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (M : Fin r → ℕ) (lm : CoefficientIndex D S) : shiftedExponent M lm 0=lm.1 := by
  simp [shiftedExponent]

@[simp] theorem shiftedExponent_succ {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (M : Fin r → ℕ) (lm : CoefficientIndex D S) (i : Fin r) :
    shiftedExponent M lm i.succ=((lm.2:Fin r → ℤ) i+(M i:ℤ)).toNat := by
  simp [shiftedExponent]

theorem shiftedExponent_injective {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (M : Fin r → ℕ) (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ)) :
    Function.Injective (shiftedExponent (D:=D) (S:=S) M) := by
  intro lm μ h
  apply Prod.ext
  · apply Fin.ext
    simpa only [shiftedExponent_zero] using congrArg (fun d => d 0) h
  · apply Subtype.ext
    funext i
    have hi := congrArg (fun d => d i.succ) h
    simp only [shiftedExponent_succ] at hi
    have h0 : 0≤(lm.2:Fin r → ℤ) i+(M i:ℤ) := by
      have hh := (abs_le.mp (hS lm.2 lm.2.2 i)).1
      omega
    have h1 : 0≤(μ.2:Fin r → ℤ) i+(M i:ℤ) := by
      have hh := (abs_le.mp (hS μ.2 μ.2.2 i)).1
      omega
    have hh := congrArg (fun n : ℕ => (n:ℤ)) hi
    rw [Int.toNat_of_nonneg h0,Int.toNat_of_nonneg h1] at hh
    exact add_right_cancel hh

/-- The literal integer polynomial on the translated slab support. -/
def slabPolynomial {R : Type*} [CommSemiring R] {r D : ℕ}
    {S : Finset (Fin r → ℤ)} (M : Fin r → ℕ)
    (z : CoefficientIndex D S → R) : MvPolynomial (Fin (r+1)) R :=
  ∑ lm, MvPolynomial.monomial (shiftedExponent M lm) (z lm)

theorem coeff_slabPolynomial {R : Type*} [CommSemiring R] {r D : ℕ}
    {S : Finset (Fin r → ℤ)} (M : Fin r → ℕ)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (z : CoefficientIndex D S → R) (lm : CoefficientIndex D S) :
    (slabPolynomial M z).coeff (shiftedExponent M lm)=z lm := by
  simp only [slabPolynomial,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,
    (shiftedExponent_injective M hS).eq_iff,sum_ite_eq',mem_univ,if_true]

theorem slabPolynomial_ne_zero {R : Type*} [CommSemiring R] {r D : ℕ}
    {S : Finset (Fin r → ℤ)} (M : Fin r → ℕ)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    {z : CoefficientIndex D S → R} (hz : z≠0) : slabPolynomial M z≠0 := by
  intro hzero
  apply hz
  funext lm
  have hh := coeff_slabPolynomial M hS z lm
  simpa only [hzero,MvPolynomial.coeff_zero,Pi.zero_apply] using hh.symm

/-- Translation preserves an explicit coordinate-degree box, without
discarding the much smaller Laurent phase bound. -/
theorem degreeOf_slabPolynomial_le {R : Type*} [CommSemiring R] {r D : ℕ}
    {S : Finset (Fin r → ℤ)} (M : Fin r → ℕ)
    (hS : ∀ v∈S, ∀ i, |v i|≤(M i:ℤ))
    (z : CoefficientIndex D S → R) (i : Fin (r+1)) :
    (slabPolynomial M z).degreeOf i≤
      (Fin.cons D (fun j => 2*M j) : Fin (r+1) → ℕ) i := by
  unfold slabPolynomial
  apply (MvPolynomial.degreeOf_sum_le i _ _).trans
  apply Finset.sup_le
  intro lm _
  have hexp : shiftedExponent M lm i≤
      (Fin.cons D (fun j => 2*M j) : Fin (r+1) → ℕ) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [shiftedExponent_zero,Fin.cons_zero] using Nat.le_of_lt_succ lm.1.2
    · simp only [shiftedExponent_succ,Fin.cons_succ]
      have hh := (abs_le.mp (hS lm.2 lm.2.2 j)).2
      omega
  by_cases hz : z lm=0
  · simp [hz]
  · rw [MvPolynomial.degreeOf_monomial_eq _ _ hz]
    exact hexp

theorem map_slabPolynomial {R K : Type*} [CommSemiring R] [CommSemiring K]
    {r D : ℕ} {S : Finset (Fin r → ℤ)} (φ : R →+* K)
    (M : Fin r → ℕ) (z : CoefficientIndex D S → R) :
    MvPolynomial.map φ (slabPolynomial M z)=slabPolynomial M (fun lm => φ (z lm)) := by
  simp only [slabPolynomial,map_sum,MvPolynomial.map_monomial]

theorem coefficientMass_slabPolynomial_le {r D : ℕ} {S : Finset (Fin r → ℤ)}
    (M : Fin r → ℕ) (z : CoefficientIndex D S → ℤ) {H : ℝ}
    (hz : ∀ lm, |(z lm:ℝ)|≤Real.exp H) :
    mvCoefficientMass (MvPolynomial.map (Int.castRingHom ℂ) (slabPolynomial M z))≤
      ((D:ℝ)+1)*S.card*Real.exp H := by
  rw [map_slabPolynomial]
  unfold slabPolynomial
  calc
    _ ≤ ∑ lm, mvCoefficientMass
        (MvPolynomial.monomial (shiftedExponent M lm) (z lm:ℂ)) :=
      mvCoefficientMass_sum_le univ _
    _ ≤ ∑ _lm : CoefficientIndex D S, Real.exp H := by
      apply sum_le_sum
      intro lm _
      simpa only [mvCoefficientMass_monomial,Complex.norm_intCast] using hz lm
    _ = _ := by simp only [sum_const,card_univ,card_coefficients,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_add,Nat.cast_one]

/-- A real coordinate bound gives the exact natural radius used to clear
denominators, with no rounding enlargement. -/
theorem integer_abs_le_nat_floor {a : ℝ} (v : ℤ) (hv : |(v:ℝ)|≤a) :
    |v|≤(⌊a⌋₊:ℤ) := by
  have hn : v.natAbs≤⌊a⌋₊ := Nat.le_floor
    (by simpa only [Nat.cast_natAbs,Int.cast_abs] using hv)
  have hh : (v.natAbs:ℤ)≤(⌊a⌋₊:ℤ) := by exact_mod_cast hn
  simpa only [Int.natCast_natAbs] using hh

/-- The prime-weighted integer coordinate radii have total logarithmic cost
at most `rL/2`, including all rounding. -/
theorem prime_radius_logarithmic_budget {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) {L : ℝ} (hL : 0<L) :
    (∑ i, (⌊L/(2*Real.log (p i))⌋₊:ℝ)*Real.log (p i))≤(r:ℝ)*L/2 := by
  have hlog (i : Fin r) : 0<Real.log (p i) :=
    Real.log_pos (by exact_mod_cast (hp i).one_lt)
  have hpoint (i : Fin r) :
      (⌊L/(2*Real.log (p i))⌋₊:ℝ)*Real.log (p i)≤L/2 := by
    have hh := mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg hL.le (by positivity : 0≤2*Real.log (p i))))
      (hlog i).le
    have heq : L/(2*Real.log (p i))*Real.log (p i)=L/2 := by
      field_simp [(hlog i).ne']
    rwa [heq] at hh
  have hh := sum_le_sum (s:=univ) (fun i _ => hpoint i)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_assoc] using hh

/-- The actual finite slab supplies small primitive integer auxiliary
coefficients. The numerical hypothesis suffices before the support is chosen:
it uses the exponential cardinality loss and the exact total-order count. -/
theorem exists_prime_slab_auxiliary_base {r D X T : ℕ} (hr : 1≤r)
    (b : ℝ) (hb : 1≤b)
    (p : Fin r → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) {L G : ℝ}
    (hL : 0<L) (hG : 1≤G) (hD : (D:ℝ)≤G)
    (hγ : ∀ v : Fin r → ℤ,
      (∀ i, |(v i:ℝ)|≤L/(2*Real.log (p i))) →
      ∀ j, |(γ j v:ℝ)|≤G)
    (hcard : (2:ℝ)*(2*(X:ℝ)+1)*((T+r).choose r:ℝ)*
      (2*b)^r*((r:ℝ)+1)*(∏ i, Real.log (p i))≤((D:ℝ)+1)*L^r) :
    ∃ S : Finset (Fin r → ℤ), (0 : Fin r → ℤ)∈S ∧
      (∀ v∈S, ∀ i, |(v i:ℝ)|≤L/(2*Real.log (p i))) ∧
      (∀ v∈S, |∑ i, (v i:ℝ)*Real.log (p i)|<L/b^r) ∧
      L^r≤(2*b)^r*((r:ℝ)+1)*(∏ i, Real.log (p i))*S.card ∧
      ∃ z : CoefficientIndex D S → ℤ, z≠0 ∧ univ.gcd z=1 ∧
        (∀ e : Work.BW.AuxEqnIdx r X T,
          ∑ lm, derivativeRow p γ e lm*(z lm:ℚ)=0) ∧
        (∀ lm, |(z lm:ℝ)|≤Real.exp
          (rowHeightBudget D X T G ((r:ℝ)*L/2) (L/b^r)+
            Real.log ((D+1)*S.card))) := by
  have hb0 : 0<b := lt_of_lt_of_le zero_lt_one hb
  have hlog (i : Fin r) : 0<Real.log (p i) :=
    Real.log_pos (by exact_mod_cast (hp i).one_lt)
  obtain ⟨S,hS0,hSb,hSs,hSc⟩ := exists_base_logarithm_slab b hb
    (fun i => Real.log (p i)) (fun i => Real.log (p i)) hL hlog
    (fun i => (abs_of_pos (hlog i)).le)
  simp only [Fintype.card_fin] at hSs hSc
  refine ⟨S,hS0,hSb,hSs,hSc,?_⟩
  let M : Fin r → ℕ := fun i => ⌊L/(2*Real.log (p i))⌋₊
  have hS (v : Fin r → ℤ) (hv : v∈S) (i : Fin r) : |v i|≤(M i:ℤ) :=
    integer_abs_le_nat_floor (v i) (hSb v hv i)
  let C : ℝ := (2*b)^r*((r:ℝ)+1)*(∏ i, Real.log (p i))
  have hC : 0<C := mul_pos (mul_pos (by positivity) (by positivity))
    (prod_pos (fun i _ => hlog i))
  have hcount : 2*((2*X+1)*(T+r).choose r)≤(D+1)*S.card := by
    have hbound : ((2*((2*X+1)*(T+r).choose r):ℕ):ℝ)*C≤
        (((D+1)*S.card:ℕ):ℝ)*C := by
      calc
        _ ≤ ((D:ℝ)+1)*L^r := by
          simpa only [C,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
            mul_assoc] using hcard
        _ ≤ ((D:ℝ)+1)*(C*S.card) :=
          mul_le_mul_of_nonneg_left hSc (by positivity)
        _ = _ := by dsimp [C]; push_cast; ring
    have hh := (mul_le_mul_iff_left₀ hC).mp (by
      simpa only [mul_comm C] using hbound)
    exact_mod_cast hh
  exact exists_integer_slab_kernel hr S hS0 p M (fun i => (hp i).pos) hS γ
    hG hD (by positivity) (by positivity) (fun v hv => hγ v (hSb v hv))
    (prime_radius_logarithmic_budget p hp hL) (fun v hv => (hSs v hv).le) hcount

/-- The base-two specialization of the arbitrary-base slab construction. -/
theorem exists_prime_slab_auxiliary {r D X T : ℕ} (hr : 1≤r)
    (p : Fin r → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (γ : Fin (r-1) → (Fin r → ℤ) → ℤ) {L G : ℝ}
    (hL : 0<L) (hG : 1≤G) (hD : (D:ℝ)≤G)
    (hγ : ∀ v : Fin r → ℤ,
      (∀ i, |(v i:ℝ)|≤L/(2*Real.log (p i))) →
      ∀ j, |(γ j v:ℝ)|≤G)
    (hcard : (2:ℝ)*(2*(X:ℝ)+1)*((T+r).choose r:ℝ)*
      (4:ℝ)^r*((r:ℝ)+1)*(∏ i, Real.log (p i))≤((D:ℝ)+1)*L^r) :
    ∃ S : Finset (Fin r → ℤ), (0 : Fin r → ℤ)∈S ∧
      (∀ v∈S, ∀ i, |(v i:ℝ)|≤L/(2*Real.log (p i))) ∧
      (∀ v∈S, |∑ i, (v i:ℝ)*Real.log (p i)|<L/(2:ℝ)^r) ∧
      L^r≤(4:ℝ)^r*((r:ℝ)+1)*(∏ i, Real.log (p i))*S.card ∧
      ∃ z : CoefficientIndex D S → ℤ, z≠0 ∧ univ.gcd z=1 ∧
        (∀ e : Work.BW.AuxEqnIdx r X T,
          ∑ lm, derivativeRow p γ e lm*(z lm:ℚ)=0) ∧
        (∀ lm, |(z lm:ℝ)|≤Real.exp
          (rowHeightBudget D X T G ((r:ℝ)*L/2) (L/(2:ℝ)^r)+
            Real.log ((D+1)*S.card))) := by
  have hh := exists_prime_slab_auxiliary_base hr 2 (by norm_num) p hp γ hL hG hD hγ
    (by norm_num only [show (2:ℝ)*2=4 by norm_num]; exact hcard)
  norm_num only [show (2:ℝ)*2=4 by norm_num] at hh
  exact hh

end Laguerre.Slab
