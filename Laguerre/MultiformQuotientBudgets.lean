import Laguerre.MultiformReducedSystem

/-!
# Exponential budgets for quotient coefficients and reconstructed forms.

These estimates retain the literal coefficient and height data of the reduced
rational system used in the simultaneous logarithm rank induction.
-/

noncomputable section
namespace Laguerre.Multiform
open Finset
open scoped Classical

/-- A fixed real constant is bounded by a convenient exponential envelope. -/
theorem constant_le_exp_mul {a h : ℝ} (ha : 0≤a) (hh : 1≤h) : a≤Real.exp (a*h) := by
  have hm := mul_le_mul_of_nonneg_left hh ha
  have he := Real.add_one_le_exp (a*h)
  nlinarith only [hm,he]

/-- Exponential envelope for a height product with one extra parameter factor. -/
theorem height_product_exponential_envelope {r d : ℕ} (hd : d≤r)
    {V C H h J : ℝ} (hV : V≤C*h*H^d) (hC : 0≤C) (hH : 0<H)
    (hh : 1≤h) (hJ : 0≤J) (hlogH : Real.log H≤J*h) :
    V≤Real.exp ((C+1+(r : ℝ)*J)*h) := by
  have hc := constant_le_exp_mul hC hh
  have hh0 : 0≤h := by linarith
  have heh : h≤Real.exp h := by linarith [Real.add_one_le_exp h]
  have hp : H^d≤Real.exp ((r : ℝ)*J*h) := by
    rw [←Real.exp_log hH,←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hdR : (d : ℝ)≤r := by exact_mod_cast hd
    have hmul := mul_le_mul_of_nonneg_left hlogH (Nat.cast_nonneg d)
    have hmul' := mul_le_mul_of_nonneg_right hdR (show 0≤J*h by positivity)
    nlinarith only [hmul,hmul']
  apply hV.trans
  calc
    _ ≤ Real.exp (C*h)*Real.exp h*Real.exp ((r : ℝ)*J*h) :=
      mul_le_mul (mul_le_mul hc heh hh0 (Real.exp_pos _).le) hp (pow_pos hH _).le (by positivity)
    _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring

/-- A uniform exponential coefficient for the annihilator basis. -/
def quotientCoefficientExponent (r : ℕ) (K : ℝ) : ℝ :=
  (r.factorial : ℝ)+(r : ℝ)*((r : ℝ)+2*K)

/-- One rank-dependent budget controls both the new coefficient logarithm
and amplification of the original small forms. -/
def quotientBudget (r : ℕ) (K : ℝ) : ℝ :=
  quotientCoefficientExponent r K+K+(r.factorial : ℝ)+4*r+4

theorem quotient_coefficient_exponential_bound {r ell : ℕ} (hell : ell≤r)
    {W V h K : ℝ} (hW : 0≤W) (hV : 0≤V) (hh : 1≤h) (hK : 0≤K)
    (hWb : W≤Real.exp (K*h)) (hVb : V≤Real.exp (K*h)) :
    quotientCoefficientBound r ell W V≤Real.exp (quotientCoefficientExponent r K*h) := by
  have hh0 : 0≤h := by linarith
  have hr : (r : ℝ)≤Real.exp ((r : ℝ)*h) := constant_le_exp_mul (Nat.cast_nonneg r) hh
  have hbase : max 1 ((r : ℝ)*W*V)≤Real.exp (((r : ℝ)+2*K)*h) := by
    apply max_le (Real.one_le_exp_iff.mpr (by positivity))
    calc
      _ ≤ Real.exp ((r : ℝ)*h)*Real.exp (K*h)*Real.exp (K*h) :=
        mul_le_mul (mul_le_mul hr hWb hW (Real.exp_pos _).le) hVb hV (by positivity)
      _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
  have hfac : (ell.factorial : ℝ)≤Real.exp ((r.factorial : ℝ)*h) := by
    apply le_trans (show (ell.factorial : ℝ)≤r.factorial by exact_mod_cast Nat.factorial_le hell)
    exact constant_le_exp_mul (Nat.cast_nonneg _) hh
  have hp : (max 1 ((r : ℝ)*W*V))^ell≤Real.exp ((r : ℝ)*((r : ℝ)+2*K)*h) := by
    apply le_trans (pow_le_pow_left₀ (by positivity) hbase ell)
    rw [←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hellR : (ell : ℝ)≤r := by exact_mod_cast hell
    have he := mul_le_mul_of_nonneg_right hellR (show 0≤((r : ℝ)+2*K)*h by positivity)
    nlinarith only [he]
  unfold quotientCoefficientBound quotientCoefficientExponent
  calc
    _ ≤ Real.exp ((r.factorial : ℝ)*h)*Real.exp ((r : ℝ)*((r : ℝ)+2*K)*h) :=
      mul_le_mul hfac hp (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

theorem quotient_exponential_budgets {r ell t ρ : ℕ}
    (hell : ell≤r) (ht : t≤r) (hρ : ρ≤r)
    {B W V h K : ℝ} (hB : 0≤B) (hW : 0≤W) (hV : 1≤V)
    (hh : 1≤h) (hK : 0≤K)
    (hBb : B≤Real.exp h) (hWb : W≤Real.exp (K*h)) (hVb : V≤Real.exp (K*h)) :
    let G := quotientCoefficientBound r ell W V
    Real.log ((max 4 G)*V)≤quotientBudget r K*h ∧
      quotientFormLoss t ρ B G V≤Real.exp (quotientBudget r K*h) := by
  let G := quotientCoefficientBound r ell W V
  let Q := quotientCoefficientExponent r K
  have hh0 : 0≤h := by linarith
  have hV0 : 0≤V := by linarith
  have hQ : 0≤Q := by unfold Q quotientCoefficientExponent; positivity
  have hG : 0≤G := by unfold G quotientCoefficientBound; positivity
  have hGb : G≤Real.exp (Q*h) := quotient_coefficient_exponential_bound hell hW hV0 hh hK hWb hVb
  have hmax : max 4 G≤Real.exp ((Q+4)*h) := by
    apply max_le
    · apply (constant_le_exp_mul (by norm_num : (0 : ℝ)≤4) hh).trans
      exact Real.exp_le_exp.mpr (by nlinarith)
    · apply hGb.trans
      exact Real.exp_le_exp.mpr (by nlinarith)
  have hbudget : Q+4+K≤quotientBudget r K := by
    unfold quotientBudget Q
    have hf : (0 : ℝ)≤r.factorial := Nat.cast_nonneg _
    have hr : (0 : ℝ)≤r := Nat.cast_nonneg _
    linarith
  constructor
  · have hpos : 0<(max 4 G)*V := mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by linarith)
    apply (Real.log_le_iff_le_exp hpos).mpr
    calc
      _ ≤ Real.exp ((Q+4)*h)*Real.exp (K*h) := mul_le_mul hmax hVb hV0 (Real.exp_pos _).le
      _ = Real.exp ((Q+4+K)*h) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hbudget hh0)
  · have hnat (n : ℕ) (hn : n≤r) : (n : ℝ)≤Real.exp ((r : ℝ)*h) :=
      (by exact_mod_cast hn : (n : ℝ)≤r).trans (constant_le_exp_mul (Nat.cast_nonneg r) hh)
    have hfac : (t.factorial : ℝ)≤Real.exp ((r.factorial : ℝ)*h) :=
      (by exact_mod_cast Nat.factorial_le ht : (t.factorial : ℝ)≤r.factorial).trans
        (constant_le_exp_mul (Nat.cast_nonneg _) hh)
    have hp : B^t≤Real.exp ((r : ℝ)*h) := by
      apply le_trans (pow_le_pow_left₀ hB hBb t)
      rw [←Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hh0)
    unfold quotientFormLoss
    calc
      _ ≤ Real.exp ((r : ℝ)*h)*(Real.exp ((r : ℝ)*h)*Real.exp ((r.factorial : ℝ)*h)*
          Real.exp ((r : ℝ)*h)*(Real.exp ((r : ℝ)*h)*Real.exp (Q*h)*Real.exp (K*h))) := by
        apply mul_le_mul (hnat t ht) _ (by positivity) (Real.exp_pos _).le
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact mul_le_mul (mul_le_mul (hnat t ht) hfac (by positivity) (Real.exp_pos _).le)
            hp (by positivity) (by positivity)
        · exact mul_le_mul (mul_le_mul (hnat ρ hρ) hGb hG (Real.exp_pos _).le) hVb hV0 (by positivity)
      _ = Real.exp ((4*(r : ℝ)+(r.factorial : ℝ)+Q+K)*h) := by
        simp only [←Real.exp_add]
        congr 1
        ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        unfold quotientBudget Q
        nlinarith

end Laguerre.Multiform
