import Laguerre.NearbySimultaneousData

/-!
# The literal rational simultaneous logarithmic-form input

This is the degree-one, positive-rational specialization of the estimate
stated in C. L. Stewart, "On heights of multiplicatively dependent
algebraic numbers", Acta Arithmetica 133 (2008), Lemma 1, p. 103.
Stewart attributes the result to Loxton.

The input below is a proposition, not an axiom or a proved lower bound.
Its quantifiers, coefficient heights, rank requirement, and dependence
on the product of the individual logarithmic heights are explicit.
The subsequent reduction from this input to the weighted-powers
estimate is an ordinary theorem with this proposition as a hypothesis.
-/

noncomputable section
namespace Laguerre
open Finset Real

/-- Polynomial height of a rational number: the maximum of its reduced
absolute numerator and positive denominator. -/
def rationalPolynomialHeight (q:ℚ) : ℝ := max |(q.num:ℝ)| (q.den:ℝ)

/-- The positive-rational, field-degree-one specialization of the
simultaneous logarithmic-form theorem quoted by Stewart. The natural
number `t` is the number of independent forms, and `r` is the number of
multiplicatively independent bases. This estimate remains unproved in
this repository. -/
def SimultaneousRationalLogarithmLowerBound : Prop :=
  ∀r t:ℕ,2≤r→1≤t→∀α:Fin r→ℚ,(∀j,0<α j)→
    LinearIndependent ℚ (fun j=>Real.log (α j:ℝ))→
    ∀b:Fin t→Fin r→ℚ,LinearIndependent ℚ b→
    ∀A:Fin r→ℝ,∀B:ℝ,(∀j,4≤A j)→4≤B→
    (∀j,rationalPolynomialHeight (α j)≤A j)→
    (∀i j,rationalPolynomialHeight (b i j)≤B)→
    let Ω:=∏j,Real.log (A j)
    ∃i:Fin t,
      Real.exp (-((16*(r:ℝ))^(200*r)*(Ω*Real.log Ω)^(1/(t:ℝ))*Real.log (B*Ω)))<
        |∑j,(b i j:ℝ)*Real.log (α j:ℝ)|

theorem rationalPolynomialHeight_natCast (a:ℕ) (ha:0<a) :
    rationalPolynomialHeight (a:ℚ)=(a:ℝ) := by
  simp only [rationalPolynomialHeight,Rat.num_natCast,Rat.den_natCast,
    Int.cast_natCast,Nat.cast_one]
  rw [abs_of_nonneg (Nat.cast_nonneg a : (0:ℝ)≤a)]
  exact max_eq_left (by exact_mod_cast ha)

end Laguerre
