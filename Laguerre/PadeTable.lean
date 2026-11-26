import Laguerre.PadeTail
import Laguerre.GaloisTransport
import Mathlib.Algebra.Group.Irreducible.Lemmas

/-!
# The normalized exponential Padé table

The explicit numerator and denominator have constant term one, the stated
degrees, and the correct Taylor jet.  The uniform arithmetic conclusion
for `H` then gives both assertions of the paper's Padé corollary, including
alternating containment for the actual root actions.
-/

noncomputable section
namespace Laguerre
open Polynomial

/-- The numerator of the normalized exponential Padé approximant `[a/b]`. -/
def padeNumerator (a b : ℕ) : ℚ[X] :=
  C ((b.factorial:ℚ)/(a+b).factorial) * H a ((b:ℚ)+1)

/-- The denominator of the normalized exponential Padé approximant `[a/b]`. -/
def padeDenominator (a b : ℕ) : ℚ[X] :=
  C ((a.factorial:ℚ)/(a+b).factorial) * (H b ((a:ℚ)+1)).comp (-X)

private theorem factorial_scale_ne_zero (a b : ℕ) :
    (a.factorial:ℚ)/(a+b).factorial≠0 := by positivity

private theorem factorial_mul_rising (a b : ℕ) :
    (b.factorial:ℚ)*rising ((b:ℚ)+1) a=(a+b).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [rising_succ,←mul_assoc,ih,
      show a+1+b=(a+b)+1 by omega,Nat.factorial_succ]
    push_cast
    ring

@[simp] theorem padeNumerator_zero (a b : ℕ) : (padeNumerator a b).eval 0=1 := by
  simp only [padeNumerator,eval_mul,eval_C,eval_zero_H]
  rw [div_mul_eq_mul_div,factorial_mul_rising,div_self (by positivity)]

@[simp] theorem padeDenominator_zero (a b : ℕ) : (padeDenominator a b).eval 0=1 := by
  simp only [padeDenominator,eval_mul,eval_C,eval_comp,eval_neg,eval_X,neg_zero,eval_zero_H]
  rw [div_mul_eq_mul_div,factorial_mul_rising,Nat.add_comm b a,
    div_self (by positivity)]

@[simp] theorem padeNumerator_natDegree (a b : ℕ) : (padeNumerator a b).natDegree=a := by
  rw [padeNumerator,natDegree_C_mul (by positivity),natDegree_H]

@[simp] theorem padeDenominator_natDegree (a b : ℕ) : (padeDenominator a b).natDegree=b := by
  rw [padeDenominator,natDegree_C_mul (factorial_scale_ne_zero a b)]
  simp [natDegree_comp]

/-- The normalized pair has the defining Taylor contact of order `a+b+1`.
The assertion is an exact polynomial divisibility, so it covers all finite
jets without an analytic big-O convention. -/
theorem padeTable_jet (a b : ℕ) :
    X^(a+b+1) ∣ padeDenominator a b*expTaylor ℚ (a+b)-padeNumerator a b := by
  let c : ℚ := (a.factorial*b.factorial:ℚ)/(a+b).factorial
  have hc₁ : c*(b.factorial:ℚ)⁻¹=(a.factorial:ℚ)/(a+b).factorial := by
    dsimp [c]
    field_simp
  have hc₂ : c*(a.factorial:ℚ)⁻¹=(b.factorial:ℚ)/(a+b).factorial := by
    dsimp [c]
    field_simp
  have heq : padeDenominator a b*expTaylor ℚ (a+b)-padeNumerator a b =
      C c*padeResidual b a := by
    change C ((a.factorial:ℚ)/(a+b).factorial)*(H b ((a:ℚ)+1)).comp (-X)*
      expTaylor ℚ (a+b)-C ((b.factorial:ℚ)/(a+b).factorial)*H a ((b:ℚ)+1) =
      C c*(((C (b.factorial:ℚ)⁻¹*H b ((a:ℚ)+1)).comp (-X))*
        expTaylor ℚ (b+a)-C (a.factorial:ℚ)⁻¹*H a ((b:ℚ)+1))
    simp only [mul_comp,C_comp,mul_sub,←mul_assoc,←C_mul,hc₁,hc₂,Nat.add_comm b a]
  rw [heq]
  apply dvd_mul_of_dvd_right
  simpa only [Nat.add_comm b a] using padeResidual_jet b a

/-- Scalar multiplication by a unit preserves irreducibility. -/
theorem irreducible_C_mul_of_ne_zero {p : ℚ[X]} {c : ℚ} (hc : c≠0)
    (hp : Irreducible p) : Irreducible (C c*p) :=
  (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr hc).map C)).mpr hp

/-- Reflection is an automorphism of the polynomial algebra. -/
theorem irreducible_comp_neg_X {p : ℚ[X]} (hp : Irreducible p) :
    Irreducible (p.comp (-X)) := by
  let e : ℚ[X] ≃ₐ[ℚ] ℚ[X] := algEquivOfCompEqX (-X) (-X) (by simp) (by simp)
  exact (MulEquiv.irreducible_iff e).mpr hp

/-- The numerator assertion of Corollary 1.4 follows from exactly the
same degree threshold as Theorem 1.1, for every denominator degree. -/
theorem padeNumerator_uniform {N : ℕ} (hN : UniformFrom N) {a b : ℕ} (ha : N≤a) :
    Irreducible (padeNumerator a b) ∧ ContainsAlternating (padeNumerator a b) := by
  obtain ⟨hi,hg⟩ := hN a (b+1) ha (Nat.succ_pos b)
  have hi' : Irreducible (H a ((b:ℚ)+1)) := by simpa only [Nat.cast_add,Nat.cast_one] using hi
  have hg' : ContainsAlternating (H a ((b:ℚ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hg
  exact ⟨irreducible_C_mul_of_ne_zero (by positivity) hi',
    containsAlternating_C_mul (by positivity) hg'⟩

/-- The denominator assertion of Corollary 1.4 includes the actual Galois
root action after reflection and normalization. -/
theorem padeDenominator_uniform {N : ℕ} (hN : UniformFrom N) {a b : ℕ} (hb : N≤b) :
    Irreducible (padeDenominator a b) ∧ ContainsAlternating (padeDenominator a b) := by
  obtain ⟨hi,hg⟩ := hN b (a+1) hb (Nat.succ_pos a)
  have hi' : Irreducible (H b ((a:ℚ)+1)) := by simpa only [Nat.cast_add,Nat.cast_one] using hi
  have hg' : ContainsAlternating (H b ((a:ℚ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hg
  exact ⟨irreducible_C_mul_of_ne_zero (factorial_scale_ne_zero a b)
      (irreducible_comp_neg_X hi'),
    containsAlternating_C_mul (factorial_scale_ne_zero a b)
      (containsAlternating_comp_neg_X hg')⟩

/-- Both parts of the Padé-table corollary, uniformly in the other index.
The only hypothesis is the uniform arithmetic statement for `H`. -/
theorem padeTable_uniform {N : ℕ} (hN : UniformFrom N) :
    (∀ a b : ℕ, N≤a → Irreducible (padeNumerator a b) ∧
      ContainsAlternating (padeNumerator a b)) ∧
    (∀ a b : ℕ, N≤b → Irreducible (padeDenominator a b) ∧
      ContainsAlternating (padeDenominator a b)) :=
  ⟨fun _ _ ha => padeNumerator_uniform hN ha,
    fun _ _ hb => padeDenominator_uniform hN hb⟩

end Laguerre
