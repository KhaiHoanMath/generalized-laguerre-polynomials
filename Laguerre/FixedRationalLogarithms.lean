import Laguerre.MatveevRational

/-!
# A fixed-rank logarithmic input for the Galois arguments

The block-height and primitive-action arguments use at most eight rational
logarithms. Their proofs need an absolute coefficient, but do not need the
varying-rank dependence of Matveev's theorem. This interface records the
smaller obligation separately and keeps the coefficient visible.

This file proves the specialization from the existing Matveev interface.
It does not assert an unconditional logarithmic-form estimate.
-/

noncomputable section
namespace Laguerre
open Finset Real

/-- A uniform lower bound for at most eight rational logarithms. The
positive integer `C` is supplied separately when a consequence needs it;
all bases, heights, coefficients, and coefficient cutoffs remain quantified. -/
def FixedEightRationalLogarithmEstimate (C : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (a b : ι → ℕ) (c : ι → ℤ)
    (A : ι → ℝ) (B : ℝ),
    Fintype.card ι ≤ 8 →
    (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i ∧ 1 ≤ A i) →
    1 ≤ B → (∀ i, |(c i : ℝ)| ≤ B) →
    (∑ i, (c i : ℝ)*(Real.log (a i)-Real.log (b i))) ≠ 0 →
      -((C : ℝ)*(∏ i, A i)*(1+Real.log B)) <
        Real.log |∑ i, (c i : ℝ)*(Real.log (a i)-Real.log (b i))|

/-- Matveev supplies the fixed-rank interface with its existing explicit
coefficient. Downstream Galois arguments may instead use any proved
instance with a larger absolute coefficient. -/
theorem MatveevRationalEstimate.fixedEight (h : MatveevRationalEstimate) :
    FixedEightRationalLogarithmEstimate (2^68) := by
  intro ι _ a b c A B ht ha hb hA hB hc hne
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    h.eight a b c A B ht ha hb hA hB hc hne

/-- Enlarging the absolute coefficient preserves the estimate. -/
theorem FixedEightRationalLogarithmEstimate.mono {C D : ℕ}
    (h : FixedEightRationalLogarithmEstimate C) (hCD : C ≤ D) :
    FixedEightRationalLogarithmEstimate D := by
  intro ι _ a b c A B ht ha hb hA hB hc hne
  have hprod : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => by linarith [(hA i).2.2])
  have hlog : 0 ≤ 1+Real.log B := by linarith [Real.log_nonneg hB]
  have hcoeff : (C : ℝ) ≤ D := by exact_mod_cast hCD
  have hbound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff hprod) hlog
  exact (neg_le_neg hbound).trans_lt (h ι a b c A B ht ha hb hA hB hc hne)

end Laguerre
