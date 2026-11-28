/-
Baker–Wüstholz proof closure from SkidanovAlex/leaneval-deepseek,
commit 896822d055dbaee35de1ca04cf46c2bf203000c9.
Apache-2.0; see LICENSE and NOTICE in this directory.
This file is a deterministically recorded Lean4.33.1 backport.
See provenance.json for original hashes and explicit compatibility changes.
-/
module
public import BakerWustholz.RationalLogHeights
@[expose] public section

/-!
A checked interface between the literal degree-one Baker–Wüstholz theorem
and the real positive-rational eight-term estimate. The logarithmic theorem
is an explicit premise here. `RationalEight.lean` must supply the completed
upstream proof; this interface alone does not assert that theorem.
-/

noncomputable section
namespace LaguerreBWRational
open scoped BigOperators

/-- The literal upstream statement restricted to the rational number field. -/
def LiteralRationalBakerWustholz : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ α : Fin n → ℚ, (∀ i, α i ≠ 0) →
    ∀ c : Fin n → ℤ, ∀ N : ℕ, 2 ≤ N → (∀ i, (c i).natAbs ≤ N) →
    (∑ i, (c i : ℂ) * Complex.log (α i : ℂ)) ≠ 0 →
    Real.log ‖∑ i, (c i : ℂ) * Complex.log (α i : ℂ)‖ ≥
      -(rationalBWConstant n * max (Real.log N) 1 *
        ∏ i, rationalModifiedHeight (α i))

theorem fixed_eight_of_literal_baker_wustholz
    (hBW : LiteralRationalBakerWustholz)
    {ι : Type} [Fintype ι] (ht : Fintype.card ι ≤ 8)
    (a b : ι → ℕ) (c : ι → ℤ) (A : ι → ℝ) (B : ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : ∀ i, Real.log (a i) ≤ A i ∧ Real.log (b i) ≤ A i ∧ 1 ≤ A i)
    (hB : 1 ≤ B) (hc : ∀ i, |(c i : ℝ)| ≤ B)
    (hne : (∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))) ≠ 0) :
    -((2 : ℝ)^128 * (∏ i, A i) * (1 + Real.log B)) <
      Real.log |∑ i, (c i : ℝ) * (Real.log (a i) - Real.log (b i))| := by
  have h := fixed_eight_of_baker_wustholz_fintype hBW ht a b c A B ha hb hA hB hc hne
  have hprod : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => by linarith [(hA i).2.2])
  have hlog : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB]
  exact (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right fixedEightConstant_le_two_pow hprod) hlog)).trans_lt h

#print axioms fixed_eight_of_literal_baker_wustholz
end LaguerreBWRational
