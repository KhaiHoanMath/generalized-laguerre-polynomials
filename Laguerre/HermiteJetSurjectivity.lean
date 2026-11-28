import Laguerre.HermiteFullJetLifts
import Laguerre.HermiteJetHeights
import Laguerre.HermiteJetVector
import Laguerre.ImaginaryJetInput

/-!
# Bounded integral jets from the concrete finite rank assertion

The common representatives, their denominators and coefficient heights,
the adjugate lifts, the supported weighted polynomials, and their actual
analytic jets are all constructed. This file defines the concrete rank
proposition and proves the quantitative reduction from it.

The later `HermiteOddJetRank` module proves
`Laguerre.hermiteOddJetSurjectivity`, using finite coefficient duality and a symmetric
pair-product obstruction at infinity. No residue or Riemann--Roch premise
is required. The resulting unconditional integral interpolation theorem
has the sixth-power coefficient-height budget; the stronger fourth-power
budget is a separate assertion.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Matrix
open Interpolation
open scoped Classical

/-- The qualitative rank assertion for the concrete full odd
Hermite jet matrix, proved in the later `HermiteOddJetRank` module. Its
coefficients are actual common representatives of the Taylor coefficients,
with the fixed denominator constructed in
`HermiteJetDenominator`. No numerical bound is requested here. -/
def HermiteOddJetSurjectivity : Prop :=
  ∀ n b : ℕ, 2 ≤ b → n = 2*b →
    ∀ z : Fin n → ℂ, Function.Injective z →
      (∀ i, Hermite.hermiteValue (z i) n = 0) →
      (∀ i, ∃ r, z r = -z i) →
      ∀ f : (i : Fin n) → HermiteDiskBranch n (z i),
      ∀ P : Fin n → Fin (2*n^2+2) → ℤ[X],
        (∀ j k, (P j k).natDegree < n) →
        (∀ j k i, aeval (z i) (P j k) =
          (hermiteJetDenominator n : ℂ)*(f i).powerCoefficient j.val k.val) →
        Function.Surjective (fullOddJetRationalMatrix n b P).mulVec

/-- Every quantitative and analytic requirement of the coarser finite
interpolation assertion follows from the qualitative full-matrix rank.
The positive branches supplied by that assertion are included unchanged
in a complete reflected family of actual branches. -/
theorem coarseIntegralHermiteJetInterpolation_of_surjectivity
    (hRank : HermiteOddJetSurjectivity) : CoarseIntegralHermiteJetInterpolation := by
  intro n b hb hn₂ node hmono hpos hroots f
  have hn : 4 ≤ n := by omega
  have hn0 : 0 < n := by omega
  let e : (Fin b ⊕ Fin b) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : b+b=n))
  let zz : Fin b ⊕ Fin b → ℂ :=
    Sum.elim (fun j => (node j : ℂ)*I) (fun j => -((node j : ℂ)*I))
  let gg : (a : Fin b ⊕ Fin b) → HermiteDiskBranch n (zz a) :=
    fun a => match a with
      | Sum.inl j => f j
      | Sum.inr j => (f j).reflected
  have hzz : Function.Injective zz := by
    intro a b he
    rcases a with a | a <;> rcases b with b | b
    · congr 1
      apply hmono.injective
      simpa [zz] using congrArg Complex.im he
    · have hh := congrArg Complex.im he
      simp [zz] at hh
      linarith [hpos a, hpos b]
    · have hh := congrArg Complex.im he
      simp [zz] at hh
      linarith [hpos a, hpos b]
    · congr 1
      apply hmono.injective
      simpa [zz] using congrArg Complex.im he
  let z : Fin n → ℂ := zz ∘ e.symm
  let g : (i : Fin n) → HermiteDiskBranch n (z i) := fun i => gg (e.symm i)
  have hz : ∀ i, Hermite.hermiteValue (z i) n = 0 := by
    intro i
    rcases h : e.symm i with j | j
    · simpa [z, h, zz] using hroots j
    · simp [z, h, zz, Hermite.hermiteValue_neg, hroots]
  have hinj : Function.Injective z := hzz.comp e.symm.injective
  have hpair : ∀ i, ∃ r, z r = -z i := by
    intro i
    rcases h : e.symm i with j | j
    · exact ⟨e (Sum.inr j), by simp [z, h, zz]⟩
    · exact ⟨e (Sum.inl j), by simp [z, h, zz]⟩
  obtain ⟨P, hdegree, heval, hheight⟩ :=
    exists_bounded_integral_hermite_jet_representatives hn z hinj hz g
  let J := fullOddJetRationalMatrix n b P
  let A := fullOddJetIntegerMatrix n b P
  have hJ : Function.Surjective J.mulVec :=
    hRank n b hb hn₂ z hinj hz hpair g P hdegree heval
  obtain ⟨c, V, hc, hV, hrow⟩ := bounded_full_jet_lifts_fintype hn
    (by simpa using fullOddJet_row_count hn0 hn₂) J A hJ
    (fun i j => (fullOddJetRationalMatrix_scale n b P i j).symm)
    (fullOddJetIntegerMatrix_bound n b P (Real.exp_pos _).le hheight)
  let last : Fin (n^2+1) := ⟨n^2, by omega⟩
  let x : Fin b → (Fin n × Fin (2*n^2+1)) → ℤ := fun k col => V col (last, k)
  let W : Fin b → WeightedJetPolynomial n (2*n^2) :=
    fun k => weightedJetPolynomialOfVector (x k)
  have heven : ∀ r i j a, Even a →
      (fullJetColumnPolynomial P i j (fullOddJetIndex n r)).coeff a = 0 := by
    intro r i j a ha
    exact fullJetColumnPolynomial_even_coeff_zero hn0 (even_two_mul _)
      z hinj hpair g P hdegree (hermiteJetDenominator n : ℂ) heval i j
      (fullOddJetIndex n r) ⟨r.val, by simp [fullOddJetIndex]⟩ ha
  have hpositive (j : Fin b) : ∀ i k,
      aeval ((node j : ℂ)*I) (P i k) =
        ((hermiteJetDenominator n : ℤ) : ℂ)*(f j).powerCoefficient i.val k.val := by
    intro i k
    have h := heval i k (e (Sum.inl j))
    dsimp only [g, z, Function.comp_apply] at h
    rw [e.symm_apply_apply] at h
    simpa [gg, zz] using h
  have hconditions (k j : Fin b) := fullJet_vector_jet_conditions hn₂ P hdegree
    (x k) k heven (f j) (hermiteJetDenominator n : ℤ) c
    (by exact_mod_cast (hermiteJetDenominator_pos n).ne') (hpositive j)
    (fun a => hrow a (last, k))
  refine ⟨W, c, hc, ?_, ?_, ?_⟩
  · intro k i j
    have h := weightedJetPolynomialOfVector_bound (x k) (Real.exp_pos _).le
      (fun a => hV a (last, k)) i j
    apply h.trans
    apply Real.exp_le_exp.mpr
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) 6) hlog]
  · intro k j
    exact (hconditions k j).1
  · intro k j
    exact (hconditions k j).2

end Laguerre
