import Laguerre.ImaginaryHeightPower
import Laguerre.HermitePositiveNodes

/-!
# Finite Hermite interpolation interfaces for imaginary block heights

The imaginary quadratic height argument reduces to bounded integer
coefficient arrays satisfying finitely many jet equations. The nodes and
actual analytic branches on a common numerical disk are constructed here.
The interpolation interfaces are independent of the positive integral
parameter and of Galois blocks.

The later `HermiteOddJetRank` module proves
`Laguerre.coarseIntegralHermiteJetInterpolation`, with the sixth-power
coefficient-height budget. That theorem uses the proved finite matrix
surjectivity and bounded integral lifts; the common disk alone does not
establish those facts. The stronger fourth-power proposition
`BoundedIntegralHermiteJetInterpolation`, matching the manuscript's budget,
remains an explicit hypothesis in its dedicated interface below.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex

/-- A finite integral interpolation assertion with a specified exponent
in its coefficient-height budget. Every analytic function appearing here is
an actual branch of the explicitly defined scaled Laguerre polynomial.
Only integer arrays, one common nonzero integer multiplier, their size,
and finitely many normalized Taylor coefficients are requested. -/
def BoundedIntegralHermiteJetInterpolationAtExponent (e : ℕ) : Prop :=
  ∀ n b : ℕ, 2 ≤ b → n = 2*b →
    ∀ (node : Fin b → ℝ), StrictMono node → (∀ j, 0 < node j) →
      (∀ j, Hermite.hermiteValue ((node j : ℂ) * I) n = 0) →
      ∀ f : (j : Fin b) → HermiteDiskBranch n ((node j : ℂ) * I),
        ∃ (P : Fin b → Interpolation.WeightedJetPolynomial n (2*n^2))
          (c : ℤ), c ≠ 0 ∧
          (∀ k i j, |((P k).coefficient i j : ℝ)| ≤
            Real.exp (80*(n : ℝ)^e*Real.log n)) ∧
          (∀ k j ℓ, ℓ < 2*n^2 → Odd ℓ →
            iteratedDeriv ℓ ((P k).clearedOdd (f j).value) 0 = 0) ∧
          (∀ k j,
            iteratedDeriv (2*n^2+1) ((P k).clearedOdd (f j).value) 0 /
              ((2*n^2+1).factorial : ℂ) =
                (c : ℂ)*((node j : ℂ)*I)^(2*k.val+1))

/-- The original fourth-power coefficient budget from the manuscript. -/
abbrev BoundedIntegralHermiteJetInterpolation : Prop :=
  BoundedIntegralHermiteJetInterpolationAtExponent 4

/-- A sixth-power budget suffices for the uniform theorem and permits
direct integral lifting of the full odd-jet matrix. -/
abbrev CoarseIntegralHermiteJetInterpolation : Prop :=
  BoundedIntegralHermiteJetInterpolationAtExponent 6

/-- Construct the nodes and the common-disk analytic branches, and use
only the finite interpolation assertion to obtain the original height
bound for every actual imaginary quadratic block. -/
theorem RootBlock.imaginary_block_height_of_bounded_hermite_interpolation_exponent
    {e : ℕ} (he : 4 ≤ e)
    (hJets : BoundedIntegralHermiteJetInterpolationAtExponent e) {n s : ℕ}
    (hs : 0 < s) (hf : Irreducible (H n (s : ℚ)))
    (B : RootBlock (H n (s : ℚ))) (hc : B.count = 2)
    (him : ¬ B.HasRealEmbedding) :
    Real.log s < 1000*(n : ℝ)^e*Real.log n := by
  classical
  have hn : n = 2*B.size := by
    have h := B.size_mul_count hf
    simpa only [hc, natDegree_H, Nat.mul_comm] using h.symm
  obtain ⟨node, hmono, hpos, hroots, _⟩ := Hermite.exists_ordered_positive_nodes B.size
  have hpositive : 0 < n := by have := B.size_ge_two; omega
  have hroots' : ∀ j, Hermite.hermiteValue ((node j : ℂ)*I) n = 0 := by
    simpa only [hn] using hroots
  let f : (j : Fin B.size) → HermiteDiskBranch n ((node j : ℂ)*I) :=
    fun j => Classical.choice (exists_hermiteDiskBranch hpositive (hroots' j))
  obtain ⟨P, c, hc₀, hheight, hcancel, htarget⟩ :=
    hJets n B.size B.size_ge_two hn node hmono hpos hroots' f
  exact B.imaginary_block_height_of_finite_polynomial_jets_of_exponent he hs hf hc him
    node hpos hmono.injective hroots' f P c hc₀ hheight hcancel htarget

/-- The original imaginary block height follows from the fourth-power
finite interpolation statement. -/
theorem RootBlock.imaginary_block_height_of_bounded_hermite_interpolation
    (hJets : BoundedIntegralHermiteJetInterpolation) {n s : ℕ}
    (hs : 0 < s) (hf : Irreducible (H n (s : ℚ)))
    (B : RootBlock (H n (s : ℚ))) (hc : B.count = 2)
    (him : ¬ B.HasRealEmbedding) :
    Real.log s < 1000*(n : ℝ)^4*Real.log n := by
  classical
  have hn : n = 2*B.size := by
    have h := B.size_mul_count hf
    simpa only [hc, natDegree_H, Nat.mul_comm] using h.symm
  obtain ⟨node, hmono, hpos, hroots, _⟩ := Hermite.exists_ordered_positive_nodes B.size
  have hpositive : 0 < n := by have := B.size_ge_two; omega
  have hroots' : ∀ j, Hermite.hermiteValue ((node j : ℂ)*I) n = 0 := by
    simpa only [hn] using hroots
  let f : (j : Fin B.size) → HermiteDiskBranch n ((node j : ℂ)*I) :=
    fun j => Classical.choice (exists_hermiteDiskBranch hpositive (hroots' j))
  obtain ⟨P, c, hc₀, hheight, hcancel, htarget⟩ :=
    hJets n B.size B.size_ge_two hn node hmono hpos hroots' f
  exact B.imaginary_block_height_of_finite_polynomial_jets hs hf hc him
    node hpos hmono.injective hroots' f P c hc₀ hheight hcancel htarget

end Laguerre
