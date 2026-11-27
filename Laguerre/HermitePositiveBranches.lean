import Laguerre.HermitePositiveNodes
import Laguerre.HermiteCoverage
import Laguerre.ImaginaryBlockTrace

/-!+# Actual positive Hermite branches and conjugate pairs

The ordered positive Hermite nodes determine a simultaneous finite family
of analytic scaled Laguerre root germs. For sufficiently small positive
real scaling parameters, undoing the scaling gives distinct upper roots,
and reflection gives their actual complex conjugates.

This construction is qualitative: it makes no claim about an explicit
common radius or a uniform coefficient bound for the integral odd jets.
-/

noncomputable section
namespace Laguerre

open Polynomial Complex Filter Set
open scoped Topology

/-- The odd-part value of an integer polynomial on an uncentered Hermite
branch. At a fixed integer parameter, a bivariate integer polynomial can
first be specialized in that parameter and centered by `X + C s`.
Constructing the parameter-dependent polynomial family with removable
singularity at zero is a separate part of the integral-jet argument. -/
def hermitePolynomialOddPart (f : ℂ → ℂ) (P : ℤ[X]) (v : ℂ) : ℂ :=
  (aeval (hermiteUncentered f v) P - aeval (hermiteUncentered f (-v)) P)/2

theorem hermitePolynomialOddPart_odd (f : ℂ → ℂ) (P : ℤ[X]) (v : ℂ) :
    hermitePolynomialOddPart f P (-v) = -hermitePolynomialOddPart f P v := by
  simp only [hermitePolynomialOddPart, neg_neg]
  ring

/-- Actual conjugate pairing gives the exact polynomial-difference
identity used in the arithmetic norm argument. -/
theorem hermitePolynomialOddPart_eq_conjugate_difference
    (f : ℂ → ℂ) (P : ℤ[X]) {v : ℂ}
    (hp : hermiteUncentered f (-v) = (starRingEnd ℂ) (hermiteUncentered f v)) :
    2*hermitePolynomialOddPart f P v =
      aeval (hermiteUncentered f v) P -
        aeval ((starRingEnd ℂ) (hermiteUncentered f v)) P := by
  rw [hermitePolynomialOddPart, hp]
  ring

/-- Any `b` distinct upper roots at a positive parameter, together with
their conjugates, exhaust the degree-`2*b` Laguerre fiber. -/
theorem upper_half_root_family_exhausts {b : ℕ} {s : ℝ} (hs : 0 < s)
    (z : Fin b → ℂ) (hi : Function.Injective z) (hp : ∀ j, 0 < (z j).im)
    (hr : ∀ j, (H (2*b) (s:ℂ)).IsRoot (z j))
    {w : ℂ} (hw : (H (2*b) (s:ℂ)).IsRoot w) :
    ∃ j, w = z j ∨ w = (starRingEnd ℂ) (z j) := by
  classical
  let P := H (2*b) (s:ℂ)
  let W : Fin b ⊕ Fin b → P.rootSet ℂ := Sum.elim
    (fun j => ⟨z j, (monic_H _ _).mem_rootSet.mpr (by simpa using (hr j).eq_zero)⟩)
    (fun j => ⟨(starRingEnd ℂ) (z j), (monic_H _ _).mem_rootSet.mpr
      (by simpa using (conjugate_root_of_real_parameter (hr j)).eq_zero)⟩)
  have hWi : Function.Injective W := by
    intro i j h
    have he := congrArg Subtype.val h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hi he)
      | inr j =>
        have hh := congrArg Complex.im he
        change (z i).im = -(z j).im at hh
        linarith [hp i, hp j]
    | inr i =>
      cases j with
      | inl j =>
        have hh := congrArg Complex.im he
        change -(z i).im = (z j).im at hh
        linarith [hp i, hp j]
      | inr j =>
        apply congrArg Sum.inr
        apply hi
        have hh := congrArg (starRingEnd ℂ) he
        simpa only [W, Sum.elim_inr, starRingEnd_self_apply] using hh
  have hcard : Fintype.card (P.rootSet ℂ) = 2*b := by
    rw [Polynomial.card_rootSet_eq_natDegree
      (separable_H_of_regular_parameter (isRegularRootParameter_of_mem_slitPlane
        (2*b) (Complex.ofReal_mem_slitPlane.mpr hs))) (IsAlgClosed.splits _), natDegree_H]
  have hWs : Function.Surjective W :=
    ((Fintype.bijective_iff_injective_and_card W).mpr
      ⟨hWi, by rw [Fintype.card_sum, Fintype.card_fin, hcard]; omega⟩).2
  obtain ⟨j, hj⟩ := hWs ⟨w, (monic_H _ _).mem_rootSet.mpr (by simpa using hw.eq_zero)⟩
  cases j with
  | inl j => exact ⟨j, Or.inl (congrArg Subtype.val hj).symm⟩
  | inr j => exact ⟨j, Or.inr (congrArg Subtype.val hj).symm⟩

/-- A complete ordered positive Hermite family produces actual analytic
root germs, with their first derivative and conjugate pairing proved.
The displayed eventual statement uses the positive scaling parameter
`v`, with original Laguerre parameter `v⁻²`. -/
theorem exists_ordered_upper_hermite_germs (b : ℕ) :
    ∃ node : Fin b → ℝ, ∃ f : Fin b → ℂ → ℂ,
      StrictMono node ∧ (∀ j, 0 < node j) ∧
      (∀ j, Hermite.hermiteValue ((node j : ℂ)*I) (2*b) = 0) ∧
      (∀ j, AnalyticAt ℂ (f j) 0) ∧
      (∀ j, f j 0 = (node j : ℂ)*I) ∧
      (∀ j, HasDerivAt (f j) (-(((2*b:ℕ):ℂ)-1+((node j:ℂ)*I)^2)/3) 0) ∧
      (∀ᶠ v : ℝ in 𝓝[>] 0,
        Function.Injective (fun j => hermiteUncentered (f j) (v:ℂ)) ∧
        ∀ j, (H (2*b) (((v:ℂ)⁻¹)^2)).IsRoot (hermiteUncentered (f j) (v:ℂ)) ∧
          0 < (hermiteUncentered (f j) (v:ℂ)).im ∧
          hermiteUncentered (f j) (-(v:ℂ)) =
            (starRingEnd ℂ) (hermiteUncentered (f j) (v:ℂ))) := by
  obtain ⟨node, hmono, hpos, hnodes, _⟩ := Hermite.exists_ordered_positive_nodes b
  choose f hf hf0 hfd hfr using fun j => analytic_hermiteScaling_root (hnodes j)
  refine ⟨node, f, hmono, hpos, hnodes, hf, hf0, hfd, ?_⟩
  have hreal : Tendsto (fun v : ℝ => (v:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hroot := Filter.eventually_all.mpr hfr
  have him (j : Fin b) : ∀ᶠ v : ℂ in 𝓝 0, 0 < (f j v).im := by
    have hc := Complex.continuous_im.continuousAt.comp (hf j).continuousAt
    apply hc.eventually (eventually_gt_nhds ?_)
    simpa only [Function.comp_apply, hf0, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] using hpos j
  have hposall := Filter.eventually_all.mpr him
  have hinj0 : Function.Injective (fun j => f j 0) := by
    intro i j he
    apply hmono.injective
    have hi := congrArg Complex.im he
    simpa only [hf0, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] using hi
  have hinj := coverage_eventually_injective_finite_germs
    (fun j => (hf j).continuousAt) hinj0
  have hconj := Filter.eventually_all.mpr (fun j =>
    hermite_uncentered_pair_conjugate (hnodes j) (hf j) (hf0 j) (hfr j))
  filter_upwards [self_mem_nhdsWithin, hreal.eventually hroot,
    hreal.eventually hposall, hreal.eventually hinj,
    hconj.filter_mono nhdsWithin_le_nhds] with v hv hr hp hi hc
  have hvR : 0 < v := hv
  have hvC : (v:ℂ) ≠ 0 := by exact_mod_cast hvR.ne'
  constructor
  · intro i j he
    apply hi
    exact (div_left_inj' hvC).mp (sub_left_injective he)
  · intro j
    refine ⟨(hermiteScaling_isRoot_iff hvC).mp (hr j), ?_, hc j⟩
    have he : (hermiteUncentered (f j) (v:ℂ)).im = (f j v).im/v := by
      simp [hermiteUncentered, ← Complex.ofReal_inv, ← Complex.ofReal_pow]
    rw [he]
    exact div_pos (hp j) hvR

/-- The two conventional forms of undoing Hermite scaling agree at
nonnegative real parameters. -/
theorem hermiteUncentered_inverse_sqrt (f : ℂ → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    hermiteUncentered f (((Real.sqrt s)⁻¹ : ℝ) : ℂ) = hermiteBranchAtInfinity f s := by
  simp only [hermiteUncentered, hermiteBranchAtInfinity, Complex.ofReal_inv,
    inv_inv, div_inv_eq_mul, ← Complex.ofReal_pow, Real.sq_sqrt hs]
  ring

/-- The ordered positive Hermite nodes specialize, for every sufficiently
large positive real parameter, to distinct actual upper Laguerre roots.
The conjugate of each root is represented by the reflected same germ.
The assertion is qualitative and gives no numerical threshold. -/
theorem exists_ordered_upper_hermite_branches_at_infinity (b : ℕ) :
    ∃ node : Fin b → ℝ, ∃ f : Fin b → ℂ → ℂ,
      StrictMono node ∧ (∀ j, 0 < node j) ∧
      (∀ j, Hermite.hermiteValue ((node j : ℂ)*I) (2*b) = 0) ∧
      (∀ j, AnalyticAt ℂ (f j) 0) ∧
      (∀ j, f j 0 = (node j : ℂ)*I) ∧
      (∀ᶠ s : ℝ in atTop,
        Function.Injective (fun j => hermiteBranchAtInfinity (f j) s) ∧
        (∀ j, (H (2*b) (s:ℂ)).IsRoot (hermiteBranchAtInfinity (f j) s) ∧
          0 < (hermiteBranchAtInfinity (f j) s).im ∧
          hermiteUncentered (f j) (-(((Real.sqrt s)⁻¹ : ℝ):ℂ)) =
            (starRingEnd ℂ) (hermiteBranchAtInfinity (f j) s)) ∧
        ∀ w : ℂ, (H (2*b) (s:ℂ)).IsRoot w → ∃ j,
          w = hermiteBranchAtInfinity (f j) s ∨
            w = (starRingEnd ℂ) (hermiteBranchAtInfinity (f j) s)) := by
  obtain ⟨node, f, hmono, hpos, hnodes, hf, hf0, _, hactual⟩ :=
    exists_ordered_upper_hermite_germs b
  refine ⟨node, f, hmono, hpos, hnodes, hf, hf0, ?_⟩
  have hv : Tendsto (fun s : ℝ => (Real.sqrt s)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp Real.tendsto_sqrt_atTop
  filter_upwards [hv.eventually hactual, eventually_gt_atTop (0:ℝ)] with s hs hs0
  have hparam : (((((Real.sqrt s)⁻¹ : ℝ):ℂ)⁻¹)^2) = (s:ℂ) := by
    rw [Complex.ofReal_inv, inv_inv, ← Complex.ofReal_pow, Real.sq_sqrt hs0.le]
  simp only [hparam, hermiteUncentered_inverse_sqrt _ hs0.le] at hs
  exact ⟨hs.1, hs.2, fun w hw => upper_half_root_family_exhausts hs0
    (fun j => hermiteBranchAtInfinity (f j) s) hs.1
    (fun j => (hs.2 j).2.1) (fun j => (hs.2 j).1) hw⟩

/-- The signs selected by an actual imaginary quadratic block give
integral squared norms for the polynomial odd parts of actual paired
Hermite branches. The same signs work for every integer polynomial
family. The root and reflection conditions are exactly those supplied
near zero by `exists_ordered_upper_hermite_germs`, after identifying the
specialization parameter. -/
theorem RootBlock.hermite_polynomial_odd_part_norms {n s : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : B.count = 2) (him : ¬ B.HasRealEmbedding)
    (f : Fin B.size → ℂ → ℂ) (v : ℂ)
    (hr : ∀ j, (H n (s:ℂ)).IsRoot (hermiteUncentered (f j) v))
    (hp : ∀ j, 0 < (hermiteUncentered (f j) v).im)
    (hi : Function.Injective (fun j => hermiteUncentered (f j) v))
    (hpair : ∀ j, hermiteUncentered (f j) (-v) =
      (starRingEnd ℂ) (hermiteUncentered (f j) v)) :
    ∃ ε : Fin B.size → ℝ, (∀ j, |ε j| = 1) ∧
      ∀ P : Fin B.size → ℤ[X], ∀ k,
        ∃ m : ℕ, ‖Interpolation.blockDifference ε
          (fun i j => hermitePolynomialOddPart (f j) (P i) v) k‖^2 = (m:ℝ) := by
  have hz (j : Fin B.size) : hermiteUncentered (f j) v ∈ (H n (s:ℚ)).rootSet ℂ := by
    apply (Polynomial.mem_rootSet_of_ne (monic_H n (s:ℚ)).ne_zero).mpr
    simpa only [← Polynomial.eval_map_algebraMap, map_H, map_natCast]
      using (hr j).eq_zero
  let z : Fin B.size → (H n (s:ℚ)).rootSet ℂ := fun j => ⟨_, hz j⟩
  refine ⟨fun j => B.pairSign (z j), fun j => B.abs_pairSign (z j), ?_⟩
  intro P k
  apply B.blockDifference_norm_sq_of_actual_block hf hc him z hp
    (fun i j he => hi (congrArg Subtype.val he))
    (fun i j => hermitePolynomialOddPart (f j) (P i) v) k (P k)
  intro j
  exact hermitePolynomialOddPart_eq_conjugate_difference (f j) (P k) (hpair j)

end Laguerre
