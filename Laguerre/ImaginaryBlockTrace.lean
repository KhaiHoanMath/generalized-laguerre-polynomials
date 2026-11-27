import Laguerre.Alternating
import Laguerre.Interpolation
import Mathlib.FieldTheory.Normal.Basic

/-!
# Conjugation and integral traces of actual imaginary quadratic blocks

Complex conjugation acts through the Galois group of the actual splitting
field. If it stabilizes a block, the block field embeds into the reals.
Consequently, for an imaginary two-block field, conjugation exchanges the
block and its complement. Integer polynomial sums over the block belong to
its actual complex image, and their anti-invariant differences have integral
squared norm.
-/

namespace Laguerre

open Polynomial MulAction Finset ComplexConjugate
open scoped Pointwise
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- The splitting-field automorphism induced by ordinary complex conjugation. -/
noncomputable def rootConjugation (f : ℚ[X]) : f.Gal :=
  Gal.restrict f ℂ (Complex.conjAe.restrictScalars ℚ)

/-- Its action on the root set is ordinary complex conjugation. -/
@[simp] theorem rootConjugation_smul_val (f : ℚ[X]) (z : f.rootSet ℂ) :
    ((rootConjugation f • z : f.rootSet ℂ) : ℂ) = conj (z : ℂ) :=
  Gal.restrict_smul (Complex.conjAe.restrictScalars ℚ) z

@[simp] theorem rootConjugation_smul_twice (f : ℚ[X]) (z : f.rootSet ℂ) :
    rootConjugation f • (rootConjugation f • z) = z := by
  apply Subtype.ext
  simp

namespace RootBlock

variable {f : ℚ[X]} (B : RootBlock f)

/-- The actual block field embedded in the complex numbers by the same
splitting-field embedding used for the root action. -/
noncomputable def complexBlockField : IntermediateField ℚ ℂ :=
  B.blockField.map (IsScalarTower.toAlgHom ℚ f.SplittingField ℂ)

noncomputable instance : FiniteDimensional ℚ B.complexBlockField :=
  LinearEquiv.finiteDimensional
    (B.blockField.equivMap (IsScalarTower.toAlgHom ℚ f.SplittingField ℂ)).toLinearEquiv

theorem finrank_complexBlockField (hf : f.Separable) :
    Module.finrank ℚ B.complexBlockField = B.count := by
  change Module.finrank ℚ
    (B.blockField.map (IsScalarTower.toAlgHom ℚ f.SplittingField ℂ)) = B.count
  rw [← (B.blockField.equivMap
    (IsScalarTower.toAlgHom ℚ f.SplittingField ℂ)).toLinearEquiv.finrank_eq]
  exact B.finrank_blockField hf

/-- Stabilization by conjugation provides an actual real algebra embedding,
without any assumption on the degree of the block field. -/
theorem hasRealEmbedding_of_conjugation_stabilizes
    (hB : rootConjugation f • B.carrier = B.carrier) : B.HasRealEmbedding := by
  have : Normal ℚ f.SplittingField := Polynomial.SplittingField.instNormal f
  let φ : f.SplittingField →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ f.SplittingField ℂ
  have hstab : rootConjugation f ∈ MulAction.stabilizer f.Gal B.carrier :=
    MulAction.mem_stabilizer_iff.mpr hB
  have hfix (x : B.blockField) : rootConjugation f x.val = x.val :=
    (IntermediateField.mem_fixedField_iff _ _).mp x.property
      (rootConjugation f) hstab
  have him (x : B.blockField) : (φ x.val).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    have hcomm := (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes
      f.SplittingField x.val
    change φ (rootConjugation f x.val) = conj (φ x.val) at hcomm
    rw [hfix x] at hcomm
    exact hcomm.symm
  refine ⟨{
    toFun := fun x => (φ x.val).re
    map_zero' := by simp
    map_one' := by simp
    map_add' := by intros; simp
    map_mul' := by
      intro x y
      change (φ (x.val*y.val)).re = (φ x.val).re * (φ y.val).re
      rw [map_mul, Complex.mul_re, him x, zero_mul, sub_zero]
    commutes' := by intro q; simp [φ, eq_ratCast]
  }⟩

/-- A translate of one of two blocks is either itself or its complement. -/
theorem smul_eq_or_compl (hf : Irreducible f) (hc : B.count = 2) (g : f.Gal) :
    g • B.carrier = B.carrier ∨ g • B.carrier = B.carrierᶜ := by
  classical
  obtain hg | hd := B.isBlock.smul_eq_or_disjoint g
  · exact Or.inl hg
  · right
    let A := B.carrier.toFinite.toFinset
    have hset : ((A.map (MulAction.toPerm g).toEmbedding : Finset (f.rootSet ℂ)) :
        Set (f.rootSet ℂ)) = g • B.carrier := by
      rw [Finset.coe_map, show (A : Set (f.rootSet ℂ)) = B.carrier by simp [A]]
      rfl
    have hsub : A.map (MulAction.toPerm g).toEmbedding ⊆ Aᶜ := by
      intro z hz
      rw [Finset.mem_compl]
      intro hz'
      exact Set.disjoint_left.mp hd (by rw [← hset]; exact hz) (by simpa [A] using hz')
    have hcard : Fintype.card (f.rootSet ℂ) = f.natDegree :=
      Polynomial.card_rootSet_eq_natDegree hf.separable (IsAlgClosed.splits _)
    have hsize : A.card = B.size := B.carrier.ncard_eq_toFinset_card.symm
    have htotal : B.size*2 = f.natDegree := by simpa [hc] using B.size_mul_count hf
    have he : A.map (MulAction.toPerm g).toEmbedding = Aᶜ :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_compl, Finset.card_map, hcard, hsize]
        omega)
    rw [← hset, he, Finset.coe_compl]
    simp [A]

/-- An imaginary two-block field forces conjugation to exchange the blocks. -/
theorem conjugation_smul_eq_compl (hf : Irreducible f) (hc : B.count = 2)
    (him : ¬ B.HasRealEmbedding) :
    rootConjugation f • B.carrier = B.carrierᶜ :=
  (B.smul_eq_or_compl hf hc _).resolve_left
    (fun h => him (B.hasRealEmbedding_of_conjugation_stabilizes h))

/-- Each actual conjugate root pair has exactly one member in the block. -/
theorem conjugate_mem_iff_not_mem (hf : Irreducible f) (hc : B.count = 2)
    (him : ¬ B.HasRealEmbedding) (z : f.rootSet ℂ) :
    rootConjugation f • z ∈ B.carrier ↔ z ∉ B.carrier := by
  have he := B.conjugation_smul_eq_compl hf hc him
  constructor
  · intro hz
    have h : rootConjugation f • (rootConjugation f • z) ∈
        rootConjugation f • B.carrier := Set.smul_mem_smul_set hz
    simpa only [rootConjugation_smul_twice, he, Set.mem_compl_iff] using h
  · intro hz
    have h : z ∈ rootConjugation f • B.carrier := by rw [he]; exact hz
    obtain ⟨y, hy, hyz⟩ := h
    have : rootConjugation f • z = y := by rw [← hyz, rootConjugation_smul_twice]
    exact this ▸ hy

/-- An imaginary two-block action has no real root. -/
theorem root_im_ne_zero (hf : Irreducible f) (hc : B.count = 2)
    (him : ¬ B.HasRealEmbedding) (z : f.rootSet ℂ) : (z : ℂ).im ≠ 0 := by
  intro hz
  have he : rootConjugation f • z = z := by
    apply Subtype.ext
    simpa only [rootConjugation_smul_val] using Complex.conj_eq_iff_im.mpr hz
  have h := B.conjugate_mem_iff_not_mem hf hc him z
  rw [he] at h
  tauto

/-- The sign chosen by membership in the actual block. -/
noncomputable def pairSign (z : f.rootSet ℂ) : ℝ :=
  by classical exact if z ∈ B.carrier then 1 else -1

/-- The member of a conjugate pair lying in the block. -/
noncomputable def pairChoice (z : f.rootSet ℂ) : f.rootSet ℂ :=
  by classical exact if z ∈ B.carrier then z else rootConjugation f • z

@[simp] theorem abs_pairSign (z : f.rootSet ℂ) : |B.pairSign z| = 1 := by
  classical
  by_cases hz : z ∈ B.carrier <;> simp [pairSign, hz]

theorem pairChoice_mem (hf : Irreducible f) (hc : B.count = 2)
    (him : ¬ B.HasRealEmbedding) (z : f.rootSet ℂ) : B.pairChoice z ∈ B.carrier := by
  classical
  by_cases hz : z ∈ B.carrier
  · simp [pairChoice, hz]
  · simpa [pairChoice, hz] using (B.conjugate_mem_iff_not_mem hf hc him z).2 hz

theorem pairChoice_eq_selectedBranch (z : f.rootSet ℂ) :
    (B.pairChoice z : ℂ) = Interpolation.selectedBranch (B.pairSign z) (z : ℂ) := by
  classical
  by_cases hz : z ∈ B.carrier <;>
    simp [pairChoice, pairSign, Interpolation.selectedBranch, hz,
      show (-1 : ℝ) ≠ 1 by norm_num]

/-- Distinct upper roots represent distinct conjugate pairs. Thus the block
selection is injective on every injective family of upper roots. -/
theorem pairChoice_injective_on_upper {ι : Type*} (z : ι → f.rootSet ℂ)
    (hz : ∀ j, 0 < (z j : ℂ).im) (hinj : Function.Injective z) :
    Function.Injective (fun j => B.pairChoice (z j)) := by
  classical
  intro i j he
  by_cases hi : z i ∈ B.carrier
  · by_cases hj : z j ∈ B.carrier
    · exact hinj (by simpa only [pairChoice, if_pos hi, if_pos hj] using he)
    · have he' := congrArg (fun w : f.rootSet ℂ => (w : ℂ).im) he
      simp only [pairChoice, if_pos hi, if_neg hj, rootConjugation_smul_val,
        Complex.conj_im] at he'
      linarith [hz i, hz j]
  · by_cases hj : z j ∈ B.carrier
    · have he' := congrArg (fun w : f.rootSet ℂ => (w : ℂ).im) he
      simp only [pairChoice, if_neg hi, if_pos hj, rootConjugation_smul_val,
        Complex.conj_im] at he'
      linarith [hz i, hz j]
    · apply hinj
      have he' := congrArg (fun w : f.rootSet ℂ => rootConjugation f • w) he
      simpa only [pairChoice, if_neg hi, if_neg hj, rootConjugation_smul_twice] using he'

/-- A family of `B.size` distinct upper roots selects precisely the actual
block; no separate exhaustivity or branch-choice hypothesis is required. -/
theorem pairChoice_bijective (hf : Irreducible f) (hc : B.count = 2)
    (him : ¬ B.HasRealEmbedding) (z : Fin B.size → f.rootSet ℂ)
    (hz : ∀ j, 0 < (z j : ℂ).im) (hinj : Function.Injective z) :
    Function.Bijective (fun j => (⟨B.pairChoice (z j),
      B.pairChoice_mem hf hc him (z j)⟩ : B.carrier)) := by
  classical
  let : Fintype B.carrier := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j he
    exact B.pairChoice_injective_on_upper z hz hinj (congrArg Subtype.val he)
  · rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
    rfl

/-- The actual imaginary block supplies a complete family of distinct upper
conjugate-pair representatives, indexed by its own size. -/
theorem exists_upper_root_family (hf : Irreducible f) (hc : B.count = 2)
    (him : ¬ B.HasRealEmbedding) :
    ∃ z : Fin B.size → f.rootSet ℂ, Function.Injective z ∧ ∀ j, 0 < (z j : ℂ).im := by
  classical
  let A := B.carrier.toFinite.toFinset
  have hcard : A.card = B.size := B.carrier.ncard_eq_toFinset_card.symm
  let e := (Finset.equivFinOfCardEq hcard).symm
  let z (j : Fin B.size) : f.rootSet ℂ :=
    if 0 < ((e j).val : ℂ).im then (e j).val else rootConjugation f • (e j).val
  have hw (j : Fin B.size) : (e j).val ∈ B.carrier := by
    simpa only [A, Set.Finite.mem_toFinset] using (e j).property
  have hchoice (j : Fin B.size) : B.pairChoice (z j) = (e j).val := by
    by_cases hj : 0 < ((e j).val : ℂ).im
    · simp only [z, if_pos hj, pairChoice, if_pos (hw j)]
    · have hn : rootConjugation f • (e j).val ∉ B.carrier := by
        rw [B.conjugate_mem_iff_not_mem hf hc him]
        exact not_not.mpr (hw j)
      simp only [z, if_neg hj, pairChoice, if_neg hn, rootConjugation_smul_twice]
  refine ⟨z, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← hchoice i, ← hchoice j, hij]
  · intro j
    by_cases hj : 0 < ((e j).val : ℂ).im
    · simpa only [z, if_pos hj] using hj
    · have hn := B.root_im_ne_zero hf hc him (e j).val
      simp only [z, if_neg hj, rootConjugation_smul_val, Complex.conj_im]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hj) hn)

/-- Sum of an integer polynomial evaluated at the roots in the actual block. -/
noncomputable def polynomialTrace (P : ℤ[X]) : ℂ :=
  ∑ z ∈ B.carrier.toFinite.toFinset, aeval (z : ℂ) P

/-- Polynomial values on the selected conjugate pairs sum to the actual
block trace. -/
theorem sum_pairChoice_eq_polynomialTrace (hf : Irreducible f) (hc : B.count = 2)
    (him : ¬ B.HasRealEmbedding) (z : Fin B.size → f.rootSet ℂ)
    (hz : ∀ j, 0 < (z j : ℂ).im) (hinj : Function.Injective z) (P : ℤ[X]) :
    ∑ j, aeval (B.pairChoice (z j) : ℂ) P = B.polynomialTrace P := by
  classical
  let : Fintype B.carrier := Fintype.ofFinite _
  let e : Fin B.size ≃ B.carrier := Equiv.ofBijective _
    (B.pairChoice_bijective hf hc him z hz hinj)
  change (∑ j, (fun w : B.carrier => aeval (w.val : ℂ) P) (e j)) = _
  rw [e.sum_comp (fun w : B.carrier => aeval (w.val : ℂ) P)]
  exact (Finset.sum_subtype B.carrier.toFinite.toFinset (by simp)
    (fun w => aeval (w : ℂ) P)).symm

/-- The polynomial trace belongs to the image of the actual block field. -/
theorem polynomialTrace_mem_complexBlockField (P : ℤ[X]) :
    B.polynomialTrace P ∈ B.complexBlockField := by
  classical
  let A := B.carrier.toFinite.toFinset
  let e := Gal.rootsEquivRoots f ℂ
  let φ := IsScalarTower.toAlgHom ℚ f.SplittingField ℂ
  let w (z : f.rootSet ℂ) : f.SplittingField := aeval (e.symm z).val P
  have hw (z : f.rootSet ℂ) : φ (w z) = aeval (z : ℂ) P := by
    have hroot : φ (e.symm z).val = z.val := congrArg Subtype.val (e.apply_symm_apply z)
    change (φ.restrictScalars ℤ) (aeval (e.symm z).val P) = aeval (z : ℂ) P
    rw [← Polynomial.aeval_algHom_apply]
    change aeval (φ (e.symm z).val) P = aeval (z : ℂ) P
    rw [hroot]
  have hwg (g : f.Gal) (z : f.rootSet ℂ) : g (w z) = w (g • z) := by
    change (g.restrictScalars ℤ) (aeval (e.symm z).val P) = _
    rw [← Polynomial.aeval_algHom_apply]
    simp only [w, Gal.smul_def, e, Equiv.symm_apply_apply]
    rfl
  let t : f.SplittingField := ∑ z ∈ A, w z
  have hmove (g : f.Gal) (hg : g ∈ MulAction.stabilizer f.Gal B.carrier) :
      g t = t := by
    have heq : A.map (MulAction.toPerm g).toEmbedding = A := by
      apply Finset.coe_injective
      rw [Finset.coe_map, show (A : Set (f.rootSet ℂ)) = B.carrier by simp [A]]
      change g • B.carrier = B.carrier
      exact (MulAction.mem_stabilizer_iff (G := f.Gal)).mp hg
    calc
      g t = ∑ z ∈ A, w (g • z) := by simp only [t, map_sum, hwg]
      _ = ∑ z ∈ A.map (MulAction.toPerm g).toEmbedding, w z := by
        simp only [Finset.sum_map, Equiv.toEmbedding_apply, MulAction.toPerm_apply]
      _ = t := by rw [heq]
  have hfixed : t ∈ B.blockField := by
    apply (IntermediateField.mem_fixedField_iff _ _).2
    intro g hg
    exact hmove g hg
  refine ⟨t, hfixed, ?_⟩
  change φ t = B.polynomialTrace P
  simp only [t, map_sum, hw, polynomialTrace, A]

/-- Integrality of an actual root at a natural parameter. -/
theorem integer_parameter_root_integral {n s : ℕ} (z : (H n (s:ℚ)).rootSet ℂ) :
    IsIntegral ℤ (z : ℂ) := by
  refine ⟨H n (s:ℤ), monic_H _ _, ?_⟩
  have hr := (Polynomial.mem_rootSet.mp z.property).2
  rw [← Polynomial.eval_map]
  simpa only [← Polynomial.eval_map_algebraMap, map_H, eq_intCast, Int.cast_natCast,
    eq_ratCast, Rat.cast_natCast] using hr

/-- The integrality assertion uses the actual Laguerre roots. -/
theorem polynomialTrace_integral {n s : ℕ} (B : RootBlock (H n (s:ℚ))) (P : ℤ[X]) :
    IsIntegral ℤ (B.polynomialTrace P) := by
  classical
  apply IsIntegral.sum
  intro z _
  have hz := integer_parameter_root_integral z
  change aeval (z : ℂ) P ∈ integralClosure ℤ ℂ
  exact (Algebra.adjoin_le (S := integralClosure ℤ ℂ)
    (Set.singleton_subset_iff.mpr hz)) (Polynomial.aeval_mem_adjoin_singleton ℤ (z : ℂ))

/-- The anti-invariant polynomial trace has natural squared norm. The
quadratic-field membership and the algebraic integrality are proved from
the actual block and roots, and are not additional hypotheses. -/
theorem polynomialTrace_difference_norm_sq {n s : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : B.count = 2) (P : ℤ[X]) :
    ∃ m : ℕ, ‖B.polynomialTrace P - conj (B.polynomialTrace P)‖^2 = (m:ℝ) := by
  have hK : Module.finrank ℚ B.complexBlockField = 2 :=
    (B.finrank_complexBlockField hf.separable).trans hc
  have hmem := B.polynomialTrace_mem_complexBlockField P
  have hint := B.polynomialTrace_integral P
  have hcint : IsIntegral ℤ (conj (B.polynomialTrace P)) :=
    hint.map (Complex.conjAe.restrictScalars ℤ).toAlgHom
  exact Interpolation.norm_sq_integer_of_mem_quadratic B.complexBlockField hK
    (B.complexBlockField.sub_mem hmem (Interpolation.conj_mem_quadratic _ hK hmem))
    (hint.sub hcint) (by simp [sub_eq_add_neg, add_comm])

/-- The integral squared-norm condition in the interpolation argument holds
for the signs selected by an actual imaginary quadratic block. Field
membership, algebraic integrality, and branch selection are all consequences
of the block action. The remaining input is the claimed integer-polynomial
formula for the analytic jet. -/
theorem blockDifference_norm_sq_of_actual_block {n s : ℕ}
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : B.count = 2) (him : ¬ B.HasRealEmbedding)
    (z : Fin B.size → (H n (s:ℚ)).rootSet ℂ)
    (hz : ∀ j, 0 < (z j : ℂ).im) (hinj : Function.Injective z)
    (G : Fin B.size → Fin B.size → ℂ) (k : Fin B.size) (P : ℤ[X])
    (hG : ∀ j, 2*G k j = aeval (z j : ℂ) P - aeval (conj (z j : ℂ)) P) :
    ∃ m : ℕ, ‖Interpolation.blockDifference (fun j => B.pairSign (z j)) G k‖^2 =
      (m : ℝ) := by
  have hK : Module.finrank ℚ B.complexBlockField = 2 :=
    (B.finrank_complexBlockField hf.separable).trans hc
  apply Interpolation.blockDifference_norm_of_paired_roots B.complexBlockField hK
    (fun j => (z j : ℂ)) (fun j => (B.pairChoice (z j) : ℂ))
    (fun j => B.pairSign (z j)) G k
    (fun j => integer_parameter_root_integral (z j))
    (fun j => B.abs_pairSign (z j))
    (fun j => B.pairChoice_eq_selectedBranch (z j)) P hG
  rw [B.sum_pairChoice_eq_polynomialTrace hf hc him z hz hinj P]
  exact B.polynomialTrace_mem_complexBlockField P

/-- The imaginary quadratic height estimate for the actual Galois block,
assuming the analytic integral jets. Unlike the abstract interpolation
interface, this theorem needs no field-membership, integrality, norm, or
conjugation assumptions on the block differences: those are proved above.
The polynomial values may use centered roots by substituting `X + C s`
in an integer polynomial before applying this theorem. -/
theorem imaginary_block_height_of_integral_jets {n s : ℕ} (hs : 0 < s)
    (hf : Irreducible (H n (s:ℚ))) (B : RootBlock (H n (s:ℚ)))
    (hc : B.count = 2) (him : ¬ B.HasRealEmbedding)
    {M v : ℝ} (hM₀ : 0 ≤ M) (hv : 0 < v) (hvs : v^2*(s:ℝ) = 1)
    (hM : M ≤ Real.exp (90*(n:ℝ)^4*Real.log n))
    (node : Fin B.size → ℝ) (F : Fin B.size → Fin B.size → ℂ → ℂ)
    (c : ℤ) (hc₀ : c ≠ 0)
    (hpos : ∀ j, 0 < node j) (hnode : Function.Injective node)
    (hroots : ∀ j, Laguerre.Hermite.hermiteValue ((node j:ℂ)*Complex.I) n = 0)
    (hholo : ∀ k j, DiffContOnCl ℂ (F k j) (Metric.ball 0 (Interpolation.oddPartRadius n)))
    (hbd : ∀ k j w, w ∈ Metric.sphere (0:ℂ) (Interpolation.oddPartRadius n) →
      ‖F k j w‖ ≤ M)
    (hodd : ∀ k j w, w ∈ Metric.ball (0:ℂ) (Interpolation.oddPartRadius n) →
      F k j (-w) = -F k j w)
    (hder : ∀ k j, deriv (F k j) 0 = (c:ℂ)*((node j:ℂ)*Complex.I)^(2*k.val+1))
    (z : Fin B.size → (H n (s:ℚ)).rootSet ℂ)
    (hz : ∀ j, 0 < (z j : ℂ).im) (hinj : Function.Injective z)
    (P : Fin B.size → ℤ[X])
    (hP : ∀ k j, 2*F k j v = aeval (z j : ℂ) (P k) - aeval (conj (z j : ℂ)) (P k)) :
    Real.log s < 1000*(n:ℝ)^4*Real.log n := by
  have hn₂ : n = 2*B.size := by
    have h := B.size_mul_count hf
    simpa only [hc, natDegree_H, Nat.mul_comm] using h.symm
  have hn : 4 ≤ n := by have := B.size_ge_two; omega
  have hρ : 0 < Interpolation.oddPartRadius n := by
    unfold Interpolation.oddPartRadius
    positivity
  apply Interpolation.imaginary_jet_parameter_bound hn hn₂ (by exact_mod_cast hs)
    hM₀ hv hvs hM node (fun j => B.pairSign (z j)) (fun k j => F k j v)
    c hc₀ hpos hnode hroots (fun j => B.abs_pairSign (z j))
  · intro hsmall k j
    exact (Interpolation.cauchy_odd_part_estimates hρ hM₀ hv.le hsmall
      (hholo k j) (hbd k j) (hodd k j)).1
  · intro hsmall k j
    rw [← hder k j]
    exact (Interpolation.cauchy_odd_part_estimates hρ hM₀ hv.le hsmall
      (hholo k j) (hbd k j) (hodd k j)).2
  · intro k
    exact B.blockDifference_norm_sq_of_actual_block hf hc him z hz hinj
      (fun k j => F k j v) k (P k) (hP k)

end RootBlock
end Laguerre
