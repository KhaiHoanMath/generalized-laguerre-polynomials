import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith

/-!
# Local energy of a configuration of integral points

The local assertion (3.6) of Theorem 3.4 is a statement about any additive
valuation. At positive height the truncated valuation matrix is a disjoint
union of complete blocks. The block containing the origin gives the term in
the lower bound. Integrating the finite collection of interval indicators
recovers the original energy.
-/

noncomputable section
open Finset MeasureTheory

namespace Laguerre.Energy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The value of the form on the characteristic vector of a set. -/
def blockMass (Q : Matrix ι ι ℝ) (B : Finset ι) : ℝ :=
  ∑ i, ∑ j, if i ∈ B ∧ j ∈ B then Q i j else 0

theorem blockMass_nonneg {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (B : Finset ι) :
    0 ≤ blockMass Q B := by
  let x : ι → ℝ := fun i => if i ∈ B then 1 else 0
  have h := hQ.dotProduct_mulVec_nonneg x
  apply le_of_le_of_eq h
  unfold blockMass
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [x, hi, hj]

@[simp] theorem blockMass_empty (Q : Matrix ι ι ℝ) : blockMass Q ∅ = 0 := by
  simp [blockMass]

private def eqClass (R : ι → ι → Prop) [DecidableRel R] (i : ι) : Finset ι :=
  univ.filter (R i)

omit [DecidableEq ι] in
private theorem class_eq {R : ι → ι → Prop} [DecidableRel R]
    (hs : ∀ {i j}, R i j → R j i) (ht : ∀ {i j k}, R i j → R j k → R i k)
    {i j : ι} (h : R i j) : eqClass R i = eqClass R j := by
  ext k
  simp only [eqClass, mem_filter, mem_univ, true_and]
  exact ⟨fun h' => ht (hs h) h', fun h' => ht h h'⟩

/-- The matrix of a partial equivalence relation is the sum of its block matrices.
Using the image of the row map automatically removes duplicate classes. -/
private theorem sum_classes (R : ι → ι → Prop) [DecidableRel R]
    (hs : ∀ {i j}, R i j → R j i) (ht : ∀ {i j k}, R i j → R j k → R i k)
    (Q : Matrix ι ι ℝ) :
    (∑ i, ∑ j, if R i j then Q i j else 0) =
      ∑ B ∈ univ.image (eqClass R), blockMass Q B := by
  classical
  let parts := univ.image (eqClass R)
  change _ = ∑ B ∈ parts, ∑ i, ∑ j, if i ∈ B ∧ j ∈ B then Q i j else 0
  rw [Finset.sum_comm (s := parts)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := parts)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : R i j
  · rw [if_pos hij]
    have hmem : eqClass R i ∈ parts := mem_image_of_mem _ (mem_univ i)
    have hii : R i i := ht hij (hs hij)
    symm
    apply (sum_eq_single (eqClass R i) ?_ ?_).trans
    · simp [eqClass, hii, hij]
    · intro B hB hne
      apply if_neg
      rintro ⟨hi, _⟩
      obtain ⟨k, _, rfl⟩ := mem_image.mp hB
      have hki : R k i := (mem_filter.mp hi).2
      exact hne (class_eq (R := R) hs ht hki)
    · exact fun hn => (hn hmem).elim
  · rw [if_neg hij]
    symm
    apply sum_eq_zero
    intro B hB
    apply if_neg
    rintro ⟨hi, hj⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp hB
    exact hij (ht (hs (mem_filter.mp hi).2) (mem_filter.mp hj).2)

private def slab (q h t : ℝ) : ℝ := (Set.Ioc 0 h).indicator (fun _ => q) t

private theorem integrable_slab (q h : ℝ) : Integrable (slab q h) := by
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by simp))

private theorem integral_slab (q h : ℝ) (hh : 0 ≤ h) : ∫ t, slab q h t = h * q := by
  change (∫ t, (Set.Ioc 0 h).indicator (fun _ => q) t) = h*q
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  rw [Real.volume_real_Ioc_of_le hh, sub_zero]

/-- The contribution at height `t` to a matrix of nonnegative pair heights. -/
def layer (Q : Matrix ι ι ℝ) (W : ι → ι → ℝ) (t : ℝ) : ℝ := ∑ i, ∑ j, slab (Q i j) (W i j) t

omit [DecidableEq ι] in
private theorem integrable_layer (Q : Matrix ι ι ℝ) (W : ι → ι → ℝ) : Integrable (layer Q W) := by
  unfold layer
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_slab _ _

omit [DecidableEq ι] in
theorem integral_layer (Q : Matrix ι ι ℝ) (W : ι → ι → ℝ) (hW : ∀ i j, 0 ≤ W i j) :
    (∫ t, layer Q W t) = ∑ i, ∑ j, W i j * Q i j := by
  unfold layer
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_slab (Q i j) (W i j)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => integrable_slab (Q i j) (W i j)]
  exact sum_congr rfl fun j _ => integral_slab _ _ (hW i j)

omit [DecidableEq ι] in
private theorem layer_of_pos (Q : Matrix ι ι ℝ) (W : ι → ι → ℝ) {t : ℝ} (ht : 0 < t) :
    layer Q W t = ∑ i, ∑ j, if t ≤ W i j then Q i j else 0 := by
  simp [layer, slab, Set.indicator, Set.mem_Ioc, ht]

/-- When all entries are minima of individual heights, there is a single block at
each positive level. -/
theorem origin_layer (Q : Matrix ι ι ℝ) (u : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    layer Q (fun i j => min (u i) (u j)) t =
      blockMass Q (univ.filter (fun i => t ≤ u i)) := by
  rw [layer_of_pos Q _ ht]
  simp [blockMass]

omit [DecidableEq ι] in
private theorem layer_of_nonpos (Q : Matrix ι ι ℝ) (W : ι → ι → ℝ) {t : ℝ} (ht : t ≤ 0) :
    layer Q W t = 0 := by simp [layer, slab, Set.indicator, Set.mem_Ioc, not_lt.mpr ht]

variable {K : Type*} [Field K]

/-- The finite real value of a valuation. On nonzero elements the default
value is never used. -/
def valHeight (v : AddValuation K (WithTop ℝ)) (x : K) : ℝ :=
  (v x).untopD 0

theorem coe_valHeight (v : AddValuation K (WithTop ℝ)) {x : K} (hx : x ≠ 0) :
    ((valHeight v x : ℝ) : WithTop ℝ) = v x := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).2 hx)
  simp [valHeight, ← hu]

/-- Off diagonal, the height is the valuation of the difference. On the
diagonal it is the valuation of the root plus the separation allowance. -/
def localHeights (v : AddValuation K (WithTop ℝ)) (a : ι → K) (ε : ℝ) :
    ι → ι → ℝ :=
  fun i j => if i = j then valHeight v (a i) + ε else valHeight v (a i - a j)

omit [Fintype ι] in
private theorem height_iff (v : AddValuation K (WithTop ℝ)) (a : ι → K)
    (ha : Function.Injective a) (ε : ℝ)
    (hsep : ∀ i j, i ≠ j → valHeight v (a i - a j) ≤ valHeight v (a i) + ε)
    (i j : ι) (t : ℝ) :
    t ≤ localHeights v a ε i j ↔
      t ≤ valHeight v (a i) + ε ∧ t ≤ valHeight v (a j) + ε ∧
        (t : WithTop ℝ) ≤ v (a i - a j) := by
  by_cases e : i = j
  · subst j
    simp [localHeights]
  · have hx : a i - a j ≠ 0 := sub_ne_zero.mpr (fun h => e (ha h))
    have hswap : valHeight v (a i - a j) = valHeight v (a j - a i) := by
      exact congrArg (WithTop.untopD 0) (v.map_sub_swap _ _)
    rw [localHeights, if_neg e, ← coe_valHeight v hx, WithTop.coe_le_coe]
    exact ⟨fun h => ⟨h.trans (hsep i j e), (h.trans (hswap.le.trans (hsep j i (Ne.symm e)))), h⟩,
      fun h => h.2.2⟩

private theorem origin_le_layer (v : AddValuation K (WithTop ℝ)) (a : ι → K)
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hsep : ∀ i j, i ≠ j → valHeight v (a i - a j) ≤ valHeight v (a i) + ε)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (t : ℝ) :
    layer Q (fun i j => min (valHeight v (a i)) (valHeight v (a j))) t ≤
      layer Q (localHeights v a ε) t := by
  classical
  by_cases ht : 0 < t
  · let R : ι → ι → Prop := fun i j => t ≤ localHeights v a ε i j
    have hR := height_iff v a ha ε hsep
    have hs : ∀ {i j}, R i j → R j i := by
      intro i j h
      obtain ⟨hi,hj,hd⟩ := (hR i j t).mp h
      exact (hR j i t).mpr ⟨hj, hi, (v.map_sub_swap _ _ ▸ hd)⟩
    have htr : ∀ {i j k}, R i j → R j k → R i k := by
      intro i j k h₁ h₂
      obtain ⟨hi,_,hij⟩ := (hR i j t).mp h₁
      obtain ⟨_,hk,hjk⟩ := (hR j k t).mp h₂
      have h := v.map_le_add hij hjk
      rw [sub_add_sub_cancel] at h
      exact (hR i k t).mpr ⟨hi,hk,h⟩
    rw [origin_layer Q _ ht, layer_of_pos _ _ ht, sum_classes R hs htr Q]
    let C := univ.filter (fun i => t ≤ valHeight v (a i))
    change blockMass Q C ≤ _
    by_cases hC : C.Nonempty
    · obtain ⟨i, hi⟩ := hC
      have hi' := (mem_filter.mp hi).2
      have vi : (t : WithTop ℝ) ≤ v (a i) := by
        rw [← coe_valHeight v (hne i)]
        exact_mod_cast hi'
      have eq : eqClass R i = C := by
        ext j
        simp only [eqClass, C, mem_filter, mem_univ, true_and]
        constructor
        · intro hij
          have hd := ((hR i j t).mp hij).2.2
          have hj := v.map_le_sub vi hd
          rw [sub_sub_cancel, ← coe_valHeight v (hne j)] at hj
          exact_mod_cast hj
        · intro hj
          have vj : (t : WithTop ℝ) ≤ v (a j) := by
            rw [← coe_valHeight v (hne j)]
            exact_mod_cast hj
          exact (hR i j t).mpr ⟨by linarith, by linarith, v.map_le_sub vi vj⟩
      apply single_le_sum (fun B _ => blockMass_nonneg hQ B)
      exact mem_image.mpr ⟨i, mem_univ _, eq⟩
    · rw [not_nonempty_iff_eq_empty.mp hC, blockMass_empty]
      exact sum_nonneg fun B _ => blockMass_nonneg hQ B
  · rw [layer_of_nonpos _ _ (le_of_not_gt ht), layer_of_nonpos _ _ (le_of_not_gt ht)]

/-- The local inequality (3.6) for an arbitrary valued field. Its inputs
are the integrality and separation hypotheses on the given points. -/
theorem local_energy (v : AddValuation K (WithTop ℝ)) (a : ι → K)
    (ha : Function.Injective a) (hne : ∀ i, a i ≠ 0)
    (hint : ∀ i, 0 ≤ valHeight v (a i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hsep : ∀ i j, i ≠ j → valHeight v (a i - a j) ≤ valHeight v (a i) + ε)
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    let C := fun t : ℝ => univ.filter (fun i => t ≤ valHeight v (a i))
    0 ≤ (∫ t in Set.Ioi (0 : ℝ), blockMass Q (C t)) ∧
      (∫ t in Set.Ioi (0 : ℝ), blockMass Q (C t)) ≤
        ∑ i, ∑ j, localHeights v a ε i j * Q i j := by
  classical
  intro C
  let U : ι → ι → ℝ := fun i j => min (valHeight v (a i)) (valHeight v (a j))
  have hrepr : (Set.Ioi (0 : ℝ)).indicator (fun t => blockMass Q (C t)) = layer Q U := by
    funext t
    by_cases ht : 0 < t
    · simpa [ht, Set.indicator, Set.mem_Ioi, C, U] using
        (origin_layer Q (fun i => valHeight v (a i)) ht).symm
    · simp [Set.indicator, Set.mem_Ioi, ht, layer_of_nonpos _ _ (le_of_not_gt ht)]
  have hW : ∀ i j, 0 ≤ localHeights v a ε i j := by
    intro i j
    by_cases e : i = j
    · simp [localHeights, e, add_nonneg (hint j) hε]
    · have hne' : a i - a j ≠ 0 := sub_ne_zero.mpr (fun h => e (ha h))
      have hh (k : ι) : (0 : WithTop ℝ) ≤ v (a k) := by
        rw [← coe_valHeight v (hne k)]
        exact_mod_cast hint k
      have hsub := v.map_le_sub (hh i) (hh j)
      rw [← coe_valHeight v hne'] at hsub
      rw [localHeights, if_neg e]
      exact_mod_cast hsub
  constructor
  · exact integral_nonneg fun t => blockMass_nonneg hQ _
  · rw [← integral_indicator measurableSet_Ioi, hrepr, ← integral_layer _ _ hW]
    exact integral_mono (integrable_layer _ _) (integrable_layer _ _)
      (origin_le_layer v a ha hne hε hsep hQ)

/-- Formula (3.9) for an exact valuation packet. -/
theorem exact_packet (Q : Matrix ι ι ℝ) (C : Finset ι) (h : ℝ) (W : Matrix ι ι ℝ)
    (hw : ∀ i j, W i j = if i ∈ C ∧ j ∈ C then h else 0) :
    (∑ i, ∑ j, W i j * Q i j) = h * blockMass Q C := by
  simp only [blockMass, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hij : i ∈ C ∧ j ∈ C <;> simp [hw, hij]

end Laguerre.Energy
