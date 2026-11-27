import Laguerre.HermiteScaling
import Laguerre.Hermite
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A complete ordered family of positive Hermite nodes

The even Hermite polynomial has exactly half its roots on each open
imaginary half-axis. This module constructs the increasing positive nodes
and proves that their positive and negative imaginary multiples exhaust
the actual polynomial roots. No root-count or choice-of-nodes hypothesis
is required.
-/

noncomputable section
namespace Laguerre.Hermite

open Polynomial Finset Complex

/-- The `b` positive imaginary Hermite roots admit a strictly increasing
enumeration, and the two signs of this family exhaust all `2*b` roots. -/
theorem exists_ordered_positive_nodes (b : ℕ) :
    ∃ node : Fin b → ℝ, StrictMono node ∧ (∀ j, 0 < node j) ∧
      (∀ j, hermiteValue ((node j : ℂ)*I) (2*b) = 0) ∧
      (∀ w : ℂ, hermiteValue w (2*b) = 0 →
        ∃ j, w = (node j : ℂ)*I ∨ w = -((node j : ℂ)*I)) := by
  classical
  let P := hermiteScaling (2*b) (0:ℂ)
  have hm : P.Monic := by
    rw [show P = (hermite (2*b)).map (Int.castRingHom ℂ) by
      simp only [P, hermiteScaling_zero]]
    exact (hermite_monic_and_degree (2*b)).1.map _
  have hd : P.natDegree = 2*b := by
    rw [show P = (hermite (2*b)).map (Int.castRingHom ℂ) by
      simp only [P, hermiteScaling_zero], (hermite_monic_and_degree (2*b)).1.natDegree_map]
    exact (hermite_monic_and_degree (2*b)).2
  have heval (w : ℂ) : P.eval w = hermiteValue w (2*b) := by
    simp only [P, hermiteScaling_zero, hermiteValue, ← algebraMap_int_eq,
      eval_map_algebraMap]
  have hsep : P.Separable := by
    rw [Polynomial.separable_def]
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ P P.derivative).mpr
    intro w
    by_cases hw : hermiteValue w (2*b) = 0
    · right
      have h := derivative_hermite_ne_zero_of_aeval_eq_zero hw
      simpa [P, hermiteScaling_zero, derivative_map, ← algebraMap_int_eq,
        aeval_def] using h
    · left
      simpa [aeval_def, heval] using hw
  let S := P.roots.toFinset
  have hmem (w : ℂ) : w ∈ S ↔ hermiteValue w (2*b) = 0 := by
    simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hm.ne_zero,
      Polynomial.IsRoot.def, heval]
  have hcard : S.card = 2*b := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans hd
  have hneg (w : ℂ) (hw : w ∈ S) : -w ∈ S := by
    rw [hmem, hermiteValue_neg, (hmem w).mp hw, mul_zero]
  have hre (w : ℂ) (hw : w ∈ S) : w.re = 0 :=
    re_eq_zero_of_hermite_root ((hmem w).mp hw)
  have him (w : ℂ) (hw : w ∈ S) : w.im ≠ 0 := by
    intro he
    have hz : w = 0 := Complex.ext (hre w hw) he
    exact hermiteValue_zero_even_ne b (hz ▸ (hmem w).mp hw)
  let A := S.filter (fun w => 0 < w.im)
  let C := S.filter (fun w => ¬ 0 < w.im)
  have hAC : A.card = C.card := by
    apply Finset.card_bij (fun w _ => -w)
    · intro w hw
      obtain ⟨hws, hwp⟩ := Finset.mem_filter.mp hw
      apply Finset.mem_filter.mpr
      exact ⟨hneg w hws, by simpa only [Complex.neg_im, neg_pos] using not_lt.mpr hwp.le⟩
    · intro w hw v hv h
      exact neg_injective h
    · intro w hw
      obtain ⟨hws, hwp⟩ := Finset.mem_filter.mp hw
      refine ⟨-w, Finset.mem_filter.mpr ⟨hneg w hws, ?_⟩, neg_neg w⟩
      simp only [Complex.neg_im]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hwp) (him w hws))
  have hAcard : A.card = b := by
    have hh := Finset.card_filter_add_card_filter_not (s := S) (fun w => 0 < w.im)
    change A.card + C.card = S.card at hh
    omega
  let a : A → ℝ := fun w => w.val.im
  have ha : Function.Injective a := by
    intro w v he
    apply Subtype.ext
    apply Complex.ext
    · rw [hre w.val (Finset.mem_filter.mp w.property).1,
        hre v.val (Finset.mem_filter.mp v.property).1]
    · exact he
  let : LinearOrder A := LinearOrder.lift' a ha
  let e : Fin b ≃o A := Fintype.orderIsoFinOfCardEq A (by simpa using hAcard)
  let node : Fin b → ℝ := fun j => (e j).val.im
  have hrepr (j : Fin b) : (node j : ℂ)*I = (e j).val := by
    apply Complex.ext
    · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_self] using
        (hre (e j).val (Finset.mem_filter.mp (e j).property).1).symm
    · simp [node]
  refine ⟨node, e.strictMono, ?_, ?_, ?_⟩
  · intro j
    exact (Finset.mem_filter.mp (e j).property).2
  · intro j
    rw [hrepr]
    exact (hmem _).mp (Finset.mem_filter.mp (e j).property).1
  · intro w hw
    have hws := (hmem w).mpr hw
    by_cases hp : 0 < w.im
    · let v : A := ⟨w, Finset.mem_filter.mpr ⟨hws, hp⟩⟩
      refine ⟨e.symm v, Or.inl ?_⟩
      rw [hrepr, e.apply_symm_apply]
    · let v : A := ⟨-w, Finset.mem_filter.mpr ⟨hneg w hws,
        by simpa only [Complex.neg_im] using
          neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) (him w hws))⟩⟩
      refine ⟨e.symm v, Or.inr ?_⟩
      rw [hrepr, e.apply_symm_apply]
      exact (neg_neg w).symm

end Laguerre.Hermite
