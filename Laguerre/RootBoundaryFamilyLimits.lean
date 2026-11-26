import Laguerre.RootBoundaryFamily
import Laguerre.RootBoundaryStrip

/-!
# The labelled roots exhaust regular real boundary fibers

Distinct global branches cannot coalesce at a regular real parameter.
Continue all branches through one common regular ball, use uniqueness
there, then compare with their already distinct upper-half-plane values.
Degree counting gives exhaustion of the actual boundary fiber.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set
open scoped Classical Topology

namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)

theorem boundary_isRoot (hn : 0<n) (i : Fin n) (t : ℝ) :
    (H n (t:ℂ)).IsRoot (upperRootExtension (B.root i) t) := by
  have h := continuousOn_upperRootExtension hn
    ((B.root_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
    (fun s hs => B.isRoot i s (rootUpperHalfPlane_subset_slitPlane hs))
  exact h.2.2 t (by simp [rootClosedUpperHalfPlane])

theorem boundary_fiber_injective (hn : 0<n) {t : ℝ}
    (ht : IsRegularRootParameter n (t:ℂ)) :
    Function.Injective (fun i => upperRootExtension (B.root i) t) := by
  obtain ⟨ε,hε,hregular⟩ := exists_regular_parameter_ball ht
  let U := Metric.ball (t:ℂ) ε
  let a : ℂ := (t:ℂ)+(ε/2:ℝ)*I
  have haim : a∈rootUpperHalfPlane := by
    change 0<a.im
    simp only [a,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,mul_one,Complex.I_re,mul_zero,add_zero,zero_add]
    positivity
  have haball : a∈U := by
    change dist a (t:ℂ)<ε
    rw [dist_eq_norm]
    dsimp [a]
    rw [add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<ε/2)]
    linarith
  have hUsc : IsSimplyConnected U := by
    have := (convex_ball (t:ℂ) ε).contractibleSpace ⟨a,haball⟩
    exact SimplyConnectedSpace.ofContractible U
  choose f L hf hL hr hfeq hLeq using
    (fun i : Fin n => exists_root_log_extension_to_convex hn
      ((B.root_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
      ((B.log_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
      (fun s hs => B.isRoot i s (rootUpperHalfPlane_subset_slitPlane hs))
      (fun s hs => B.exp_log i s (rootUpperHalfPlane_subset_slitPlane hs))
      Metric.isOpen_ball (convex_ball (t:ℂ) ε) hregular ⟨haball,haim⟩)
  have hval (i : Fin n) : upperRootExtension (B.root i) t=f i t :=
    upperRootExtension_eq_of_local_extension Metric.isOpen_ball
      (hf i).continuousOn (hfeq i) (Metric.mem_ball_self hε)
  intro i j hij
  have heq : f i t=f j t := (hval i).symm.trans (hij.trans (hval j))
  have hglob := global_root_branch_unique hn Metric.isOpen_ball hUsc hregular
    (hf i).continuousOn (hf j).continuousOn (fun s hs => (hr i s hs).1)
    (fun s hs => (hr j s hs).1) (Metric.mem_ball_self hε) heq
  apply B.fiber_injective a (rootUpperHalfPlane_subset_slitPlane haim)
  exact (hfeq i ⟨haball,haim⟩).trans
    ((hglob haball).trans (hfeq j ⟨haball,haim⟩).symm)

theorem boundary_fiber_surjective (hn : 0<n) {t : ℝ}
    (ht : IsRegularRootParameter n (t:ℂ)) {z : ℂ} (hz : (H n (t:ℂ)).IsRoot z) :
    ∃ i, upperRootExtension (B.root i) t=z := by
  let W : Fin n → (H n (t:ℂ)).rootSet ℂ := fun i =>
    ⟨upperRootExtension (B.root i) t,(monic_H n (t:ℂ)).mem_rootSet.mpr
      (by simpa using (B.boundary_isRoot hn i t).eq_zero)⟩
  have hWi : Function.Injective W :=
    fun i j h => B.boundary_fiber_injective hn ht (congrArg Subtype.val h)
  have hcard : Fintype.card ((H n (t:ℂ)).rootSet ℂ)=n := by
    rw [Polynomial.card_rootSet_eq_natDegree (separable_H_of_regular_parameter ht)
      (IsAlgClosed.splits _),natDegree_H]
  have hWs : Function.Surjective W :=
    ((Fintype.bijective_iff_injective_and_card W).mpr
      ⟨hWi,by rw [Fintype.card_fin,hcard]⟩).2
  obtain ⟨i,hi⟩ := hWs ⟨z,(monic_H n (t:ℂ)).mem_rootSet.mpr (by simpa using hz.eq_zero)⟩
  exact ⟨i,congrArg Subtype.val hi⟩

end OrderedRootLogFamily
end Laguerre
