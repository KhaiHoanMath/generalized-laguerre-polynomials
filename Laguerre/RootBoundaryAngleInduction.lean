import Laguerre.RootBoundaryEscaped
import Laguerre.RootBoundaryFamily

/-!
# Normalized boundary angles of the actual global family

Induction through the singular fibers proves, for every prescribed
label, that its carried angle on each intervening interval is either
strictly between zero and `2π` everywhere or identically `2π`. The latter
case is exactly a positive real root. This is proved for the actual
continued family, without a boundary-sign or label-state assumption.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology

/-- A carried logarithm is active or has already reached angle `2π`
throughout the indicated regular real interval. -/
def BoundaryLogState (L : ℂ → ℂ) (m : ℕ) : Prop :=
  (∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
    (upperRootExtension L t).im∈Ioo (0:ℝ) (2*Real.pi)) ∨
  (∀ t : ℝ, t∈Ioo (-(m:ℝ)) (1-(m:ℝ)) → (upperRootExtension L t).im=2*Real.pi)

theorem root_interval_succ (m : ℕ) :
    Ioo (-((m+1:ℕ):ℝ)) (1-((m+1:ℕ):ℝ))=Ioo (-(m:ℝ)-1) (-(m:ℝ)) := by
  congr 1 <;> push_cast <;> ring

/-- One complete singular crossing preserves the active/escaped
alternative for every actual branch and its carried logarithm. -/
theorem boundary_log_state_step {n m : ℕ} (hm : m<n)
    {F L : ℂ → ℂ} (hF : ContinuousOn F rootUpperHalfPlane)
    (hL : ContinuousOn L rootUpperHalfPlane)
    (hFr : ∀ s∈rootUpperHalfPlane, (H n s).IsRoot (F s))
    (he : ∀ s∈rootUpperHalfPlane, Complex.exp (L s)=F s)
    (hstate : BoundaryLogState L m) : BoundaryLogState L (m+1) := by
  unfold BoundaryLogState
  rw [root_interval_succ]
  rcases hstate with hactive | hescaped
  · exact boundary_log_band_crossing_active hm hF hL hFr he hactive
  · exact Or.inr (boundary_log_band_crossing_escaped hm hF hL hFr he hescaped)

namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)

/-- The actual canonical upper boundary angle of a carried label. -/
def boundaryAngle (i : Fin n) (t : ℝ) : ℝ := (upperRootExtension (B.log i) t).im

theorem upper_log_eq_on_positive (i : Fin n) {s : ℝ} (hs : 0<s) :
    upperRootExtension (B.log i) s=B.log i s := by
  apply extendFrom_eq
  · rw [closure_rootUpperHalfPlane]
    simp [rootClosedUpperHalfPlane]
  · exact (B.log_analytic i s (Complex.ofReal_mem_slitPlane.mpr hs)).continuousAt.continuousWithinAt

/-- Every actual label has its normalized active/escaped state on every
regular interval down to the final singular fiber. -/
theorem boundary_state (hn : 0<n) (i : Fin n) {m : ℕ} (hm : m≤n) :
    BoundaryLogState (B.log i) m := by
  induction m with
  | zero =>
    left
    intro t ht
    have ht0 : 0<t := by simpa using ht.1
    rw [B.upper_log_eq_on_positive i ht0]
    exact B.positive_range hn i ht0
  | succ m ih =>
    exact boundary_log_state_step (by omega)
      ((B.root_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
      ((B.log_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
      (fun s hs => B.isRoot i s (rootUpperHalfPlane_subset_slitPlane hs))
      (fun s hs => B.exp_log i s (rootUpperHalfPlane_subset_slitPlane hs)) (ih (by omega))

/-- Actual carried angles lie in the half-closed normalized band. -/
theorem boundary_angle_mem (hn : 0<n) (i : Fin n) {m : ℕ} (hm : m≤n)
    {t : ℝ} (ht : t∈Ioo (-(m:ℝ)) (1-(m:ℝ))) :
    B.boundaryAngle i t∈Ioc (0:ℝ) (2*Real.pi) := by
  rcases B.boundary_state hn i hm with hactive | hescaped
  · exact ⟨(hactive t ht).1,(hactive t ht).2.le⟩
  · change 0<(upperRootExtension (B.log i) t).im ∧ (upperRootExtension (B.log i) t).im≤2*Real.pi
    rw [hescaped t ht]
    exact ⟨by positivity,le_rfl⟩

/-- Within the normalized band, precisely angle `2π` represents a
positive real boundary root. -/
theorem boundary_angle_eq_two_pi_iff_positive (hn : 0<n) (i : Fin n)
    {m : ℕ} (hm : m≤n) {t : ℝ} (ht : t∈Ioo (-(m:ℝ)) (1-(m:ℝ))) :
    B.boundaryAngle i t=2*Real.pi ↔
      (upperRootExtension (B.root i) t).im=0 ∧ 0<(upperRootExtension (B.root i) t).re := by
  have he := exp_upper_root_log_boundary hn
    ((B.root_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
    ((B.log_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane)
    (fun s hs => B.isRoot i s (rootUpperHalfPlane_subset_slitPlane hs))
    (fun s hs => B.exp_log i s (rootUpperHalfPlane_subset_slitPlane hs))
    (regular_parameter_of_mem_rootRegularStrip n m ht)
  rw [←he]
  constructor
  · intro hang
    exact exp_positive_of_im_eq_endpoint (Or.inr hang)
  · intro hpositive
    rcases B.boundary_state hn i hm with hactive | hescaped
    · exact False.elim (exp_not_positive_of_im_mem_Ioo (hactive t ht) hpositive)
    · exact hescaped t ht

end OrderedRootLogFamily
end Laguerre
