import Laguerre.RootBoundaryOrderCrossing
import Laguerre.RootBoundaryFamilyLimits

/-!
# Monotonicity of the carried label order on the real boundary

The globally initialized labels retain their argument order through all
singular fibers. Active labels keep strict order by the resolved-germ
crossing theorem; labels which have reached `2π` remain there.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Filter
open scoped Topology
namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)

theorem root_continuous_upper (i : Fin n) : ContinuousOn (B.root i) rootUpperHalfPlane :=
  (B.root_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane

theorem log_continuous_upper (i : Fin n) : ContinuousOn (B.log i) rootUpperHalfPlane :=
  (B.log_analytic i).continuousOn.mono rootUpperHalfPlane_subset_slitPlane

theorem upper_isRoot (i : Fin n) (s : ℂ) (hs : s∈rootUpperHalfPlane) : (H n s).IsRoot (B.root i s) :=
  B.isRoot i s (rootUpperHalfPlane_subset_slitPlane hs)

theorem upper_exp_log (i : Fin n) (s : ℂ) (hs : s∈rootUpperHalfPlane) : Complex.exp (B.log i s)=B.root i s :=
  B.exp_log i s (rootUpperHalfPlane_subset_slitPlane hs)

theorem boundary_exp_log (hn : 0<n) (i : Fin n) {t : ℝ}
    (ht : IsRegularRootParameter n (t:ℂ)) :
    Complex.exp (upperRootExtension (B.log i) t)=upperRootExtension (B.root i) t :=
  exp_upper_root_log_boundary hn (B.root_continuous_upper i) (B.log_continuous_upper i)
    (B.upper_isRoot i) (B.upper_exp_log i) ht

/-- A normalized active angle differs from the angle of every other
label in the same regular real fiber. -/
theorem boundary_angles_ne (hn : 2≤n) {i j : Fin n} (hij : i≠j) {t : ℝ}
    (ht : IsRegularRootParameter n (t:ℂ))
    (hi : B.boundaryAngle i t∈Ioo (0:ℝ) (2*Real.pi)) :
    B.boundaryAngle i t≠B.boundaryAngle j t := by
  apply root_logs_im_ne hn
  · rw [B.boundary_exp_log (by omega) i ht]
    exact B.boundary_isRoot (by omega) i t
  · rw [B.boundary_exp_log (by omega) j ht]
    exact B.boundary_isRoot (by omega) j t
  · exact exp_not_positive_of_im_mem_Ioo hi
  · rw [B.boundary_exp_log (by omega) i ht,B.boundary_exp_log (by omega) j ht]
    exact fun he => hij (B.boundary_fiber_injective (by omega) ht he)

/-- The original label order is preserved on every negative regular
interval, with equality allowed only among escaped positive labels. -/
theorem boundary_monotone (hn : 2≤n) {m : ℕ} (hm : m≤n)
    {t : ℝ} (ht : t∈Ioo (-(m:ℝ)) (1-(m:ℝ))) : Monotone (fun i => B.boundaryAngle i t) := by
  have hn0 : 0<n := by omega
  induction m generalizing t with
  | zero =>
    have ht0 : 0<t := by simpa using ht.1
    simpa only [boundaryAngle,B.upper_log_eq_on_positive _ ht0] using (B.positive_order hn ht0).monotone
  | succ m ih =>
    have hm0 : m<n := by omega
    have htleft : t∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) := by rw [←root_interval_succ]; exact ht
    intro i j hij
    by_cases heq : i=j
    · subst j
      exact le_rfl
    have hijlt : i<j := lt_of_le_of_ne hij heq
    rcases B.boundary_state hn0 j (show m≤n by omega) with hactiveJ | hescapedJ
    · rcases B.boundary_state hn0 i (show m≤n by omega) with hactiveI | hescapedI
      · have horder : ∀ s : ℝ, s∈Ioo (-(m:ℝ)) (1-(m:ℝ)) →
            (upperRootExtension (B.log i) s).im<(upperRootExtension (B.log j) s).im := by
          intro s hs
          exact lt_of_le_of_ne (ih (by omega) hs hij)
            (B.boundary_angles_ne hn heq (regular_parameter_of_mem_rootRegularStrip n m hs) (hactiveI s hs))
        have hne : ∃ s∈rootUpperHalfPlane, B.root i s≠B.root j s := by
          refine ⟨Complex.I,by simp [rootUpperHalfPlane],?_⟩
          exact fun he => heq (B.fiber_injective Complex.I
            (rootUpperHalfPlane_subset_slitPlane (by simp [rootUpperHalfPlane])) he)
        have hbdne : ∀ s : ℝ, s∈Ioo (-(m:ℝ)-1) (-(m:ℝ)) →
            upperRootExtension (B.root i) s≠upperRootExtension (B.root j) s :=
          fun s hs he => heq (B.boundary_fiber_injective hn0 (regular_parameter_left_interval n m hs) he)
        exact (boundary_order_crossing_active hn hm0
          (B.root_continuous_upper i) (B.root_continuous_upper j)
          (B.log_continuous_upper i) (B.log_continuous_upper j)
          (B.upper_isRoot i) (B.upper_isRoot j) (B.upper_exp_log i) (B.upper_exp_log j)
          hactiveI hactiveJ horder hne hbdne t htleft).le
      · have hs : (1/2-(m:ℝ))∈Ioo (-(m:ℝ)) (1-(m:ℝ)) := by constructor <;> linarith
        have hmono := ih (by omega) hs hij
        have hei := hescapedI _ hs
        have hjhi := (hactiveJ _ hs).2
        change (upperRootExtension (B.log i) ((1/2-(m:ℝ):ℝ):ℂ)).im≤
          (upperRootExtension (B.log j) ((1/2-(m:ℝ):ℝ):ℂ)).im at hmono
        linarith
    · have hej := boundary_log_band_crossing_escaped hm0
        (B.root_continuous_upper j) (B.log_continuous_upper j)
        (B.upper_isRoot j) (B.upper_exp_log j) hescapedJ t htleft
      have hib := (B.boundary_angle_mem hn0 i hm ht).2
      change B.boundaryAngle i t≤(upperRootExtension (B.log j) t).im
      rw [hej]
      exact hib

end OrderedRootLogFamily
end Laguerre
