import Laguerre.RootBoundaryActualLabels

/-!
# The boundary sign from the complete ordered-family argument

All parameters are now covered: the ordered crossing induction supplies
the intervening regular intervals, positive-root geometry handles the
left tail, and continuity supplies singular fibers. Exhaustion by the
ordered family then proves the sign for every normalized actual modulus.
This gives a second, independently assembled route to the uniform root gap.
-/

noncomputable section
namespace Laguerre
open Polynomial Complex Set

/-- The actual modulus boundary sign is proved in every degree at least
two, without a boundary-label, sign, or representing-measure hypothesis. -/
theorem modulusBoundarySign_of_two_le {n : ℕ} (hn : 2≤n) : ModulusBoundarySign n := by
  obtain ⟨B⟩ := exists_orderedRootLogFamily hn
  apply B.modulusBoundarySign_of_regular_family hn
  intro i t ht ht0
  by_cases hleft : t≤-(n:ℝ)
  · exact (B.boundary_modulus_im_eq_zero_on_tail (by omega) i hleft).ge
  · obtain ⟨m,hm,htm⟩ := regular_nonpositive_parameter_interval ht ht0 (lt_of_not_ge hleft)
    exact B.modulus_boundary_im_nonneg_on_interval hn i hm htm

/-- The Schur-strength root gap, obtained from the independently proved
global ordering and boundary sign of the actual root family. -/
theorem root_gap_via_ordered_boundary {n : ℕ} (hn : 2≤n) {s : ℝ} (hs : 1≤s)
    {z : ℂ} (hz : (H n (s:ℂ)).IsRoot z) :
    schurConstant*((n:ℝ)+1)<‖z‖-s+1 :=
  root_gap_of_modulus_boundary_sign (modulusBoundarySign_of_two_le hn) hs hz

end Laguerre
