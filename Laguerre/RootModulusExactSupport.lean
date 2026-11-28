import Laguerre.RootBoundarySharpDensity
import Laguerre.BoundaryDensitySupport
import Laguerre.RootOriginLabels

/-!
# Exact support of the root-modulus measure

For the branch with label `i`, the boundary-density measure on the real
line has support exactly `[0,n-1-min(i,n-1-i)]`. The smaller member `j`
of the conjugate pair therefore has support `[0,n-1-j]`, as in the paper.
`RootOriginLabels` proves that these are the near-origin phase labels.
-/

noncomputable section
namespace Laguerre
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)

/-- The exact real-line support of the boundary-density candidate for
one normalized ordered branch. -/
theorem candidate_map_support (hn : 2≤n) (i : Fin n) :
    (Measure.map (fun t : Icc (0 : ℝ) ((n:ℝ)-1) => (t:ℝ))
      (rootBoundaryCandidateMeasure n (B.modulus i))).support =
        Icc 0 (supportLength i:ℝ) := by
  rw [B.candidate_map_eq_boundary_density hn i]
  apply support_withDensity_Ioo
  · exact_mod_cast supportLength_pos hn i
  · exact (B.measurable_boundary_density hn i).ennreal_ofReal
  · exact B.ae_boundary_density_ne_zero_iff hn i

/-- The smaller label in a conjugate pair is exactly the paper's
`j`, and its support endpoint is `n-1-j`. -/
theorem candidate_map_support_of_le_rev (hn : 2≤n) (i : Fin n)
    (hi : i.val≤(Fin.rev i).val) :
    (Measure.map (fun t : Icc (0 : ℝ) ((n:ℝ)-1) => (t:ℝ))
      (rootBoundaryCandidateMeasure n (B.modulus i))).support =
        Icc 0 ((n:ℝ)-1-(i.val:ℝ)) := by
  rw [B.candidate_map_support hn i]
  have hi' : i.val≤n-1 := by omega
  simp only [supportLength,min_eq_left hi,Nat.cast_sub hi',
    Nat.cast_sub (by omega : 1≤n),Nat.cast_one]

end OrderedRootLogFamily
end Laguerre
