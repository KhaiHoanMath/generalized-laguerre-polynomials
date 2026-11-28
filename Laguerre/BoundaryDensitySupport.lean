import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# Topological support of a positive interval density

A measurable density that is nonzero almost everywhere exactly on an
open set has support equal to its closure, when the reference measure
is positive on nonempty open sets. The real interval specialization
includes both endpoints without requiring pointwise positivity there.
-/

noncomputable section
namespace Laguerre
open Set Filter MeasureTheory
open scoped Topology ENNReal

theorem support_withDensity_of_ae_nonzero_iff
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    {d : X → ℝ≥0∞} (hd : Measurable d) {s : Set X} (hs : IsOpen s)
    (hds : ∀ᵐ x ∂μ, d x≠0 ↔ x∈s) :
    (μ.withDensity d).support=closure s := by
  have hae : ae (μ.withDensity d)=ae (μ.restrict s) := by
    ext p
    change (∀ᵐ x ∂μ.withDensity d, x∈p) ↔ ∀ᵐ x ∂μ.restrict s, x∈p
    rw [ae_withDensity_iff hd,ae_restrict_iff' hs.measurableSet]
    apply Filter.eventually_congr
    filter_upwards [hds] with x hx
    rw [hx]
  have he : (μ.withDensity d).support=(μ.restrict s).support :=
    Set.Subset.antisymm
      (Measure.AbsolutelyContinuous.support_mono (Measure.ae_le_iff_absolutelyContinuous.mp hae.le))
      (Measure.AbsolutelyContinuous.support_mono (Measure.ae_le_iff_absolutelyContinuous.mp hae.ge))
  rw [he]
  apply Set.Subset.antisymm
  · exact fun x hx => (Measure.support_restrict_subset hx).1
  · apply closure_minimal _ Measure.isClosed_support
    simpa only [hs.interior_eq,Measure.support_eq_univ,Set.inter_univ] using
      (Measure.interior_inter_support (μ:=μ) (s:=s))

theorem support_withDensity_Ioo {d : ℝ → ℝ≥0∞} {L : ℝ}
    (hL : 0<L) (hd : Measurable d)
    (hds : ∀ᵐ t : ℝ, d t≠0 ↔ t∈Ioo 0 L) :
    (volume.withDensity d).support=Icc 0 L := by
  rw [support_withDensity_of_ae_nonzero_iff volume hd isOpen_Ioo hds,
    closure_Ioo hL.ne]

end Laguerre
