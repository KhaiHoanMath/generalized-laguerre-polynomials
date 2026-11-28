import Laguerre.RootBoundaryExactCount
import Laguerre.RootBoundaryStrictAngles
import Laguerre.BernsteinSharpMassBounds
import Laguerre.RootBoundaryDensity

/-!
# Exact interval signs of the actual root-modulus density

The exact number of active labels and the strict complementary-angle
inequalities give positive density between every pair of consecutive
integers below the branch endpoint. Above that endpoint the density is
zero, including at the singular integer fibers by continuity. Removing
the countable integer set gives the exact almost-everywhere positivity
interval. The final lemmas give positive mass and strict Bernstein bounds.
-/

noncomputable section
namespace Laguerre
open Polynomial Set Complex Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
attribute [local instance] Measure.Subtype.measureSpace
namespace OrderedRootLogFamily
variable {n : ℕ} (B : OrderedRootLogFamily n)

/-- The endpoint associated with an unordered conjugate pair of labels. -/
def supportLength (i : Fin n) : ℕ := n-1-min i.val (Fin.rev i).val

lemma supportLength_pos (hn : 2≤n) (i : Fin n) : 0<supportLength i := by
  have hi := i.isLt
  have hleft := min_le_left i.val (Fin.rev i).val
  have hright := min_le_right i.val (Fin.rev i).val
  simp only [Fin.val_rev] at hright
  dsimp [supportLength]
  omega

lemma supportLength_le (i : Fin n) : supportLength i≤n-1 := Nat.sub_le _ _

lemma boundary_modulus_im_pos_iff_interval (hn : 2≤n) (i : Fin n)
    {m : ℕ} (hm0 : 0<m) (hm : m≤n) {t : ℝ}
    (ht : t∈Set.Ioo (-(m:ℝ)) (1-(m:ℝ))) :
    0<(upperRootExtension (B.modulus i) t).im ↔ min i.val (Fin.rev i).val<n-m := by
  have hlabels := B.boundary_angle_labels_exact hn hm ht
  rw [B.boundary_modulus_eq (by omega) i (regular_parameter_of_mem_rootRegularStrip n m ht)]
  exact hlabels.paired_modulus_im_pos_iff (by omega) (by simp only [Fin.val_rev]; omega)

lemma boundary_modulus_im_eq_zero_interval (hn : 2≤n) (i : Fin n)
    {m : ℕ} (hm : m≤n) {t : ℝ} (ht : t∈Set.Ioo (-(m:ℝ)) (1-(m:ℝ)))
    (hescaped : n-m≤min i.val (Fin.rev i).val) :
    (upperRootExtension (B.modulus i) t).im=0 := by
  have hlabels := B.boundary_angle_labels_exact hn hm ht
  rw [B.boundary_modulus_eq (by omega) i (regular_parameter_of_mem_rootRegularStrip n m ht)]
  exact hlabels.paired_modulus_im_eq_zero hescaped

lemma boundary_modulus_im_pos_on_support_interval (hn : 2≤n) (i : Fin n)
    {m : ℕ} (hm : m<supportLength i) {t : ℝ} (ht : t∈Set.Ioo (m:ℝ) (m+1:ℝ)) :
    0<(upperRootExtension (B.modulus i) (-(t:ℂ))).im := by
  have hmn : m+1≤n := by have := supportLength_le i; omega
  have hneg : -t∈Set.Ioo (-((m+1:ℕ):ℝ)) (1-((m+1:ℕ):ℝ)) := by
    push_cast
    constructor <;> linarith [ht.1,ht.2]
  have hactive : min i.val (Fin.rev i).val<n-(m+1) := by
    simp only [supportLength,Fin.val_rev] at hm ⊢
    omega
  simpa only [Complex.ofReal_neg] using
    (B.boundary_modulus_im_pos_iff_interval hn i (by omega) hmn hneg).mpr hactive

lemma boundary_density_pos_on_support_interval (hn : 2≤n) (i : Fin n)
    {m : ℕ} (hm : m<supportLength i) {t : ℝ} (ht : t∈Set.Ioo (m:ℝ) (m+1:ℝ)) :
    0<rootModulusBoundaryDensity (B.modulus i) t := by
  apply div_pos (B.boundary_modulus_im_pos_on_support_interval hn i hm ht)
  apply mul_pos Real.pi_pos
  exact lt_of_le_of_lt (Nat.cast_nonneg _) ht.1

lemma boundary_modulus_im_eq_zero_on_support_tail_regular (hn : 2≤n) (i : Fin n)
    {t : ℝ} (hreg : IsRegularRootParameter n (t:ℂ))
    (ht : t≤-(supportLength i:ℝ)) :
    (upperRootExtension (B.modulus i) t).im=0 := by
  by_cases htail : t≤-(n:ℝ)
  · exact B.boundary_modulus_im_eq_zero_on_tail (by omega) i htail
  · have ht0 : t≤0 := by have := Nat.cast_nonneg (α:=ℝ) (supportLength i); linarith
    obtain ⟨m,hm,hmt⟩ := regular_nonpositive_parameter_interval hreg ht0 (lt_of_not_ge htail)
    apply B.boundary_modulus_im_eq_zero_interval hn i hm hmt
    have hml : (supportLength i:ℝ)<m := by linarith [hmt.1]
    have hml' : supportLength i<m := by exact_mod_cast hml
    simp only [supportLength,Fin.val_rev] at hml' ⊢
    omega

lemma boundary_modulus_im_eq_zero_on_support_tail (hn : 2≤n) (i : Fin n)
    {t : ℝ} (ht : t≤-(supportLength i:ℝ)) :
    (upperRootExtension (B.modulus i) t).im=0 := by
  have hc := Complex.continuous_im.comp (B.continuous_boundary_modulus (by omega) i)
  have hlim : Tendsto (fun s : ℝ => (upperRootExtension (B.modulus i) s).im)
      (𝓝[<] t) (𝓝 (upperRootExtension (B.modulus i) t).im) :=
    (hc.tendsto t).mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_regular_parameter_left n t,self_mem_nhdsWithin] with s hs hst
  exact (B.boundary_modulus_im_eq_zero_on_support_tail_regular hn i hs
    (le_trans (le_of_lt hst) ht)).symm

lemma boundary_density_eq_zero_on_support_tail (hn : 2≤n) (i : Fin n)
    {t : ℝ} (ht : (supportLength i:ℝ)≤t) :
    rootModulusBoundaryDensity (B.modulus i) t=0 := by
  unfold rootModulusBoundaryDensity
  have he := B.boundary_modulus_im_eq_zero_on_support_tail hn i (t:=-t) (by linarith)
  simp only [Complex.ofReal_neg] at he
  rw [he,zero_div]

lemma boundary_density_eq_zero_of_nonpos (hn : 2≤n) (i : Fin n)
    {t : ℝ} (ht : t≤0) : rootModulusBoundaryDensity (B.modulus i) t=0 := by
  by_cases hz : t=0
  · simp [rootModulusBoundaryDensity,hz]
  have hs : 0 < -t := neg_pos.mpr (lt_of_le_of_ne ht hz)
  have he : upperRootExtension (B.modulus i) ((-t:ℝ):ℂ)=B.modulus i ((-t:ℝ):ℂ) := by
    apply extendFrom_eq
    · simp [closure_rootUpperHalfPlane,rootClosedUpperHalfPlane]
    · exact (B.modulus_analytic i _ (Complex.ofReal_mem_slitPlane.mpr hs)).continuousAt.continuousWithinAt
  unfold rootModulusBoundaryDensity
  rw [←Complex.ofReal_neg,he,B.modulus_positive_axis hn i hs]
  simp

lemma measurable_boundary_density (hn : 2≤n) (i : Fin n) :
    Measurable (rootModulusBoundaryDensity (B.modulus i)) := by
  have hc : Continuous (fun t : ℝ => (upperRootExtension (B.modulus i) (-(t:ℂ))).im) := by
    simpa only [Function.comp_def,Complex.ofReal_neg] using
      (Complex.continuous_im.comp (B.continuous_boundary_modulus (by omega) i)).comp continuous_neg
  exact hc.measurable.div (measurable_const.mul measurable_id)

lemma ae_boundary_density_ne_zero_iff (hn : 2≤n) (i : Fin n) :
    ∀ᵐ t : ℝ ∂volume, ENNReal.ofReal (rootModulusBoundaryDensity (B.modulus i) t)≠0 ↔
      t∈Set.Ioo 0 (supportLength i:ℝ) := by
  filter_upwards [(Set.countable_range (fun m : ℕ => (m:ℝ))).ae_notMem volume] with t ht
  constructor
  · intro hnonzero
    by_contra hnot
    rcases not_and_or.mp hnot with hleft | hright
    · exact hnonzero (by rw [B.boundary_density_eq_zero_of_nonpos hn i (le_of_not_gt hleft),ENNReal.ofReal_zero])
    · exact hnonzero (by rw [B.boundary_density_eq_zero_on_support_tail hn i (le_of_not_gt hright),ENNReal.ofReal_zero])
  · intro hinside
    have hm : ⌊t⌋₊<supportLength i := (Nat.floor_lt hinside.1.le).mpr hinside.2
    have hlo : (⌊t⌋₊:ℝ)<t := by
      apply lt_of_le_of_ne (Nat.floor_le hinside.1.le)
      intro he
      exact ht ⟨⌊t⌋₊,he⟩
    have hpos := B.boundary_density_pos_on_support_interval hn i hm ⟨hlo,Nat.lt_floor_add_one t⟩
    exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- Viewed on the real line, the subtype candidate is the full boundary
measure; its density already vanishes outside the enclosing interval. -/
lemma candidate_map_eq_boundary_density (hn : 2≤n) (i : Fin n) :
    Measure.map (fun t : Set.Icc (0 : ℝ) ((n:ℝ)-1) => (t:ℝ))
        (rootBoundaryCandidateMeasure n (B.modulus i)) =
      volume.withDensity (fun t : ℝ => ENNReal.ofReal (rootModulusBoundaryDensity (B.modulus i) t)) := by
  let d : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (rootModulusBoundaryDensity (B.modulus i) t)
  have hd : Measurable d := (B.measurable_boundary_density hn i).ennreal_ofReal
  have hz (t : ℝ) (ht : t∉Set.Icc 0 ((n:ℝ)-1)) : d t=0 := by
    rcases not_and_or.mp ht with hleft | hright
    · simp only [d,B.boundary_density_eq_zero_of_nonpos hn i (le_of_lt (lt_of_not_ge hleft)),ENNReal.ofReal_zero]
    · have hLn : (supportLength i:ℝ)≤(n:ℝ)-1 := by
        have h := (Nat.cast_le (α:=ℝ)).mpr (supportLength_le i)
        simpa only [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] using h
      simp only [d,B.boundary_density_eq_zero_on_support_tail hn i (by linarith),ENNReal.ofReal_zero]
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg measurable_subtype_coe]
  change (∫⁻ t : Set.Icc (0 : ℝ) ((n:ℝ)-1), g (t:ℝ) ∂volume.withDensity (fun t : Set.Icc (0 : ℝ) ((n:ℝ)-1) => d (t:ℝ))) =
    ∫⁻ t, g t ∂volume.withDensity d
  have hsub : Measurable (fun t : Set.Icc (0 : ℝ) ((n:ℝ)-1) => d t) := hd.comp measurable_subtype_coe
  have hsubg : Measurable (fun t : Set.Icc (0 : ℝ) ((n:ℝ)-1) => g t) := hg.comp measurable_subtype_coe
  rw [lintegral_withDensity_eq_lintegral_mul _ hsub hsubg,
    lintegral_withDensity_eq_lintegral_mul _ hd hg]
  change (∫⁻ t : Set.Icc (0 : ℝ) ((n:ℝ)-1), d t*g t) = ∫⁻ t, d t*g t
  calc
    (∫⁻ t : Set.Icc (0 : ℝ) ((n:ℝ)-1), d t*g t) =
        ∫⁻ t in Set.Icc 0 ((n:ℝ)-1), d t*g t :=
      lintegral_subtype_comap measurableSet_Icc (fun t : ℝ => d t*g t)
    _ = ∫⁻ t, d t*g t := by
      rw [←lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro t
      by_cases ht : t∈Set.Icc 0 ((n:ℝ)-1)
      · simp [ht]
      · simp [ht,hz t ht]

/-- The candidate assigns full mass to the open branch-specific interval. -/
lemma candidate_coordinate_interior_ae (hn : 2≤n) (i : Fin n) :
    ∀ᵐ (t : Set.Icc (0 : ℝ) ((n:ℝ)-1)) ∂rootBoundaryCandidateMeasure n (B.modulus i),
      0<(t:ℝ) ∧ (t:ℝ)<(supportLength i:ℝ) := by
  have hreal : ∀ᵐ t : ℝ ∂volume.withDensity
      (fun t : ℝ => ENNReal.ofReal (rootModulusBoundaryDensity (B.modulus i) t)),
      t∈Set.Ioo 0 (supportLength i:ℝ) := by
    rw [ae_withDensity_iff (B.measurable_boundary_density hn i).ennreal_ofReal]
    filter_upwards [B.ae_boundary_density_ne_zero_iff hn i] with t ht hd
    exact ht.mp hd
  rw [←B.candidate_map_eq_boundary_density hn i] at hreal
  exact (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Ioo).mp hreal

/-- The sharp candidate is nonzero in every degree at least two. -/
lemma candidate_mass_pos (hn : 2≤n) (i : Fin n) :
    0<rootBoundaryCandidateMeasure n (B.modulus i) univ := by
  have he := congrArg (fun ν : Measure ℝ => ν univ) (B.candidate_map_eq_boundary_density hn i)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,Set.preimage_univ] at he
  rw [he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply (lintegral_pos_iff_support (B.measurable_boundary_density hn i).ennreal_ofReal).mpr
  have ha : Function.support (fun t : ℝ => ENNReal.ofReal (rootModulusBoundaryDensity (B.modulus i) t)) =ᵐ[volume]
      Set.Ioo 0 (supportLength i:ℝ) := by
    filter_upwards [B.ae_boundary_density_ne_zero_iff hn i] with t ht
    exact propext ht
  rw [measure_congr ha,Real.volume_Ioo,sub_zero]
  exact ENNReal.ofReal_pos.mpr (by exact_mod_cast supportLength_pos hn i)

/-- The exact branch-specific endpoint gives both sharp strict mass bounds. -/
lemma candidate_strict_bernstein_bounds (hn : 2≤n) (i : Fin n)
    [IsFiniteMeasure (rootBoundaryCandidateMeasure n (B.modulus i))]
    {s : ℝ} (hs : 0<s) :
    (rootBoundaryCandidateMeasure n (B.modulus i) univ).toReal*s/(s+(supportLength i:ℝ)) <
        bernsteinExcess (rootBoundaryCandidateMeasure n (B.modulus i)) s ∧
      bernsteinExcess (rootBoundaryCandidateMeasure n (B.modulus i)) s <
        (rootBoundaryCandidateMeasure n (B.modulus i) univ).toReal :=
  bernsteinExcess_strict_mass_bounds _ hs (B.candidate_mass_pos hn i) (B.candidate_coordinate_interior_ae hn i)

end OrderedRootLogFamily
end Laguerre
