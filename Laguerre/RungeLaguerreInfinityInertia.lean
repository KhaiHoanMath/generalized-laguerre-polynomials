import Laguerre.RungeLaguerreInfinityAction
import Laguerre.EffectiveRungeGroups

/-!
# Arithmetic decomposition and inertia at infinity

The reflection lies in the actual inertia group of the constructed place.
The opposite pairing is intrinsic: two centered roots have integral sum
exactly when their Hermite labels are opposite. Every arithmetic
decomposition automorphism preserves this pairing, and therefore centralizes
the reflection. This supplies the normalizer condition on the actual
decomposition image, without an assumed local-field identification.
-/

noncomputable section
namespace Laguerre.RungeInfinity
open Polynomial
open scoped PowerSeries LaurentSeries Classical Pointwise

theorem infinityAutomorphism_mem_iff {n : ℕ} (hn : 0 < n) (x : GenericField n) :
    infinityAutomorphism hn x ∈ infinityPlace hn ↔ x ∈ infinityPlace hn := by
  change Valued.v (splittingEmbedding hn (infinityAutomorphism hn x)) ≤ 1 ↔
    Valued.v (splittingEmbedding hn x) ≤ 1
  rw [splittingEmbedding_infinityAutomorphism]
  exact reflection_preserves_integer ℂ _

theorem infinityAutomorphism_mem_decomposition {n : ℕ} (hn : 0 < n) :
    infinityAutomorphism hn ∈ (infinityPlace hn).decompositionSubgroup Base := by
  change infinityAutomorphism hn • infinityPlace hn = infinityPlace hn
  have hi : (infinityAutomorphism hn)⁻¹ = infinityAutomorphism hn :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using infinityAutomorphism_sq hn)
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hi]
  exact infinityAutomorphism_mem_iff hn x

def infinityDecompositionElement {n : ℕ} (hn : 0 < n) :
    (infinityPlace hn).decompositionSubgroup Base :=
  ⟨infinityAutomorphism hn, infinityAutomorphism_mem_decomposition hn⟩

theorem infinityDecompositionElement_mem_inertia {n : ℕ} (hn : 0 < n) :
    infinityDecompositionElement hn ∈ (infinityPlace hn).inertiaSubgroup Base := by
  apply MonoidHom.mem_ker.mpr
  ext x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := infinityPlace hn) x
  change infinityDecompositionElement hn • IsLocalRing.residue (infinityPlace hn) a =
    IsLocalRing.residue (infinityPlace hn) a
  rw [← IsLocalRing.ResidueField.residue_smul]
  apply sub_eq_zero.mp
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff]
  apply (Valuation.mem_maximalIdeal_iff (K := GenericField n) (v := infinityValuation hn)).mpr
  change Valued.v (splittingEmbedding hn (infinityAutomorphism hn a.val - a.val)) < 1
  rw [map_sub, splittingEmbedding_infinityAutomorphism]
  exact reflection_sub_valuation_lt_one ℂ _ a.property

theorem shifted_powerSeries_integral_iff (f : ℂ⟦X⟧) :
    Valued.v ((f : ℂ⸨X⸩) * HahnSeries.single (-1 : ℤ) 1) ≤
      (1 : WithZero (Multiplicative ℤ)) ↔ PowerSeries.constantCoeff f = 0 := by
  rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp (-(0 : ℤ)) by simp,
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  constructor
  · intro h
    have hh := h (-1) (by omega)
    simpa [mul_comm, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe] using hh
  · intro h k hk
    rw [mul_comm, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
    by_cases hk1 : k = -1
    · subst k
      simpa using h
    · have hneg : k - (-1) < 0 := by omega
      simp only [hneg, ↓reduceIte]

def parameter (n : ℕ) : GenericField n :=
  algebraMap Base (GenericField n) (algebraMap ℚ[X] Base Polynomial.X)

def pairedSum {n : ℕ} (hn : 0 < n) (z w : Nodes n) : GenericField n :=
  root hn z + root hn w + 2 * parameter n

theorem splittingEmbedding_pairedSum {n : ℕ} (hn : 0 < n) (z w : Nodes n) :
    splittingEmbedding hn (pairedSum hn z w) =
      (((branch hn z).formalSeries + (branch hn w).formalSeries : ℂ⟦X⟧) : ℂ⸨X⸩) *
        HahnSeries.single (-1 : ℤ) 1 := by
  simp only [pairedSum, map_add, map_mul, map_ofNat, splittingEmbedding_root, parameter,
    AlgHom.commutes]
  change laurentRoot hn z + laurentRoot hn w +
    2 * baseEmbedding (algebraMap ℚ[X] Base Polynomial.X) = _
  rw [baseEmbedding_X]
  simp only [laurentRoot, hermiteLaurentRoot]
  ring

/-- The opposite pairing is characterized by integrality inside the actual field. -/
theorem pairedSum_mem_iff {n : ℕ} (hn : 0 < n) (z w : Nodes n) :
    pairedSum hn z w ∈ infinityPlace hn ↔ w = opposite n z := by
  change Valued.v (splittingEmbedding hn (pairedSum hn z w)) ≤ 1 ↔ _
  rw [splittingEmbedding_pairedSum, shifted_powerSeries_integral_iff, map_add,
    HermiteDiskBranch.constantCoeff_formalSeries,
    HermiteDiskBranch.constantCoeff_formalSeries]
  rw [Subtype.ext_iff, opposite_val]
  exact add_eq_zero_iff_eq_neg'

theorem decomposition_mem_iff {n : ℕ} (hn : 0 < n)
    (g : (infinityPlace hn).decompositionSubgroup Base) (x : GenericField n) :
    g.val x ∈ infinityPlace hn ↔ x ∈ infinityPlace hn := by
  have hg : g.val • infinityPlace hn = infinityPlace hn := g.property
  have he : g.val • x ∈ g.val • infinityPlace hn ↔ x ∈ infinityPlace hn :=
    ValuationSubring.smul_mem_pointwise_smul_iff
  have he' : g.val • x ∈ infinityPlace hn ↔ x ∈ infinityPlace hn := by
    simpa only [hg] using he
  exact he'

theorem pairedSum_rootAction {n : ℕ} (hn : 0 < n) (g : Gal(GenericField n / Base))
    (z w : Nodes n) :
    pairedSum hn (rootAction hn g z) (rootAction hn g w) = g (pairedSum hn z w) := by
  simp only [pairedSum, root_rootAction, map_add, map_mul, map_ofNat, parameter,
    AlgEquiv.commutes]

theorem decomposition_commutes_opposite {n : ℕ} (hn : 0 < n)
    (g : (infinityPlace hn).decompositionSubgroup Base) :
    Commute (rootAction hn g.val) (opposite n) := by
  apply Equiv.Perm.ext
  intro z
  have hp := (pairedSum_mem_iff hn z (opposite n z)).mpr rfl
  have hg := (decomposition_mem_iff hn g (pairedSum hn z (opposite n z))).mpr hp
  rw [← pairedSum_rootAction, pairedSum_mem_iff] at hg
  exact hg

/-- The image of the actual arithmetic decomposition group on the roots. -/
def decompositionImage {n : ℕ} (hn : 0 < n) : Subgroup (Equiv.Perm (Nodes n)) :=
  ((infinityPlace hn).decompositionSubgroup Base).map (rootAction hn)

theorem decompositionImage_le_normalizer {n : ℕ} (hn : 0 < n) :
    decompositionImage hn ≤
      Subgroup.normalizer (Subgroup.zpowers (opposite n) : Set (Equiv.Perm (Nodes n))) := by
  rintro g ⟨a, ha, rfl⟩
  apply Subgroup.centralizer_le_normalizer
  apply Subgroup.mem_centralizer_iff.mpr
  intro b hb
  obtain ⟨k, rfl⟩ := hb
  exact (decomposition_commutes_opposite hn ⟨a, ha⟩).symm.zpow_left k

/-- The established group-theoretic criterion now applies to the actual
arithmetic decomposition image of this place. -/
theorem multiple_arithmetic_orbits {n : ℕ} (hn : 5 ≤ n)
    (H : Subgroup (Equiv.Perm (Nodes n))) [MulAction.IsPretransitive H (Nodes n)]
    (hmiss : ¬ alternatingGroup (Nodes n) ≤ H) :
    1 < Nat.card (MulAction.orbitRel.Quotient (decompositionImage (by omega : 0 < n))
      (Equiv.Perm (Nodes n) ⧸ H)) := by
  apply Effective.multiple_orbits_hermite_inertia_proved
    (by simpa only [card_nodes] using hn) (opposite n)
  · exact decompositionImage_le_normalizer _
  · simpa only [card_nodes] using opposite_cycleType n
  · exact hmiss

end Laguerre.RungeInfinity
