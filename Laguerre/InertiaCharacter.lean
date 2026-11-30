import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp

/-!
# Leading residue characters for inertia actions

An action preserving a valuation and fixing the residue field acts by a
scalar on each nonzero graded piece.  We construct that scalar as the
residue of `g(x)/x`.  Roots whose pairwise differences have their common
valuation make this character faithful; a finite such action is cyclic.
-/

noncomputable section
namespace Laguerre.InertiaCharacter
open scoped Classical

variable {K Γ G : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Group G] [MulSemiringAction G K]
  (v : Valuation K Γ)
  (hval : ∀ (g : G) (z : K), v (g • z) = v z)
  (hres : ∀ (g : G) (z : K), v z ≤ 1 → v (g • z-z) < 1)

include hval in
private theorem ratio_valuation (x : K) (hx : x ≠ 0) (g : G) :
    v (g • x/x) = 1 := by
  rw [v.map_div, hval, div_self (v.ne_zero_iff.mpr hx)]

private def ratio (x : K) (hx : x ≠ 0) (g : G) : v.valuationSubring :=
  ⟨g • x/x, (ratio_valuation v hval x hx g).le⟩

/-- Equality of residues is exactly strict smallness of the difference. -/
theorem residue_eq_iff {a b : v.valuationSubring} :
    IsLocalRing.residue v.valuationSubring a =
      IsLocalRing.residue v.valuationSubring b ↔ v (a.val-b.val) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    v.mem_maximalIdeal_iff]
  rfl

/-- The character on the graded piece containing the nonzero element `x`. -/
def leadingCharacter (x : K) (hx : x ≠ 0) :
    G →* IsLocalRing.ResidueField v.valuationSubring where
  toFun g := IsLocalRing.residue v.valuationSubring (ratio v hval x hx g)
  map_one' := by
    rw [← map_one (IsLocalRing.residue v.valuationSubring)]
    congr 1
    apply Subtype.ext
    simp [ratio, hx]
  map_mul' g h := by
    rw [← map_mul]
    apply (residue_eq_iff v).mpr
    change v ((g*h) • x/x-(g • x/x)*(h • x/x)) < 1
    have hgx : g • x ≠ 0 := by simpa using (MulAction.injective g).ne hx
    have he : (g*h) • x/x-(g • x/x)*(h • x/x) =
        (g • (h • x/x)-h • x/x)*(g • x/x) := by
      rw [smul_div₀', mul_smul]
      field_simp
    rw [he, map_mul, ratio_valuation v hval x hx g, mul_one]
    exact hres g _ (ratio_valuation v hval x hx h).le

/-- A character value is one exactly when the action changes `x` by a
term of strictly smaller valuation. -/
theorem leadingCharacter_eq_one_iff (x : K) (hx : x ≠ 0) (g : G) :
    leadingCharacter v hval hres x hx g = 1 ↔ v (g • x-x) < v x := by
  change IsLocalRing.residue _ (ratio v hval x hx g) = 1 ↔ _
  rw [← map_one (IsLocalRing.residue v.valuationSubring), residue_eq_iff]
  change v (g • x/x-1) < 1 ↔ _
  have he : g • x/x-1 = (g • x-x)/x := by field_simp
  rw [he, v.map_div, div_lt_one₀ (v.pos_iff.mpr hx)]

/-- The character depends only on the valuation of its argument. -/
theorem leadingCharacter_eq_of_value_eq (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : v x = v y) :
    leadingCharacter v hval hres x hx = leadingCharacter v hval hres y hy := by
  ext g
  apply (residue_eq_iff v).mpr
  change v (g • x/x-g • y/y) < 1
  have hgy : g • y ≠ 0 := by simpa using (MulAction.injective g).ne hy
  have he : g • x/x-g • y/y = (g • (x/y)-x/y)*(g • y/x) := by
    rw [smul_div₀']
    field_simp
  have hratio : v (x/y) = 1 := by rw [v.map_div, hxy, div_self (v.ne_zero_iff.mpr hy)]
  have hratio' : v (g • y/x) = 1 := by
    rw [v.map_div, hval, ← hxy, div_self (v.ne_zero_iff.mpr hx)]
  rw [he, map_mul, hratio', mul_one]
  exact hres g _ hratio.le

/-- A valuation-separated packet makes its leading residue character
faithful whenever the action is determined by the packet and its fixed
complement. -/
theorem leadingCharacter_injective_of_packet
    (S : Finset K) (x : K) (hx0 : x ≠ 0)
    (hequal : ∀ y ∈ S, v y = v x)
    (hstable : ∀ g : G, ∀ y ∈ S, g • y ∈ S)
    (hseparate : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → v (y-z) = v x)
    (hfaithful : ∀ g : G, (∀ y ∈ S, g • y = y) → g = 1) :
    Function.Injective (leadingCharacter v hval hres x hx0) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply hfaithful g
  intro y hy
  have hy0 : y ≠ 0 := by
    intro hz
    have hh := hequal y hy
    rw [hz, map_zero] at hh
    exact (v.ne_zero_iff.mpr hx0) hh.symm
  have hchar : leadingCharacter v hval hres y hy0 g = 1 := by
    rw [leadingCharacter_eq_of_value_eq v hval hres y x hy0 hx0 (hequal y hy)]
    exact hg
  have hlt := (leadingCharacter_eq_one_iff v hval hres y hy0 g).mp hchar
  by_contra hne
  rw [hseparate _ (hstable g y hy) y hy hne, hequal y hy] at hlt
  exact lt_irrefl _ hlt

include hval hres in
/-- Finite inertia acting faithfully on a separated packet is cyclic,
because its leading character embeds it in a field's multiplicative group. -/
theorem isCyclic_of_packet [Finite G]
    (S : Finset K) (x : K) (hx0 : x ≠ 0)
    (hequal : ∀ y ∈ S, v y = v x)
    (hstable : ∀ g : G, ∀ y ∈ S, g • y ∈ S)
    (hseparate : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → v (y-z) = v x)
    (hfaithful : ∀ g : G, (∀ y ∈ S, g • y = y) → g = 1) : IsCyclic G :=
  isCyclic_of_injective_ringHom (leadingCharacter v hval hres x hx0)
    (leadingCharacter_injective_of_packet v hval hres S x hx0
      hequal hstable hseparate hfaithful)

end Laguerre.InertiaCharacter
