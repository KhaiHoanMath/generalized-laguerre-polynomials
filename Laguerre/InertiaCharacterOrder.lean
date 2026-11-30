import Laguerre.InertiaCharacter
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
# Exact order from a faithful leading residue character

If the leading character on a nonzero element is faithful, and that
element has the valuation of the `a`th power of another element, then `a`
is coprime to the order of the acting finite group. The associated reduced
fraction calculation identifies the inertia order as `N / gcd(N,e)` once
the valuation equality gives `N*a = e*r`.
-/

noncomputable section
namespace Laguerre.InertiaCharacter

variable {K Γ G : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Group G] [MulSemiringAction G K]
  (v : Valuation K Γ)
  (hval : ∀ (g : G) (z : K), v (g • z) = v z)
  (hres : ∀ (g : G) (z : K), v z ≤ 1 → v (g • z-z) < 1)

/-- Taking a power of the element takes the same power of its leading
residue character. -/
theorem leadingCharacter_pow (x : K) (hx : x ≠ 0) (a : ℕ) :
    leadingCharacter v hval hres (x ^ a) (pow_ne_zero a hx) =
      leadingCharacter v hval hres x hx ^ a := by
  ext g
  change IsLocalRing.residue v.valuationSubring _ =
    (IsLocalRing.residue v.valuationSubring _) ^ a
  rw [← map_pow]
  apply congrArg (IsLocalRing.residue v.valuationSubring)
  apply Subtype.ext
  change g • (x ^ a) / x ^ a = (g • x / x) ^ a
  rw [smul_pow', div_pow]

/-- A faithful leading character forces its valuation exponent to be
coprime to the order of the finite acting group. The residue field need
not be finite. -/
theorem coprime_card_of_value_eq_pow [Finite G]
    (x π : K) (hx : x ≠ 0) (hπ : π ≠ 0) (a : ℕ) (ha : 0 < a)
    (hvalue : v x = v (π ^ a))
    (hinj : Function.Injective (leadingCharacter v hval hres x hx)) :
    Nat.Coprime (Nat.card G) a := by
  let χ := leadingCharacter v hval hres x hx
  let ψ := leadingCharacter v hval hres π hπ
  have hpower (g : G) : χ g = ψ g ^ a := by
    have h := (leadingCharacter_eq_of_value_eq v hval hres x (π ^ a)
      hx (pow_ne_zero a hπ) hvalue).trans (leadingCharacter_pow v hval hres π hπ a)
    exact congrArg (fun f : G →* IsLocalRing.ResidueField v.valuationSubring => f g) h
  have hψ : Function.Injective ψ := by
    intro g h heq
    apply hinj
    change χ g = χ h
    rw [hpower, hpower, heq]
  let : IsCyclic G := isCyclic_of_injective_ringHom χ hinj
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hχorder : orderOf (χ g) = Nat.card G := (orderOf_injective χ hinj g).trans hg
  have hψorder : orderOf (ψ g) = Nat.card G := (orderOf_injective ψ hψ g).trans hg
  have hquot : Nat.card G / Nat.gcd (Nat.card G) a = Nat.card G := by
    have h := hχorder
    rw [hpower, orderOf_pow' _ ha.ne', hψorder] at h
    exact h
  change Nat.gcd (Nat.card G) a = 1
  apply Nat.mul_left_cancel (show 0 < Nat.card G from Nat.card_pos)
  calc
    Nat.card G * Nat.gcd (Nat.card G) a =
        (Nat.card G / Nat.gcd (Nat.card G) a) * Nat.gcd (Nat.card G) a := by rw [hquot]
    _ = Nat.card G := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    _ = Nat.card G * 1 := (Nat.mul_one _).symm

/-- Reducing the equality of two positive-denominator fractions gives
the exact denominator `N / gcd(N,e)`. -/
theorem denominator_eq_div_gcd {N e r a : ℕ} (hN : 0 < N) (hr : 0 < r)
    (hbalance : N * a = e * r) (hcoprime : Nat.Coprime r a) :
    r = N / Nat.gcd N e := by
  have hrN : r ∣ N := hcoprime.dvd_of_dvd_mul_right (by
    rw [hbalance]
    exact dvd_mul_left r e)
  obtain ⟨k, hNk⟩ := hrN
  have hka : k * a = e := Nat.mul_left_cancel hr (by
    rw [← Nat.mul_assoc, ← hNk, hbalance, Nat.mul_comm e r])
  have hgcd : Nat.gcd N e = k := by
    rw [hNk, ← hka, Nat.mul_comm r k, Nat.gcd_mul_left, hcoprime.gcd_eq_one, Nat.mul_one]
  have hk : 0 < k := (Nat.mul_pos_iff_of_pos_left hr).mp (hNk ▸ hN)
  rw [hgcd, hNk, Nat.mul_div_cancel r hk]

end Laguerre.InertiaCharacter
