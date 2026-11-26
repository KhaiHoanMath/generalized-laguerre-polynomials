import Laguerre.InertiaField
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Denominators of inertia-invariant root sets

The product of an inertia-invariant finite set lies in the inertia fixed
field. That field is unramified at the selected prime. Consequently, a
common Newton slope `e/N` forces `N` to divide `e` times the cardinality
of the set. This argument applies to individual inertia orbits and does
not require the inertia group to be cyclic.
-/

noncomputable section
namespace Laguerre
open NumberField IsDedekindDomain MulAction Ideal Finset
open scoped Classical Pointwise

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L))

/-- A common denominator in the ideal valuation divides the cardinality
of an inertia-invariant finite set, after accounting for its numerator.
The actual inertia fixed field and its unramifiedness are constructed
inside the proof. -/
theorem inertia_invariant_set_denominator (S : Finset L) (N e : ℕ)
    (hstable : ∀ σ : w.asIdeal.inertia Gal(L/ℚ), ∀ x : L,
      x ∈ S ↔ σ • x ∈ S)
    (hvalue : ∀ x ∈ S, (w.valuation L x)^N =
      WithZero.exp (-((e*w.asIdeal.ramificationIdx ℤ:ℕ):ℤ))) :
    N ∣ e*S.card := by
  let I := w.asIdeal.inertia Gal(L/ℚ)
  let E : IntermediateField ℚ L := FixedPoints.intermediateField I
  have : IsGaloisGroup I E L := IsGaloisGroup.subgroup Gal(L/ℚ) ℚ L I
  have : IsGaloisGroup I (𝓞 E) (𝓞 L) := .of_isFractionRing _ _ _ E L
  let u : HeightOneSpectrum (𝓞 E) := w.under (𝓞 E)
  let v : HeightOneSpectrum ℤ := w.under ℤ
  let r := w.asIdeal.ramificationIdx ℤ
  let y : L := ∏ x ∈ S, x
  have hy (σ : I) : σ • y = y := by
    dsimp [y]
    rw [Finset.smul_prod']
    apply Finset.prod_bij (fun x _ => σ • x)
    · intro x hx
      exact (hstable σ x).mp hx
    · intro x _ z _ he
      exact MulAction.injective σ he
    · intro z hz
      refine ⟨σ⁻¹ • z, ?_, ?_⟩
      · exact (hstable σ⁻¹ z).mp hz
      · simp
    · intro x _
      rfl
  let yE : E := ⟨y,hy⟩
  have hu : w.asIdeal.LiesOver u.asIdeal := by
    change w.asIdeal.LiesOver (w.asIdeal.under (𝓞 E))
    infer_instance
  have hv : w.asIdeal.LiesOver v.asIdeal := by
    change w.asIdeal.LiesOver (w.asIdeal.under ℤ)
    infer_instance
  have huv : u.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot w.asIdeal u.asIdeal v.asIdeal
  have hrpos : 0 < r := Ideal.ramificationIdx_pos w.asIdeal ℤ
  have hram := InertiaField.ramificationIdxIn_eq ℤ ℚ L w.asIdeal E (𝓞 E) u.asIdeal v.ne_bot
  rw [ramificationIdxIn_eq_ramificationIdx u.asIdeal w.asIdeal I,
    ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(L/ℚ)] at hram
  have hram' : u.asIdeal.ramificationIdx' w.asIdeal = r := by
    rw [ramificationIdx'_eq_ramificationIdx u.asIdeal w.asIdeal u.ne_bot]
    exact hram
  have hyval := u.valuation_liesOver L w yE
  rw [hram'] at hyval
  change (u.valuation E yE)^r = w.valuation L y at hyval
  have hpow : (w.valuation L y)^N = WithZero.exp (-((e*r:ℕ):ℤ))^S.card := by
    dsimp [y]
    rw [map_prod, ← Finset.prod_pow]
    calc
      _ = ∏ _x ∈ S, WithZero.exp (-((e*r:ℕ):ℤ)) :=
        Finset.prod_congr rfl (fun x hx => hvalue x hx)
      _ = _ := by simp
  rw [← hyval] at hpow
  have hlog := congrArg WithZero.log hpow
  simp only [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, Nat.cast_mul] at hlog
  have hr0 : (r:ℤ) ≠ 0 := by exact_mod_cast hrpos.ne'
  have hcancel : (N:ℤ)*(u.valuation E yE).log = -(e:ℤ)*(S.card:ℤ) := by
    apply mul_right_cancel₀ hr0
    linear_combination hlog
  apply Int.natCast_dvd_natCast.mp
  refine ⟨-(u.valuation E yE).log, ?_⟩
  push_cast
  linear_combination hcancel

/-- Every actual inertia orbit satisfies the denominator divisibility.
The hypothesis is stated only on that orbit, so it can be supplied by
one pointwise Newton-polygon calculation for packet roots. -/
theorem inertia_orbit_denominator (x : L) (N e : ℕ)
    (hvalue : ∀ y ∈ MulAction.orbit (w.asIdeal.inertia Gal(L/ℚ)) x,
      (w.valuation L y)^N =
        WithZero.exp (-((e*w.asIdeal.ramificationIdx ℤ:ℕ):ℤ))) :
    N ∣ e*(MulAction.orbit (w.asIdeal.inertia Gal(L/ℚ)) x).ncard := by
  let O := MulAction.orbit (w.asIdeal.inertia Gal(L/ℚ)) x
  have hO : O.Finite := Finite.finite_mulAction_orbit x
  rw [Set.ncard_eq_toFinset_card O hO]
  apply inertia_invariant_set_denominator L w hO.toFinset N e
  · intro σ y
    simp only [Set.Finite.mem_toFinset]
    constructor
    · exact MulAction.mem_orbit_of_mem_orbit σ
    · intro hy
      simpa only [inv_smul_smul] using MulAction.mem_orbit_of_mem_orbit σ⁻¹ hy
  · intro y hy
    exact hvalue y (hO.mem_toFinset.mp hy)

/-- A prime divisor of the Newton denominator which does not divide its
numerator is a lower bound for every inertia orbit in the packet. -/
theorem prime_le_inertia_orbit_card (x : L) (N e P : ℕ) (hP : P.Prime)
    (hPN : P ∣ N) (hPe : ¬P ∣ e)
    (hvalue : ∀ y ∈ MulAction.orbit (w.asIdeal.inertia Gal(L/ℚ)) x,
      (w.valuation L y)^N =
        WithZero.exp (-((e*w.asIdeal.ramificationIdx ℤ:ℕ):ℤ))) :
    P ≤ (MulAction.orbit (w.asIdeal.inertia Gal(L/ℚ)) x).ncard := by
  have hd := hPN.trans (inertia_orbit_denominator L w x N e hvalue)
  have hdiv := (hP.dvd_mul.mp hd).resolve_left hPe
  apply Nat.le_of_dvd _ hdiv
  exact (Set.ncard_pos (Finite.finite_mulAction_orbit x)).mpr (MulAction.nonempty_orbit x)

end Laguerre
