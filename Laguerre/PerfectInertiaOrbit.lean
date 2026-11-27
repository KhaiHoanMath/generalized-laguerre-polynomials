import Laguerre.PerfectInertiaField
import Mathlib.NumberTheory.RamificationInertia.Valuation

/-!
# Inertia denominators without finite residue fields

An inertia-invariant finite root set has its product in the inertia
fixed field. Its integral closure is unramified at the selected prime,
so a common slope `e/N` forces `N` to divide `e` times the cardinality.
The statement works over arbitrary Dedekind base rings with perfect
residue fields, including the characteristic-zero function-field setting.
The rings and their actual fraction fields are explicit throughout.
-/

noncomputable section
namespace Laguerre
open IsDedekindDomain MulAction Ideal Finset
open scoped Classical Pointwise

variable (A K L : Type*) {B : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing B] [IsDedekindDomain B] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L]
  [Algebra A L] [IsScalarTower A K L] [Algebra A B]
  [Algebra B L] [IsScalarTower A B L] [IsFractionRing B L]
  [IsGalois K L] [FiniteDimensional K L]
  [Module.Finite A B] [Module.IsTorsionFree A B]
  [MulSemiringAction Gal(L/K) B] [SMulDistribClass Gal(L/K) B L]
  (w : HeightOneSpectrum B) (p : HeightOneSpectrum A) [w.asIdeal.LiesOver p.asIdeal]
  (E R : Type*) [Field E] [aEL:Algebra E L] [IsInertiaField K L w.asIdeal E]
  [CommRing R] [IsDedekindDomain R]
  [aRE:Algebra R E] [IsFractionRing R E] [Algebra R B] [aRL:Algebra R L]
  [IsScalarTower R E L] [IsScalarTower R B L]
  [Algebra A R] [Module.Finite A R] [IsScalarTower A R B]
  (u : HeightOneSpectrum R) [w.asIdeal.LiesOver u.asIdeal]
  [PerfectField p.asIdeal.ResidueField] [PerfectField u.asIdeal.ResidueField]

include K E R p u in
/-- Every finite set invariant under the actual inertia subgroup
satisfies the slope-denominator divisibility over a perfect residue
field. No cyclicity or tame generator is assumed. -/
theorem perfect_inertia_invariant_set_denominator (S:Finset L) (N e:ℕ)
    (hstable : ∀σ:w.asIdeal.inertia Gal(L/K),∀x:L,x∈S↔σ • x∈S)
    (hvalue : ∀x∈S,(w.valuation L x)^N=
      WithZero.exp (-((e*w.asIdeal.ramificationIdx A:ℕ):ℤ))) :
    N∣e*S.card := by
  let I:=w.asIdeal.inertia Gal(L/K)
  let r:=w.asIdeal.ramificationIdx A
  let y:L:=∏x∈S,x
  have hy (σ:I) : σ • y=y := by
    dsimp [y]
    rw [Finset.smul_prod']
    apply Finset.prod_bij (fun x _=>σ • x)
    · intro x hx
      exact (hstable σ x).mp hx
    · intro x _ z _ he
      exact MulAction.injective σ he
    · intro z hz
      refine ⟨σ⁻¹ • z,(hstable σ⁻¹ z).mp hz,?_⟩
      simp
    · intro x _
      rfl
  obtain ⟨yE,hyE⟩ := Algebra.IsInvariant.isInvariant (A:=E) (B:=L) (G:=I) y hy
  have hrpos : 0<r := Ideal.ramificationIdx_pos w.asIdeal A
  have hram := InertiaField.ramificationIdxIn_eq_of_perfect
    A K L (p:=p.asIdeal) w.asIdeal E R u.asIdeal
  have : Module.Finite R B := Module.Finite.right A R B
  have : Module.IsTorsionFree R B := by
    rw [Module.isTorsionFree_iff_faithfulSMul]
    apply Algebra.IsAlgebraic.faithfulSMul_tower_top A
  have : IsGaloisGroup Gal(L/K) A B := .of_isFractionRing _ _ _ K L
  have : IsGaloisGroup I R B := .of_isFractionRing _ _ _ E L
  rw [ramificationIdxIn_eq_ramificationIdx u.asIdeal w.asIdeal I,
    ramificationIdxIn_eq_ramificationIdx p.asIdeal w.asIdeal Gal(L/K)] at hram
  have hram' : u.asIdeal.ramificationIdx' w.asIdeal=r := by
    rw [ramificationIdx'_eq_ramificationIdx u.asIdeal w.asIdeal u.ne_bot]
    exact hram
  have hyval:=u.valuation_liesOver L w yE
  rw [hram'] at hyval
  change (u.valuation E yE)^r=w.valuation L (algebraMap E L yE) at hyval
  rw [hyE] at hyval
  have hpow : (w.valuation L y)^N=WithZero.exp (-((e*r:ℕ):ℤ))^S.card := by
    dsimp [y]
    rw [map_prod,←Finset.prod_pow]
    calc
      _=∏_x∈S,WithZero.exp (-((e*r:ℕ):ℤ)) :=
        Finset.prod_congr rfl (fun x hx=>hvalue x hx)
      _=_ := by simp
  rw [←hyval] at hpow
  have hlog:=congrArg WithZero.log hpow
  simp only [WithZero.log_pow,WithZero.log_exp,nsmul_eq_mul,Nat.cast_mul] at hlog
  have hr0 : (r:ℤ)≠0 := by exact_mod_cast hrpos.ne'
  have hcancel : (N:ℤ)*(u.valuation E yE).log=-(e:ℤ)*(S.card:ℤ) := by
    apply mul_right_cancel₀ hr0
    linear_combination hlog
  apply Int.natCast_dvd_natCast.mp
  refine ⟨-(u.valuation E yE).log,?_⟩
  push_cast
  linear_combination hcancel

include K E R p u in
/-- In particular every inertia orbit satisfies the same denominator
condition. A numerator equal to one forces a packet-wide orbit whenever
the packet cardinality equals the denominator. -/
theorem perfect_inertia_orbit_denominator (x:L) (N e:ℕ)
    (hvalue : ∀y∈MulAction.orbit (w.asIdeal.inertia Gal(L/K)) x,
      (w.valuation L y)^N=WithZero.exp (-((e*w.asIdeal.ramificationIdx A:ℕ):ℤ))) :
    N∣e*(MulAction.orbit (w.asIdeal.inertia Gal(L/K)) x).ncard := by
  let O:=MulAction.orbit (w.asIdeal.inertia Gal(L/K)) x
  have hO:O.Finite:=Finite.finite_mulAction_orbit x
  rw [Set.ncard_eq_toFinset_card O hO]
  apply perfect_inertia_invariant_set_denominator A K L w p E R u hO.toFinset N e
  · intro σ y
    simp only [Set.Finite.mem_toFinset]
    constructor
    · exact MulAction.mem_orbit_of_mem_orbit σ
    · intro hy
      simpa only [inv_smul_smul] using MulAction.mem_orbit_of_mem_orbit σ⁻¹ hy
  · intro y hy
    exact hvalue y (hO.mem_toFinset.mp hy)

end Laguerre
