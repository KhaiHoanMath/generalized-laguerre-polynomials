import BakerWustholz.BWPublic008
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas

/-!
# Independent prime square classes

Distinct primes have independent square classes over the rationals.
The multiquadratic Kummer theorem already checked in the Baker--Wüstholz
corpus then gives independence of all square-root monomials. These
algebraic statements do not assume a logarithmic lower bound.
-/

noncomputable section
namespace Laguerre
open Finset
open scoped Classical

/-- No nonempty product of distinct primes is a rational square. -/
theorem kummerCond_distinct_primes {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p) :
    Work.BW.KummerCond (fun i => (p i : ℚ)) := by
  intro e he hsq
  have hsqN : IsSquare (∏ i,p i^(e i : ℕ)) := by
    apply Rat.isSquare_natCast_iff.mp
    simpa only [Nat.cast_prod,Nat.cast_pow] using hsq
  obtain ⟨i,hi⟩ : ∃ i,e i≠0 := by
    by_contra! hh
    exact he (funext hh)
  have hei : (e i : ℕ)=1 := by
    have hlt := (e i).isLt
    have hn : (e i : ℕ)≠0 := fun h => hi (Fin.ext h)
    omega
  have hfact : (∏ j,p j^(e j : ℕ)).factorization (p i)=(e i : ℕ) := by
    rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
    simp only [Finset.sum_apply']
    have hterm (j : Fin r) : (p j^(e j : ℕ)).factorization (p i)=
        if j=i then (e j : ℕ) else 0 := by
      rw [(hp j).factorization_pow,Finsupp.single_apply]
      simp [hinj.eq_iff]
    simp_rw [hterm]
    simp
  obtain ⟨u,hu⟩ := hsqN
  rw [hu,←pow_two,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hei] at hfact
  omega

/-- Every choice of the square roots of distinct primes gives the full
independent multiquadratic monomial family over the rationals. -/
theorem prime_square_root_monomials_independent {r : ℕ} (p : Fin r → ℕ)
    (hp : ∀ i,(p i).Prime) (hinj : Function.Injective p)
    (ρ : Fin r → ℂ) (hρ : ∀ i,ρ i^2=(p i : ℂ)) :
    LinearIndependent ℚ (fun e : Fin r → Fin 2 => ∏ i,ρ i^(e i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hsum : ∑ e,(algebraMap ℚ ℂ) (a e)*(∏ i,ρ i^(e i : ℕ))=0 := by
    simpa only [Rat.smul_def,eq_ratCast] using ha
  have hzero := Work.BW.kummer_indep (algebraMap ℚ ℂ) (fun i => (p i : ℚ))
    (fun i => by exact_mod_cast (hp i).ne_zero) (kummerCond_distinct_primes p hp hinj)
    ρ (fun i => by simpa only [map_natCast] using hρ i) a hsum
  intro e
  exact congrFun hzero e

end Laguerre
