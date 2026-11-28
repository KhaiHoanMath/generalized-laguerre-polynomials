import Laguerre.HighPowerNodeFactorObstruction
import Mathlib.RingTheory.Radical.NatInt

/-!
# A limitation of the one-node residue-gap route

For any natural number `m≥2`, set `n=m+1` and `S=m^n`. Then
`radical S<n` and `log S<n*log n`. Every prime dividing `m` has
`n % p=1`, while a power larger than `n` divides `S`. Consequently the
residue-gap condition from `HighPowerNodeFactorObstruction` fails at
node zero, for every prospective factor degree.

This is a proved obstruction to deducing a bounded exceptional-prime
set from a single-node radical bound and the parameter-height cap.
Choosing `m` divisible by any prescribed finite prime set exhibits the
failure with arbitrarily many primes. No reducibility of `H n S` is
asserted. In particular this is not a counterexample to Theorem 1.1.
-/

namespace Laguerre
open UniqueFactorizationMonoid

/-- A counterexample to bounding the bad-prime contribution from the
parameter cap and a one-node radical bound alone. No polynomial factor
is asserted: that additional information must be used in any global proof. -/
theorem one_node_bad_residue_family (m : ℕ) (hm : 2≤m) :
    let n := m+1
    let S := m^n
    0<S ∧ radical S<n ∧
      Real.log (S:ℝ)<(n:ℝ)*Real.log n ∧
      ∀ p : ℕ, p.Prime → p∣m →
        n<p^n ∧ p^n∣S ∧ n%p=1 ∧
          ∀ d a : ℕ, 0<a → ¬2*(d+1)*a≤n%p := by
  dsimp only
  have hm0 : 0<m := by omega
  have hn0 : 0<(m+1:ℕ) := by omega
  refine ⟨pow_pos hm0 _, ?_, ?_, ?_⟩
  · rw [radical_pow m hn0.ne']
    exact (Nat.radical_le_self_iff.mpr hm0.ne').trans_lt (by omega)
  · rw [Nat.cast_pow,Real.log_pow]
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (by exact_mod_cast hm0)
        (by exact_mod_cast (Nat.lt_succ_self m)))
      (by exact_mod_cast hn0)
  · intro p hp hpm
    have hmod : (m+1)%p=1 := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hpm]
      simp only [zero_add,Nat.mod_mod]
      exact Nat.mod_eq_of_lt hp.one_lt
    refine ⟨Nat.lt_pow_self hp.one_lt,pow_dvd_pow_of_dvd hpm _,hmod,?_⟩
    intro d a ha hgap
    rw [hmod] at hgap
    have hprod := Nat.mul_le_mul_right a (show 2≤2*(d+1) by omega)
    omega

/-- Every prescribed finite set of primes can occur among the bad
residues while the single-node radical and height bounds both hold.
This statement deliberately makes no polynomial factor assertion. -/
theorem exists_one_node_bad_residues (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime) :
    ∃ n S : ℕ, 3≤n ∧ 0<S ∧ radical S<n ∧
      Real.log (S:ℝ)<(n:ℝ)*Real.log n ∧
      ∀ p∈P, n<p^n ∧ p^n∣S ∧ n%p=1 ∧
        ∀ d a : ℕ, 0<a → ¬2*(d+1)*a≤n%p := by
  let m := 2*∏ p∈P,p
  have hprod : 0<∏ p∈P,p := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hm : 2≤m := by dsimp [m]; omega
  obtain ⟨hS,hrad,hlog,hprimes⟩ := one_node_bad_residue_family m hm
  refine ⟨m+1,m^(m+1),by omega,hS,hrad,hlog,?_⟩
  intro p hp
  apply hprimes p (hP p hp)
  have hmem : p∣∏ q∈P,q := Finset.dvd_prod_of_mem (fun q => q) hp
  exact hmem.trans (dvd_mul_left _ _)

end Laguerre
