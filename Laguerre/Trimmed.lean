import Laguerre.OneSlope
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm

/-!
# Trimmed exponentials and endpoint valuations

The weighted Gauss norm supplies the one-segment Newton polygon argument
for every prime at the endpoint.
-/

namespace Laguerre.Trimmed

open Polynomial Laguerre.Newton

/-- The integer coefficient at degree `j ≤ n` in the trimmed exponential. -/
def coefficient (n u j : ℕ) : ℕ := ∏ r ∈ Finset.Ioc j n, (u + r)

/-- The integral monic normalization of the trimmed exponential. -/
noncomputable def polynomial (n u : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (n+1), monomial j (coefficient n u j : ℤ)

theorem coeff_polynomial (n u k : ℕ) :
    (polynomial n u).coeff k = if k ≤ n then (coefficient n u k : ℤ) else 0 := by
  simp [polynomial, coeff_monomial, eq_comm]

private theorem leading_term (n u : ℕ) : (polynomial n u).coeff n = 1 := by
  simp [coeff_polynomial, coefficient]

private theorem degree_bound (n u : ℕ) : (polynomial n u).natDegree ≤ n := by
  exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by simp [coeff_polynomial, hk.not_ge])

theorem natDegree_polynomial (n u : ℕ) : (polynomial n u).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (degree_bound n u) (by rw [leading_term]; decide)

theorem monic_polynomial (n u : ℕ) : (polynomial n u).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n (degree_bound n u) (leading_term n u)

private theorem earlier_nodes_coprime (n u p : ℕ) (hp : p.Prime) (hnp : n < p)
    (he : p ∣ u+n) :
    p.Coprime (∏ r ∈ (Finset.Ioc 0 n).erase n, (u+r)) := by
  apply hp.coprime_iff_not_dvd.mpr
  apply hp.prime.not_dvd_finsetProd
  intro r hr hh
  have hr' := Finset.mem_erase.mp hr
  have hrn : r < n := lt_of_le_of_ne (Finset.mem_Ioc.mp hr'.2).2 hr'.1
  have h : p ∣ n-r := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub he hh
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hrn) h
  omega

/-- A large endpoint prime of valuation exactly one makes the integral
trimmed exponential Eisenstein. -/
theorem eisenstein_of_endpoint (n u p : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hnp : n < p) (he : p ∣ u+n) (he2 : ¬p^2 ∣ u+n) :
    (polynomial n u).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(monic_polynomial n u).leadingCoeff, Ideal.mem_span_singleton]
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  · intro j hj
    rw [natDegree_polynomial] at hj
    rw [Ideal.mem_span_singleton, coeff_polynomial, if_pos hj.le, Int.natCast_dvd_natCast]
    exact dvd_trans he (Finset.dvd_prod_of_mem (fun r => u+r) (Finset.mem_Ioc.mpr ⟨hj, le_rfl⟩))
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_polynomial, if_pos n.zero_le,
      ← Nat.cast_pow, Int.natCast_dvd_natCast]
    intro h
    have hmem : n ∈ Finset.Ioc 0 n := Finset.mem_Ioc.mpr ⟨hn, le_rfl⟩
    rw [coefficient, ← Finset.mul_prod_erase _ _ hmem] at h
    exact he2 (((earlier_nodes_coprime n u p hp hnp he).pow_left 2).dvd_of_dvd_mul_right h)

/-- The valuation-one endpoint case of the manuscript's endpoint corollary,
over `ℚ`. -/
theorem irreducible_of_endpoint (n u p : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hnp : n < p) (he : p ∣ u+n) (he2 : ¬p^2 ∣ u+n) :
    Irreducible ((polynomial n u).map (Int.castRingHom ℚ)) := by
  have hm := (monic_polynomial n u).isPrimitive
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm).mp
  exact (eisenstein_of_endpoint n u p hn hp hnp he he2).irreducible
    (Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)) hm
    (by rwa [natDegree_polynomial])

private theorem endpoint_constant_norm (n u p : ℕ) (hn : 0 < n) [hp : Fact p.Prime]
    (hnp : n < p) (he : p ∣ u + n) :
    integerPadic p ((polynomial n u).coeff 0) = integerPadic p (u+n : ℕ) := by
  let T := ∏ r ∈ (Finset.Ioc 0 n).erase n, (u + r)
  have ht : ¬p ∣ T := hp.out.coprime_iff_not_dvd.mp (earlier_nodes_coprime n u p hp.out hnp he)
  have ht' : integerPadic p (T : ℤ) = 1 := by
    change (padicNorm p ((T : ℤ) : ℚ) : ℝ) = 1
    exact_mod_cast (padicNorm.int_eq_one_iff (p := p) (T : ℤ)).mpr (by exact_mod_cast ht)
  have hcoef : coefficient n u 0 = (u+n)*T :=
    (Finset.mul_prod_erase _ _ (Finset.mem_Ioc.mpr ⟨hn, le_rfl⟩)).symm
  rw [coeff_polynomial, if_pos n.zero_le, hcoef, Nat.cast_mul, map_mul, ht', mul_one]

/-- Every monic integral factor has degree `d` satisfying `n ∣ v_p(u+n) * d`
for each endpoint prime `p > n`. -/
theorem factor_degree_dvd (n u p : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hnp : n < p) (he : p ∣ u+n) {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic)
    (hfg : f*g = polynomial n u) : n ∣ padicValNat p (u+n) * f.natDegree := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply Newton.factor_degree_dvd n (u+n) p hn (by omega) (natDegree_polynomial n u)
    (endpoint_constant_norm n u p hn hnp he) _ hf hg hfg
  intro j hj
  rw [coeff_polynomial, if_pos hj.le, Int.natCast_dvd_natCast]
  exact Finset.dvd_prod_of_mem (fun r => u+r) (Finset.mem_Ioc.mpr ⟨hj, le_rfl⟩)

/-- The endpoint corollary. The valuations of the primes at the endpoint may
work jointly even if no individual valuation is coprime to the degree. -/
theorem irreducible_of_endpoint_valuations (n u : ℕ) (hn : 0 < n) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ n < p ∧ p ∣ u+n)
    (hc : n.Coprime (S.gcd fun p => padicValNat p (u+n))) :
    Irreducible ((polynomial n u).map (Int.castRingHom ℚ)) := by
  apply irreducible_of_local_degrees S _ hn (monic_polynomial n u) (natDegree_polynomial n u) hc
  intro p hS f g hf hg hfg
  obtain ⟨hpp, hnp, he⟩ := hp p hS
  exact factor_degree_dvd n u p hn hpp hnp he hf hg hfg

end Laguerre.Trimmed
