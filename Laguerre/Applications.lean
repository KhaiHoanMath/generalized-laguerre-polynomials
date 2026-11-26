import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two-scale Appell family

This module gives an independent finite-field certificate for the two pairs of
polynomials in Appendix B. The modulus 17903 allows both residual polynomials
to split in the prime field. Consequently only products of linear factors are
needed. Subsets are taken in a list of roots, so that every position is counted.
-/

namespace Laguerre.Appell

open Polynomial

/-- The discriminant of the first nontrivial residual is never an integer square
for the full range of degrees and scales in the paper. -/
theorem first_discriminant_not_square (n c : ℤ) (hn : 5 ≤ n) (hc : 2 ≤ c) :
    ¬ IsSquare ((c-1)^2*n^2 + 4*c*n) := by
  rintro ⟨q, hq⟩
  have hq' : |q|^2 = (c-1)^2*n^2 + 4*c*n := by
    rw [sq_abs, hq, pow_two]
  let U := (c-1)^2*n + 2*c
  let V := (c-1)*|q|
  have hc' : 0 < c-1 := by omega
  have hn' : 0 < n := by omega
  have hcpos : 0 < c := by omega
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hprod : (U-V)*(U+V) = 4*c^2 := by
    dsimp [U,V]
    linear_combination - (c-1)^2 * hq'
  have hdiff : 0 < U-V :=
    pos_of_mul_pos_left (by rw [hprod]; positivity) (by omega : 0 ≤ U+V)
  have hupp : U ≤ 2*c^2 := by
    have h := mul_nonneg (show 0 ≤ U-V-1 by omega) (show 0 ≤ U+V-1 by omega)
    have : 2*U ≤ 4*c^2+1 := by nlinarith only [h,hprod]
    omega
  have hlt : 2*c < 5*(c-1) := by omega
  have hh := mul_lt_mul_of_pos_right hlt hc'
  have hg := mul_nonneg (sq_nonneg (c-1)) (sub_nonneg.mpr hn)
  dsimp [U] at hupp
  nlinarith only [hupp,hh,hg]

/-- The residual at the fiber `s = -m`. The two indices choose terms from
`(1-t)^m` and `(1-c*t)^m`, respectively. -/
noncomputable def residual {R : Type*} [CommRing R] (n m : ℕ) (c : R) : R[X] :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
    C ((n.descFactorial (i + j) : R) * (m.choose i : R) * (m.choose j : R) *
      (-1) ^ (i + j) * c ^ j) * X ^ (2 * m - (i + j))

/-- Proper nonempty subset traces, counted with multiplicity. -/
def properTraces {R : Type*} [AddMonoid R] (roots : List R) : List R :=
  ((roots.sublists.filter fun s => 0 < s.length && s.length < roots.length).map List.sum)

/-- The proper subset-trace polynomial with `Z = a*X`. -/
noncomputable def scaledTraces {R : Type*} [CommRing R] (a : R) (roots : List R) : R[X] :=
  ((properTraces roots).map fun s => C a * X - C s).prod

abbrev F := ZMod 17903

set_option maxRecDepth 10000 in
theorem certificate_prime : Nat.Prime 17903 := by
  rw [Nat.prime_def_minFac]
  decide +kernel

private instance : Fact (Nat.Prime 17903) := ⟨certificate_prime⟩

def quarticRoots : List F := [4576, 8021, 11418, 11857]
def sexticRoots : List F := [118, 1298, 4018, 5136, 10665, 14670]

private theorem modulus_zero : (17903 : F[X]) = 0 := by
  simpa only [map_zero, Nat.cast_ofNat, C_ofNat] using congrArg (C : F → F[X]) (ZMod.natCast_self 17903)

theorem residual_two {R : Type*} [CommRing R] :
    residual 11 2 (2 : R) = X^4 - 66*X^3 + 1430*X^2 - 11880*X + 31680 := by
  norm_num [residual, Finset.sum_range_succ, Nat.choose, Nat.descFactorial, map_mul, map_pow]
  simp only [C_ofNat]
  ring

theorem residual_three {R : Type*} [CommRing R] :
    residual 11 3 (2 : R) = X^6 - 99*X^5 + 3630*X^4 - 62370*X^3 +
      522720*X^2 - 1995840*X + 2661120 := by
  norm_num [residual, Finset.sum_range_succ, Nat.choose, Nat.descFactorial, map_mul, map_pow]
  simp only [C_ofNat]
  ring

theorem quartic_factorization :
    residual 11 2 (2 : F) = (quarticRoots.map fun r => X - C r).prod := by
  rw [residual_two]
  simp only [quarticRoots, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, C_ofNat]
  linear_combination (2*X^3 - 25989*X^2 + 142976614*X - 277557891072) * modulus_zero

theorem sextic_factorization :
    residual 11 3 (2 : F) = (sexticRoots.map fun r => X - C r).prod := by
  rw [residual_three]
  simp only [sexticRoots, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, C_ofNat]
  linear_combination (2*X^5 - 25582*X^4 + 141845338*X^3 - 338470559664*X^2 +
    272091772082160*X - 27622107377948160) * modulus_zero

/-- For unequal scaled roots the two linear factors have an explicit
constant Bézout combination. -/
private theorem coprime_linear {K : Type*} [Field K] (a b s t : K)
    (h : a*t ≠ b*s) : IsCoprime (C a * X - C s) (C b * X - C t) := by
  let d := a*t - b*s
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  have hid : C b * (C a * X - C s) - C a * (C b * X - C t) = C d := by
    simp only [d, map_sub, map_mul]
    ring
  refine ⟨C d⁻¹ * C b, -(C d⁻¹ * C a), ?_⟩
  calc
    _ = C d⁻¹ * (C b * (C a * X - C s) - C a * (C b * X - C t)) := by ring
    _ = 1 := by rw [hid, ← map_mul, inv_mul_cancel₀ hd, map_one]

private theorem coprime_list_left {R : Type*} [CommRing R] (xs : List R) (y : R)
    (h : ∀ x ∈ xs, IsCoprime x y) : IsCoprime xs.prod y := by
  induction xs with
  | nil => exact isCoprime_one_left
  | cons x xs ih =>
    exact (h x (by simp)).mul_left (ih (fun z hz => h z (by simp [hz])))

private theorem coprime_scaled {K : Type*} [Field K] (a b : K) (rs ts : List K)
    (h : ∀ s ∈ properTraces rs, ∀ t ∈ properTraces ts, a*t ≠ b*s) :
    IsCoprime (scaledTraces a rs) (scaledTraces b ts) := by
  apply coprime_list_left
  intro f hf
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
  apply IsCoprime.symm
  apply coprime_list_left
  intro g hg
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
  exact (coprime_linear a b s t (h s hs t ht)).symm

private theorem coprime_pairs {K : Type*} [Field K] [DecidableEq K]
    (a b c d : K) (rs ts : List K)
    (test : ((properTraces rs).all fun s => (properTraces ts).all fun t =>
      decide (a*t ≠ b*s ∧ c*t ≠ d*s)) = true) :
    IsCoprime (scaledTraces a rs) (scaledTraces b ts) ∧
    IsCoprime (scaledTraces c rs) (scaledTraces d ts) := by
  have h (s) (hs : s ∈ properTraces rs) (t) (ht : t ∈ properTraces ts) :
      a*t ≠ b*s ∧ c*t ≠ d*s :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test s hs) t ht)
  exact ⟨coprime_scaled a b rs ts (fun s hs t ht => (h s hs t ht).1),
    coprime_scaled c d rs ts (fun s hs t ht => (h s hs t ht).2)⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem tested :
    ((properTraces quarticRoots).all fun s =>
      (properTraces sexticRoots).all fun t =>
        decide (6*t ≠ 9*s ∧ 3*t ≠ 6*s)) = true := by decide +kernel

attribute [local irreducible] properTraces scaledTraces quarticRoots sexticRoots

set_option maxHeartbeats 1200000 in
/-- Both pairs defining the specialized resultants in Appendix B are
coprime over the certificate field. -/
theorem specialized_coprime :
    IsCoprime (scaledTraces 6 quarticRoots) (scaledTraces 9 sexticRoots) ∧
    IsCoprime (scaledTraces 3 quarticRoots) (scaledTraces 6 sexticRoots) :=
  coprime_pairs (K := F) 6 9 3 6 quarticRoots sexticRoots tested

private theorem resultants_of_coprime {K : Type*} [Field K] {f g f' g' : K[X]}
    (h : IsCoprime f g ∧ IsCoprime f' g') :
    f.resultant g ≠ 0 ∧ f'.resultant g' ≠ 0 :=
  ⟨fun e => (resultant_eq_zero_iff.mp e).2 h.1,
    fun e => (resultant_eq_zero_iff.mp e).2 h.2⟩

set_option maxHeartbeats 1200000 in
/-- The two Sylvester resultants are nonzero at the specialization. -/
theorem specialized_resultants_ne_zero :
    (scaledTraces 6 quarticRoots).resultant (scaledTraces 9 sexticRoots) ≠ 0 ∧
    (scaledTraces 3 quarticRoots).resultant (scaledTraces 6 sexticRoots) ≠ 0 :=
  resultants_of_coprime (K := F) (f := scaledTraces 6 quarticRoots)
    (g := scaledTraces 9 sexticRoots) (f' := scaledTraces 3 quarticRoots)
    (g' := scaledTraces 6 sexticRoots) specialized_coprime

end Laguerre.Appell
