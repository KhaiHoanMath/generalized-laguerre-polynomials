import Laguerre.SingleHighNodeValuation
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Exact node valuations beyond the two-digit range

Let `p^a > n` divide the node `s+j+1`, with `j<p`. Every later node
has the same prime valuation as its positive distance from that node;
every earlier node is a prime-adic unit. The resulting coefficient
formula retains full factorial valuations and is valid for arbitrary
primes, including primes below the square root of the degree.

If also `j < n % p`, the constant intercept is
`v_p(s+j+1) + v_p(n!)`, and coefficients at indices at least `n-j` are
units. These statements supply the coefficient data used in
`HighPowerNodeGeometry` and `HighPowerNodeFactorObstruction`.
-/

namespace Laguerre
open Polynomial

/-- Adding an integer of strictly larger prime valuation preserves the
smaller valuation. The positive-natural formulation is convenient for nodes. -/
theorem factorization_add_of_high_power {p a m t : ℕ} (hp : p.Prime)
    (hm : 0<m) (ht : 0<t) (hta : t<p^a) (hpa : p^a∣m) :
    (m+t).factorization p=t.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have htv : t.factorization p<a := by
    by_contra! h
    have hd := (hp.pow_dvd_iff_le_factorization ht.ne').mpr h
    exact (not_le_of_gt hta) (Nat.le_of_dvd ht hd)
  have hmv : a≤m.factorization p :=
    (hp.pow_dvd_iff_le_factorization hm.ne').mp hpa
  have hval : padicValRat p (t:ℚ)<padicValRat p (m:ℚ) := by
    rw [padicValRat.of_nat,padicValRat.of_nat,
      ←Nat.factorization_def _ hp,←Nat.factorization_def _ hp]
    exact_mod_cast htv.trans_le hmv
  have h := padicValRat.add_eq_of_lt (p:=p)
    (q:=(t:ℚ)) (r:=(m:ℚ)) (by positivity) (by positivity) (by positivity) hval
  rw [←Nat.cast_add,padicValRat.of_nat,padicValRat.of_nat,
    ←Nat.factorization_def _ hp,←Nat.factorization_def _ hp] at h
  exact_mod_cast (by simpa [Nat.add_comm] using h)

/-- A node preceding a `p`-divisible node by less than `p` is a unit. -/
theorem factorization_before_high_node {p s i j : ℕ} (_hp : p.Prime)
    (hij : i<j) (hjp : j<p) (hnode : p∣s+j+1) :
    (s+i+1).factorization p=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hi
  have hd : p∣j-i := by
    simpa only [show s+j+1-(s+i+1)=j-i by omega] using Nat.dvd_sub hnode hi
  have hle := Nat.le_of_dvd (by omega : 0<j-i) hd
  omega

private theorem highPower_rising_pos (s k : ℕ) : 0<rising (s+1) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [rising_succ]; positivity

/-- If a prime power longer than the entire interval divides one of its
first `p` nodes, the later node valuations equal the valuations of their
distances from it. Consequently the complete rising-factorial valuation
has an exact factorial correction in every number of base-`p` digits. -/
theorem rising_factorization_high_power_node {p a n : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (s j : ℕ) (hjp : j<p) (hnode : p^a∣s+j+1)
    {k : ℕ} (hk : k≤n) :
    (rising (s+1) k).factorization p =
      if j<k then (s+j+1).factorization p+(k-j-1).factorial.factorization p else 0 := by
  by_cases hk0 : k=0
  · subst k
    simp
  have ha : 0<a := by
    by_contra! ha
    have ha0 : a=0 := by omega
    simp [ha0] at hnp
    omega
  have hpd : p∣s+j+1 := (dvd_pow_self p ha.ne').trans hnode
  clear hk0
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    rw [rising_succ,Nat.factorization_mul (highPower_rising_pos s k).ne' (by omega),
      Finsupp.add_apply,Nat.cast_id]
    have heq : s+1+k=s+k+1 := by omega
    rw [heq,ih]
    rcases lt_trichotomy k j with hkj | hkj | hjk
    · rw [if_neg (by omega),if_neg (by omega),
        factorization_before_high_node hp hkj hjp hpd]
    · subst k
      simp
    · have hdist : s+k+1=(s+j+1)+(k-j) := by omega
      have hval := factorization_add_of_high_power hp (by omega : 0<s+j+1)
        (by omega : 0<k-j) (by omega : k-j<p^a) hnode
      rw [←hdist] at hval
      rw [if_pos hjk,if_pos (by omega),hval]
      have hfac : (k+1-j-1).factorial=(k-j)*(k-j-1).factorial := by
        have hx : k+1-j-1=k-j := by omega
        rw [hx,show k-j=(k-j-1)+1 by omega,Nat.factorial_succ]
        congr 1
      rw [hfac,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),Finsupp.add_apply]
      omega

/-- Exact coefficient valuation at a node divisible by a prime power
longer than the node interval. Unlike the two-digit formula, this retains
full factorial valuations and applies to arbitrarily small primes. -/
theorem coeff_factorization_high_power_node {p a n : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (s j : ℕ) (hjp : j<p) (hnode : p^a∣s+j+1)
    {k : ℕ} (hk : k≤n) :
    ((H n (s+1)).coeff k).factorization p = (n.choose k).factorization p+
      if j<n-k then (s+j+1).factorization p+(n-k-j-1).factorial.factorization p else 0 := by
  rw [coeff_H,Nat.cast_id,Nat.factorization_mul (Nat.choose_pos hk).ne'
    (highPower_rising_pos s (n-k)).ne',Finsupp.add_apply,
    rising_factorization_high_power_node hp hnp s j hjp hnode (Nat.sub_le _ _)]

/-- Removing a final interval shorter than the nonzero residue modulo
`p` removes no multiples of `p` from a factorial. -/
theorem factorization_factorial_sub_of_le_mod {p n m : ℕ} (hp : 0<p)
    (hm : m≤n%p) : (n-m).factorial.factorization p=n.factorial.factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmn : m<n := (by omega : m<n%p).trans_le (Nat.mod_le n p)
    have ih := ih (by omega)
    have hmod : (n-m)%p=n%p-m := by
      have hdecomp : n-m=(n%p-m)+p*(n/p) := by
        have h := Nat.mod_add_div n p
        omega
      rw [hdecomp,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (Nat.mod_lt n hp))]
    have hzero : (n-m).factorization p=0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hz := Nat.mod_eq_zero_of_dvd hd
      rw [hmod] at hz
      omega
    have hfac : (n-m).factorial=(n-m)*(n-(m+1)).factorial := by
      conv_lhs => rw [show n-m=(n-(m+1))+1 by omega]
      rw [Nat.factorial_succ]
      congr 1
      omega
    rw [hfac,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
      Finsupp.add_apply,hzero,zero_add] at ih
    exact ih

/-- The short terminal binomial coefficients are prime-adic units when
there is no borrow in the lowest base-`p` digit. -/
theorem choose_factorization_zero_of_le_mod {p n m : ℕ} (hp : p.Prime)
    (hm : m≤n%p) : (n.choose m).factorization p=0 := by
  have hmn : m≤n := hm.trans (Nat.mod_le n p)
  have hmp : m<p := hm.trans_lt (Nat.mod_lt n hp.pos)
  have hfac := congrArg (fun t : ℕ => t.factorization p)
    (Nat.choose_mul_factorial_mul_factorial hmn)
  rw [Nat.factorization_mul (Nat.mul_ne_zero (Nat.choose_pos hmn).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),Finsupp.add_apply,
    Nat.factorization_mul (Nat.choose_pos hmn).ne' (Nat.factorial_ne_zero _),Finsupp.add_apply,
    Nat.factorization_factorial_eq_zero_of_lt hmp,
    factorization_factorial_sub_of_le_mod hp.pos hm] at hfac
  omega

/-- The corrected constant intercept is `e+v_p(n!)` in every number
of base-`p` digits, provided the node precedes the units digit of `n`. -/
theorem high_power_node_constant_valuation {p a n : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (s j : ℕ) (hjb : j<n%p) (hnode : p^a∣s+j+1) :
    ((H n (s+1)).coeff 0).factorization p=
      (s+j+1).factorization p+n.factorial.factorization p := by
  have hjp := hjb.trans (Nat.mod_lt n hp.pos)
  have hjn := hjb.trans_le (Nat.mod_le n p)
  rw [coeff_factorization_high_power_node hp hnp s j hjp hnode (Nat.zero_le n)]
  simp only [Nat.choose_zero_right,Nat.factorization_one,Finsupp.zero_apply,
    zero_add,Nat.sub_zero,if_pos hjn]
  have hfac := factorization_factorial_sub_of_le_mod hp.pos
    (by omega : j+1≤n%p)
  have hsub : n-(j+1)=n-j-1 := by omega
  rw [hsub] at hfac
  rw [hfac]

/-- The full terminal coefficient tail is prime-adically a unit, with
no restriction to the two-digit range. -/
theorem high_power_node_unit_tail {p a n : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (s j : ℕ) (hjb : j<n%p) (hnode : p^a∣s+j+1)
    {k : ℕ} (hk : k≤n) (hkw : n-j≤k) :
    ((H n (s+1)).coeff k).factorization p=0 := by
  rw [coeff_factorization_high_power_node hp hnp s j
    (hjb.trans (Nat.mod_lt n hp.pos)) hnode hk,if_neg (by omega),add_zero]
  rw [←Nat.choose_symm hk]
  exact choose_factorization_zero_of_le_mod hp (by omega)

end Laguerre
