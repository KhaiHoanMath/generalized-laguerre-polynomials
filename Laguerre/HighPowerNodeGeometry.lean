import Laguerre.HighPowerNodeValuation

/-!
# A residue-gap bound for higher-digit Newton geometry

Suppose `p^a > n` divides `s+j+1` and `j < n % p`. Write
`E = v_p(s+j+1) + v_p(n!)` and `w = n-j`. For a positive integer `c`,
the explicit arithmetic condition

`2*c*(j+1)*a ≤ n%p-j`

bounds the factorial background sufficiently to give
`c*E ≤ c*v_p(coeff_k)+k` before the unit tail. Thus:

* if `c*E ≤ w`, the line of slope `-1/c` supports all coefficient points;
* if `w ≤ c*E`, the endpoint chord from `(0,E)` to `(w,0)` supports them.

The first estimate uses the constant valuation plateau before index
`n%p-j`, Legendre's factorial upper bound, and a bound for the remaining
short factorial interval. No prime-size restriction such as `n<p²` is
assumed. The residue-gap condition is explicit and is not asserted for
all primes.
-/

namespace Laguerre
open Polynomial

/-- A factorial interval of length `m-l` has valuation at most
`(m-l)*a` when all its factors are at most `n<p^a`. -/
theorem factorial_factorization_interval_le {p a n l m : ℕ} (hnp : n<p^a)
    (hlm : l≤m) (hmn : m≤n) :
    m.factorial.factorization p≤l.factorial.factorization p+(m-l)*a := by
  induction m generalizing l with
  | zero =>
    have hl : l=0 := by omega
    subst l
    simp
  | succ m ih =>
    by_cases heq : l=m+1
    · simp [heq]
    · have hl : l≤m := by omega
      have hi := ih hl (by omega)
      have hv : (m+1).factorization p≤a :=
        Nat.factorization_le_of_le_pow ((by omega : m+1≤n).trans hnp.le)
      rw [Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
        Finsupp.add_apply]
      have hsub : m+1-l=(m-l)+1 := by omega
      rw [hsub,Nat.add_mul,Nat.one_mul]
      omega

private theorem choose_factorization_add_factorials {n k p : ℕ} (hk : k≤n) :
    (n.choose k).factorization p+k.factorial.factorization p+
      (n-k).factorial.factorization p=n.factorial.factorization p := by
  have h := congrArg (fun t : ℕ => t.factorization p)
    (Nat.choose_mul_factorial_mul_factorial hk)
  rw [Nat.factorization_mul (Nat.mul_ne_zero (Nat.choose_pos hk).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),Finsupp.add_apply,
    Nat.factorization_mul (Nat.choose_pos hk).ne' (Nat.factorial_ne_zero _),Finsupp.add_apply] at h
  exact h

/-- Before the first background multiple of `p`, the coefficient
valuation remains exactly equal to the constant intercept. -/
theorem high_power_node_initial_plateau {p a n : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (s j : ℕ) (hjb : j<n%p) (hnode : p^a∣s+j+1)
    {k : ℕ} (hk : k<n%p-j) :
    ((H n (s+1)).coeff k).factorization p=
      (s+j+1).factorization p+n.factorial.factorization p := by
  have hbn := Nat.mod_le n p
  have hkn : k≤n := by omega
  rw [coeff_factorization_high_power_node hp hnp s j
    (hjb.trans (Nat.mod_lt n hp.pos)) hnode hkn,
    choose_factorization_zero_of_le_mod hp (by omega),zero_add,if_pos (by omega)]
  have hfac := factorization_factorial_sub_of_le_mod hp.pos
    (by omega : k+j+1≤n%p)
  have hsub : n-(k+j+1)=n-k-j-1 := by omega
  rw [hsub] at hfac
  rw [hfac]

/-- An explicit good-remainder condition bounds every preterminal
coefficient below the constant intercept by the line of slope `1/c`.
This estimate works in every number of base-`p` digits. -/
theorem high_power_node_preterminal_line {p a n c : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (ha : 0<a) (s j : ℕ) (hjb : j<n%p)
    (hnode : p^a∣s+j+1) (hgap : 2*c*(j+1)*a≤n%p-j)
    {k : ℕ} (hk : k<n-j) :
    c*((s+j+1).factorization p+n.factorial.factorization p)≤
      c*((H n (s+1)).coeff k).factorization p+k := by
  by_cases hsmall : k<n%p-j
  · rw [high_power_node_initial_plateau hp hnp s j hjb hnode hsmall]
    omega
  have hkn : k≤n := by omega
  have hcoeff := coeff_factorization_high_power_node hp hnp s j
    (hjb.trans (Nat.mod_lt n hp.pos)) hnode hkn
  rw [if_pos (by omega)] at hcoeff
  have hfac := choose_factorization_add_factorials (p:=p) hkn
  have hinterval := factorial_factorization_interval_le (p:=p) hnp
    (l:=n-k-j-1) (m:=n-k) (by omega) (Nat.sub_le _ _)
  have hlen : n-k-(n-k-j-1)=j+1 := by omega
  rw [hlen] at hinterval
  have hbound : (s+j+1).factorization p+n.factorial.factorization p≤
      ((H n (s+1)).coeff k).factorization p+k.factorial.factorization p+(j+1)*a := by
    omega
  have hcp : 2*c≤p-1 := by
    have hca : 2*c≤2*c*(j+1)*a := by
      have h1 := Nat.mul_le_mul_left (2*c) (show 1≤j+1 by omega)
      have h2 := Nat.mul_le_mul_left (2*c*(j+1)) ha
      omega
    have hb := Nat.mod_lt n hp.pos
    omega
  have hfactorial := Nat.factorization_factorial_le_div_pred hp k
  have hprod := Nat.mul_le_mul_left (p-1) hfactorial
  have hmuldiv := Nat.mul_div_le k (p-1)
  have hfg : (p-1)*k.factorial.factorization p≤k := by
    nlinarith
  have hfsmall : 2*c*k.factorial.factorization p≤k :=
    (Nat.mul_le_mul_right _ hcp).trans hfg
  have hrest : 2*c*((j+1)*a)≤k := by nlinarith
  have hbound2 := Nat.mul_le_mul_left (2*c) hbound
  nlinarith

/-- The good-remainder line is a supporting line whenever its constant
intercept is low enough to lie below the unit tail. -/
theorem high_power_node_coefficient_initial_line {p a n c : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (ha : 0<a) (s j : ℕ) (hjb : j<n%p)
    (hnode : p^a∣s+j+1) (hgap : 2*c*(j+1)*a≤n%p-j)
    (hline : c*((s+j+1).factorization p+n.factorial.factorization p)≤n-j)
    {k : ℕ} (hk : k≤n) :
    c*((s+j+1).factorization p+n.factorial.factorization p)≤
      c*((H n (s+1)).coeff k).factorization p+k := by
  by_cases hkw : k<n-j
  · exact high_power_node_preterminal_line hp hnp ha s j hjb hnode hgap hkw
  · rw [high_power_node_unit_tail hp hnp s j hjb hnode hk (by omega),mul_zero,zero_add]
    omega

/-- Beyond the same explicit threshold, the endpoint chord supports
all coefficients, including the higher-digit factorial background. -/
theorem high_power_node_coefficient_chord {p a n c : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (ha : 0<a) (hc : 0<c) (s j : ℕ) (hjb : j<n%p)
    (hnode : p^a∣s+j+1) (hgap : 2*c*(j+1)*a≤n%p-j)
    (hchord : n-j≤c*((s+j+1).factorization p+n.factorial.factorization p))
    {k : ℕ} (_hk : k≤n) :
    ((s+j+1).factorization p+n.factorial.factorization p)*(n-j-k)≤
      (n-j)*((H n (s+1)).coeff k).factorization p := by
  by_cases hkw : k<n-j
  · let E := (s+j+1).factorization p+n.factorial.factorization p
    let v := ((H n (s+1)).coeff k).factorization p
    let w := n-j
    have hline := high_power_node_preterminal_line hp hnp ha s j hjb hnode hgap hkw
    change c*E≤c*v+k at hline
    change w≤c*E at hchord
    change E*(w-k)≤w*v
    have hsub : w-k+k=w := by dsimp [w]; omega
    have hscaled := Nat.mul_le_mul_left w hline
    have hscaled2 := Nat.mul_le_mul_right k hchord
    have hgoal : c*(E*(w-k))≤c*(w*v) := by nlinarith
    exact Nat.le_of_mul_le_mul_left hgoal hc
  · have hz : n-j-k=0 := by omega
    rw [hz,mul_zero]
    exact Nat.zero_le _

end Laguerre
