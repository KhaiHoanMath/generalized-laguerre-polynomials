import Laguerre.SingleHighNodeValuation

/-!
# Newton coefficient geometry with one highly divisible node

Suppose `p` is prime, `n < p²`, and `p²` divides the node `s+j+1`,
where `j < n % p`. Put `a = n / p`, `c = n % p - j`, `w = n-j`,
and `e = v_p(s+j+1)`. The coefficient valuations of `H n (s+1)` have
constant intercept `e+a` and a unit tail starting at index `w`.

The exact coefficient formula contains both a factorial floor and a
binomial carry. From that formula we prove two complementary bounds:

* if `(e+a)*c ≤ w`, the initial line of slope `-1/c` lies below every
  coefficient point;
* if `w ≤ (e+a)*c`, the chord from `(0,e+a)` to `(w,0)` lies below every
  coefficient point.

These are coefficient inequalities over the natural numbers. The next
module, `HighNodeFactorObstruction`, turns them into restrictions on
actual rational factors. In particular the intercept is `e+n/p`, not
`e`: the latter would omit the nonzero factorial background for `p ≤ n`.
-/

namespace Laguerre
open Polynomial

private theorem remainder_before_high_node {p s j : ℕ} (hp : 0<p)
    (hj : j<p) (hnode : p∣s+j+1) : s%p+j+1=p := by
  have hm : (s%p+j+1)%p=0 := by
    simpa only [Nat.add_mod,Nat.mod_mod] using Nat.mod_eq_zero_of_dvd hnode
  have hs := Nat.mod_lt s hp
  by_cases h : s%p+j+1<p
  · rw [Nat.mod_eq_of_lt h] at hm
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p≤s%p+j+1),
      Nat.mod_eq_of_lt (by omega : s%p+j+1-p<p)] at hm
    omega

/-- In the two-digit range, with a high node before the units digit of
the degree, all coefficients on the residual tail are units. On the
other side their valuations consist of one high-node term, a factorial
floor, and the usual binomial carry. -/
theorem coeff_factorization_high_node_piecewise {p n : ℕ}
    (hp : p.Prime) (hnp : n<p^2) (s j : ℕ) (hjb : j<n%p)
    (hnode : p^2∣s+j+1) {k : ℕ} (hk : k≤n) :
    ((H n (s+1)).coeff k).factorization p =
      if k<n-j then (s+j+1).factorization p+(n-j-k-1)/p+
        (if n%p<k%p then 1 else 0) else 0 := by
  have hjp : j<p := hjb.trans (Nat.mod_lt n hp.pos)
  have hjn : j<n := hjb.trans_le (Nat.mod_le n p)
  have hpd : p∣s+j+1 := (dvd_pow_self p (by decide : (2:ℕ)≠0)).trans hnode
  have hrem := remainder_before_high_node hp.pos hjp hpd
  have he : 1≤(s+j+1).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hpd)
  have hval := coeff_factorization_at_high_node hp hnp s j hjn hnode hk
  have hsdiv := Nat.mod_add_div s p
  have hndiv := Nat.mod_add_div n p
  by_cases hkw : k<n-j
  · have hjk : j<n-k := by omega
    rw [if_pos hkw]
    have hsum : s+(n-k)=(n-j-k-1)+p*(s/p+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [hsum,Nat.add_mul_div_left _ _ hp.pos,if_pos hjk] at hval
    omega
  · rw [if_neg hkw]
    have hjk : ¬j<n-k := by omega
    have hsum : s+(n-k)=(s%p+(n-k))+p*(s/p) := by omega
    have hsmall : s%p+(n-k)<p := by omega
    have hkexpr : k=(n%p-(n-k))+p*(n/p) := by omega
    have hkmod : k%p=n%p-(n-k) := by
      conv_lhs => rw [hkexpr]
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt ((Nat.sub_le ..).trans_lt (Nat.mod_lt n hp.pos))
    have hcarry : ¬n%p<k%p := by rw [hkmod]; omega
    rw [hsum,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt hsmall,
      hkmod,if_neg (by omega),if_neg hjk] at hval
    omega

/-- The two possible lower sides lie above the endpoint chord exactly
when the high-node intercept is large enough. This purely arithmetic
inequality supplies the coefficient side of the merged Newton face. -/
theorem high_node_floor_chord_bound {p a c e x : ℕ}
    (hp : 0<p) (hc : c<p) (he : 0<e) (hx : 0<x)
    (hxw : x≤a*p+c) (hchord : a*p+c≤(e+a)*c) :
    (e+a)*x ≤ (a*p+c)*(e+(x-1)/p) := by
  by_cases hxa : a*p<x
  · have hfloor : a≤(x-1)/p :=
      (Nat.le_div_iff_mul_le hp).mpr (by omega)
    nlinarith
  · let q := (x-1)/p+1
    have hq1 : 1≤q := Nat.succ_le_succ (Nat.zero_le _)
    have hqa : q≤a := by
      have h := (Nat.div_lt_iff_lt_mul hp).mpr
        (show x-1<a*p by omega)
      dsimp [q]
      omega
    have hxp : x≤p*q := by
      have h := Nat.mod_lt (x-1) hp
      have hm := Nat.mod_add_div (x-1) p
      have hxid : x-1+1=x := Nat.sub_add_cancel hx
      dsimp [q]
      nlinarith
    have hpc : c≤p*e := by
      have h := Nat.mul_le_mul_left p (show 1≤e from he)
      omega
    have hmid : (e+a)*(p*q) ≤ (a*p+c)*(e+q-1) := by
      have hprod : (0:ℤ)≤((a:ℤ)-q)*((p:ℤ)*e-c) :=
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hqa))
          (sub_nonneg.mpr (by exact_mod_cast hpc))
      zify [show 1≤e+q by omega] at hchord ⊢
      nlinarith
    have heq : e+(x-1)/p=e+q-1 := by simp [q,←Nat.add_assoc]
    rw [heq]
    exact (Nat.mul_le_mul_left (e+a) hxp).trans hmid

/-- All coefficient valuations lie on or above the single endpoint
chord once `n-j ≤ (e+n/p)*(n%p-j)`. The correction `n/p` is the
factorial background absent from the large-prime case. -/
theorem high_node_coefficient_chord {p n : ℕ}
    (hp : p.Prime) (hnp : n<p^2) (s j : ℕ) (hjb : j<n%p)
    (hnode : p^2∣s+j+1)
    (hchord : n-j≤((s+j+1).factorization p+n/p)*(n%p-j))
    {k : ℕ} (hk : k≤n) :
    ((s+j+1).factorization p+n/p)*(n-j-k) ≤
      (n-j)*((H n (s+1)).coeff k).factorization p := by
  have hval := coeff_factorization_high_node_piecewise hp hnp s j hjb hnode hk
  by_cases hkw : k<n-j
  · rw [if_pos hkw] at hval
    have hw : n-j=(n/p)*p+(n%p-j) := by
      have h := Nat.mod_add_div n p
      rw [Nat.mul_comm p (n/p)] at h
      omega
    have he : 0<(s+j+1).factorization p := hp.factorization_pos_of_dvd
      (by omega) ((dvd_pow_self p (by decide : (2:ℕ)≠0)).trans hnode)
    have hb := high_node_floor_chord_bound hp.pos
      ((Nat.sub_le ..).trans_lt (Nat.mod_lt n hp.pos)) he
      (show 0<n-j-k by omega) (by omega : n-j-k≤(n/p)*p+(n%p-j))
      (by rwa [←hw])
    rw [←hw] at hb
    rw [hval]
    exact hb.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · have hz : n-j-k=0 := by omega
    rw [hz,mul_zero]
    exact Nat.zero_le _

/-- The constant valuation includes exactly `n/p` background copies of
the prime when the distinguished node precedes the last base-`p` digit. -/
theorem high_node_constant_valuation {p n : ℕ}
    (hp : p.Prime) (hnp : n<p^2) (s j : ℕ) (hjb : j<n%p)
    (hnode : p^2∣s+j+1) :
    ((H n (s+1)).coeff 0).factorization p=(s+j+1).factorization p+n/p := by
  have hjn : j<n := hjb.trans_le (Nat.mod_le n p)
  have hval := coeff_factorization_high_node_piecewise hp hnp s j hjb hnode
    (k:=0) (Nat.zero_le n)
  have hdiv : (n-j-1)/p=n/p := by
    have heq : n-j-1=(n%p-j-1)+p*(n/p) := by
      have h := Nat.mod_add_div n p
      omega
    rw [heq,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt]
    · simp
    · exact (Nat.sub_le ..).trans_lt ((Nat.sub_le ..).trans_lt (Nat.mod_lt n hp.pos))
  simpa [Nat.sub_pos_of_lt hjn,hdiv] using hval

/-- The initial side of slope `1/c` lies below every preterminal
coefficient, independently of the high-node valuation. -/
theorem high_node_floor_initial_bound {p a c x : ℕ}
    (hp : 0<p) (hc : c≤p) (hx : 0<x) (hxw : x≤a*p+c) :
    c*a+x ≤ c*((x-1)/p)+a*p+c := by
  let q := (x-1)/p
  by_cases hqa : a≤q
  · have h := Nat.mul_le_mul_left c hqa
    dsimp only [q] at h
    omega
  · have hxp : x≤p*(q+1) := by
      have h := Nat.mod_lt (x-1) hp
      have hm := Nat.mod_add_div (x-1) p
      have hxid : x-1+1=x := Nat.sub_add_cancel hx
      dsimp only [q]
      nlinarith
    have hqa' : q+1≤a := by omega
    have hprod : (0:ℤ)≤((p:ℤ)-c)*((a:ℤ)-(q+1)) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hc))
        (sub_nonneg.mpr (by exact_mod_cast hqa'))
    change c*a+x≤c*q+a*p+c
    zify at hxp ⊢
    nlinarith

/-- When the high-node intercept is below the merger threshold, every
coefficient lies above the initial line of slope `1/(n%p-j)`. -/
theorem high_node_coefficient_initial_line {p n : ℕ}
    (hp : p.Prime) (hnp : n<p^2) (s j : ℕ) (hjb : j<n%p)
    (hnode : p^2∣s+j+1)
    (hline : ((s+j+1).factorization p+n/p)*(n%p-j)≤n-j)
    {k : ℕ} (hk : k≤n) :
    (n%p-j)*((s+j+1).factorization p+n/p) ≤
      (n%p-j)*((H n (s+1)).coeff k).factorization p+k := by
  have hval := coeff_factorization_high_node_piecewise hp hnp s j hjb hnode hk
  by_cases hkw : k<n-j
  · rw [if_pos hkw] at hval
    have hw : n-j=(n/p)*p+(n%p-j) := by
      have h := Nat.mod_add_div n p
      rw [Nat.mul_comm p (n/p)] at h
      omega
    have hb := high_node_floor_initial_bound hp.pos
      ((Nat.sub_le ..).trans (Nat.mod_lt n hp.pos).le)
      (show 0<n-j-k by omega) (by omega : n-j-k≤(n/p)*p+(n%p-j))
    rw [Nat.add_assoc,←hw] at hb
    have hx : n-j-k+k=n-j := Nat.sub_add_cancel (by omega)
    have hb' : (n%p-j)*((s+j+1).factorization p+n/p)≤
        (n%p-j)*((s+j+1).factorization p+(n-j-k-1)/p)+k := by nlinarith
    rw [hval]
    exact hb'.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)
  · rw [if_neg hkw] at hval
    rw [hval,mul_zero,zero_add,Nat.mul_comm]
    omega

end Laguerre
