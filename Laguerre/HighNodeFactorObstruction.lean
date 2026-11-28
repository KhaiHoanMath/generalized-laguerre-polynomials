import Laguerre.TwoDigitHighNodeGeometry
import Laguerre.LowSlopeFactorCriterion
import Laguerre.ParameterCap

/-!
# Corrected high-node occupation for actual Laguerre factors

Let `f` be a monic rational factor of `H n (s+1)`, of degree `d`.
Assume `p` is prime, `n < p²`, `p² ∣ s+j+1`, and
`j < d < n % p - j`. Write `e = v_p(s+j+1)`.

The exact coefficient calculations prove that the high-node Newton
face must have merged: `(e+n/p)*(n%p-j) > n-j`. If it had not merged,
the small-slope criterion would put the entire factor into a unit tail
of degree `j`, contradicting `j < d`.

After merger, the face has width `n-j` and height `e+n/p`. We obtain an
actual occupation `k` with

`d-j ≤ k ≤ d` and `(n-j) ∣ (e+n/p)*k`.

Eliminating the bounded positive occupation gives
`(n-j) ∣ (e+n/p)*d!`. Every coefficient bound and Newton endpoint used
here is proved internally from the displayed arithmetic hypotheses.
The background correction `n/p` is essential when `p ≤ n`.
-/

noncomputable section
namespace Laguerre
open Polynomial Newton

private theorem highNode_coeff_norm {p : ℕ} [hp : Fact p.Prime]
    (n s : ℕ) {k : ℕ} (hk : k≤n) :
    integerPadic p ((H n ((s:ℤ)+1)).coeff k)=
      ((p:ℝ)⁻¹)^(((H n (s+1)).coeff k).factorization p) := by
  have hpos : 0<((H n (s+1)).coeff k:ℕ) := by
    rw [coeff_H,Nat.cast_id]
    apply Nat.mul_pos (Nat.choose_pos hk)
    induction n-k with
    | zero => simp
    | succ l ih => rw [rising_succ]; positivity
  have hcast : (((H n (s+1)).coeff k:ℕ):ℤ)=(H n ((s:ℤ)+1)).coeff k := by
    change (Nat.castRingHom ℤ) ((H n (s+1)).coeff k)=_
    rw [←coeff_map,map_H]
    congr
  rw [←hcast]
  change (padicNorm p ((((H n (s+1)).coeff k:ℕ):ℤ):ℚ):ℝ)=_
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hpos.ne'),Rat.cast_zpow,
    padicValRat.of_int,padicValInt.of_nat,Nat.factorization_def _ hp.out,
    zpow_neg,zpow_natCast,Rat.cast_natCast,←inv_pow]

private theorem highNode_weight_power {p : ℕ} [Fact p.Prime]
    (n s : ℕ) {k c : ℕ} (hk : k≤n) {r : ℝ}
    (hrc : r^c=(p:ℝ)⁻¹) :
    weight (integerPadic p) r (H n ((s:ℤ)+1)) k=
      r^(c*(((H n (s+1)).coeff k).factorization p)+k) := by
  rw [weight,highNode_coeff_norm n s hk,←hrc,←pow_mul,←pow_add]

/-- The exact high-node coefficient calculation gives the two Newton
endpoints needed by the small-slope factor criterion. -/
theorem high_node_initial_endpoints {p n : ℕ} [hp : Fact p.Prime]
    (hnp : n<p^2) (s j : ℕ) (hjb : j<n%p)
    (hnode : p^2∣s+j+1)
    (hline : ((s+j+1).factorization p+n/p)*(n%p-j)≤n-j)
    {r : ℝ} (hr : 0<r) (hr1 : r<1)
    (hrc : r^(n%p-j)=(p:ℝ)⁻¹) :
    Endpoint (integerPadic p) r false (H n ((s:ℤ)+1)) 0 ∧
      Endpoint (integerPadic p) 1 false (H n ((s:ℤ)+1)) (n-j) := by
  let P := H n ((s:ℤ)+1)
  let E := (s+j+1).factorization p+n/p
  let c := n%p-j
  have hjn : j<n := hjb.trans_le (Nat.mod_le n p)
  have he : 0<(s+j+1).factorization p := hp.out.factorization_pos_of_dvd
    (by omega) ((dvd_pow_self p (by decide : (2:ℕ)≠0)).trans hnode)
  have hwt0 : weight (integerPadic p) r P 0=r^(c*E) := by
    rw [highNode_weight_power n s (Nat.zero_le n) hrc,
      high_node_constant_valuation hp.out hnp s j hjb hnode]
    simp [c,E]
  have hwt (k : ℕ) : weight (integerPadic p) r P k≤r^(c*E) := by
    by_cases hk : k≤n
    · rw [highNode_weight_power n s hk hrc]
      exact pow_le_pow_of_le_one hr.le hr1.le
        (high_node_coefficient_initial_line hp.out hnp s j hjb hnode hline hk)
    · rw [weight,coeff_eq_zero_of_natDegree_lt (by simpa [P] using lt_of_not_ge hk),
        map_zero,zero_mul]
      positivity
  have hgauss : P.gaussNorm (integerPadic p) r=r^(c*E) := by
    refine le_antisymm ?_ (hwt0.symm.le.trans (P.le_gaussNorm _ hr.le 0))
    obtain ⟨k,hk⟩ := P.exists_eq_gaussNorm (integerPadic p) r
    rw [hk]
    exact hwt k
  have hleft : Endpoint (integerPadic p) r false P 0 := by
    refine ⟨hwt0.trans hgauss.symm,?_⟩
    intro k hk
    change k<0 at hk
    omega
  have hq0 : (0:ℝ)<(p:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hq1 : (p:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hwtn : weight (integerPadic p) 1 P (n-j)=1 := by
    rw [weight,highNode_coeff_norm n s (Nat.sub_le _ _),one_pow,mul_one,
      coeff_factorization_high_node_piecewise hp.out hnp s j hjb hnode (Nat.sub_le _ _),
      if_neg (lt_irrefl _),pow_zero]
  have hgauss1 : P.gaussNorm (integerPadic p) 1=1 := by
    refine le_antisymm ?_ (hwtn.symm.le.trans (P.le_gaussNorm _ (by norm_num) (n-j)))
    obtain ⟨k,hk⟩ := P.exists_eq_gaussNorm (integerPadic p) 1
    rw [hk]
    simpa [weight] using integerPadic_le_one p (P.coeff k)
  refine ⟨hleft,?_⟩
  refine ⟨hwtn.trans hgauss1.symm,?_⟩
  intro k hk
  change k<n-j at hk
  rw [hgauss1,weight,highNode_coeff_norm n s (by omega),one_pow,mul_one]
  have hv : 0<((H n (s+1)).coeff k).factorization p := by
    rw [coeff_factorization_high_node_piecewise hp.out hnp s j hjb hnode (by omega),
      if_pos hk]
    exact he.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  simpa using pow_lt_pow_right_of_lt_one₀ hq0 hq1 hv

/-- At a square-divisible node with `j<d<n%p-j`, an actual rational
factor of degree `d` forces the high-node valuation past the merger
threshold. All coefficient and Newton estimates are supplied internally. -/
theorem factor_forces_high_node_chord {p n : ℕ} (hp : p.Prime)
    (hnp : n<p^2) (s j : ℕ) (hjb : j<n%p) (hnode : p^2∣s+j+1)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f∣H n ((s+1:ℕ):ℚ))
    (hjd : j<f.natDegree) (hd : f.natDegree<n%p-j) :
    n-j<((s+j+1).factorization p+n/p)*(n%p-j) := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! hline
  let c := n%p-j
  let q : ℝ := (p:ℝ)⁻¹
  let r : ℝ := q^(c:ℝ)⁻¹
  have hc : 0<c := Nat.sub_pos_of_lt hjb
  have hq : 0<q := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hq1 : q<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hr : 0<r := Real.rpow_pos_of_pos hq _
  have hr1 : r<1 := Real.rpow_lt_one hq.le hq1 (by positivity)
  have hrc : r^c=q := Real.rpow_inv_natCast_pow hq.le hc.ne'
  obtain ⟨hsmall,hunit⟩ := high_node_initial_endpoints hnp s j hjb hnode hline hr hr1 hrc
  obtain ⟨F,hF,hFd,hmap⟩ := integral_lift_of_factor hf hdiv
  obtain ⟨G,hFG⟩ := hFd
  have hFG' : F*G=H n ((s:ℤ)+1) := by simpa using hFG.symm
  have hG : G.Monic := hF.of_mul_monic_left (hFG'.symm ▸ monic_H _ _)
  have hdeg : F.natDegree=f.natDegree := by
    rw [←hF.natDegree_map (algebraMap ℤ ℚ),hmap]
  have hres := factor_degree_le_unit_tail_of_small_slope p hF hG hFG' hr hr1 hrc
    hsmall hunit (by rwa [hdeg])
  rw [hdeg,natDegree_H] at hres
  have hjn := hjb.trans_le (Nat.mod_le n p)
  omega

/-- Past the merger threshold, the corrected valuation determines a
single nonunit Newton face of width `n-j`. -/
theorem high_node_merged_endpoints {p n : ℕ} [hp : Fact p.Prime]
    (hnp : n<p^2) (s j : ℕ) (hjb : j<n%p) (hnode : p^2∣s+j+1)
    (hchord : n-j≤((s+j+1).factorization p+n/p)*(n%p-j))
    {r : ℝ} (hr : 0<r) (hr1 : r<1)
    (hrw : r^(n-j)=((p:ℝ)⁻¹)^((s+j+1).factorization p+n/p)) :
    Endpoint (integerPadic p) r false (H n ((s:ℤ)+1)) 0 ∧
      Endpoint (integerPadic p) r true (H n ((s:ℤ)+1)) (n-j) := by
  let P := H n ((s:ℤ)+1)
  let E := (s+j+1).factorization p+n/p
  let w := n-j
  let q : ℝ := (p:ℝ)⁻¹
  have hw : 0<w := Nat.sub_pos_of_lt (hjb.trans_le (Nat.mod_le n p))
  have hq0 : 0<q := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hq1 : q<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hwt0 : weight (integerPadic p) r P 0=r^w := by
    rw [weight,highNode_coeff_norm n s (Nat.zero_le n),pow_zero,mul_one,
      high_node_constant_valuation hp.out hnp s j hjb hnode]
    exact hrw.symm
  have hwtw : weight (integerPadic p) r P w=r^w := by
    rw [weight,highNode_coeff_norm n s (Nat.sub_le _ _),
      coeff_factorization_high_node_piecewise hp.out hnp s j hjb hnode (Nat.sub_le _ _),
      if_neg (lt_irrefl _),pow_zero,one_mul]
  have habove (k : ℕ) (hk : w<k) : weight (integerPadic p) r P k<r^w := by
    by_cases hkn : k≤n
    · rw [weight,highNode_coeff_norm n s hkn,
        coeff_factorization_high_node_piecewise hp.out hnp s j hjb hnode hkn,
        if_neg (by dsimp [w] at hk; omega),pow_zero,one_mul]
      exact pow_lt_pow_right_of_lt_one₀ hr hr1 hk
    · rw [weight,coeff_eq_zero_of_natDegree_lt (by simpa [P] using lt_of_not_ge hkn),
        map_zero,zero_mul]
      positivity
  have hbound (k : ℕ) : weight (integerPadic p) r P k≤r^w := by
    by_cases hkw : k≤w
    · have hkn : k≤n := hkw.trans (Nat.sub_le _ _)
      let v := ((H n (s+1)).coeff k).factorization p
      have hv := high_node_coefficient_chord hp.out hnp s j hjb hnode hchord hkn
      change E*(w-k)≤w*v at hv
      have hx := congrArg (fun t : ℕ => E*t) (Nat.sub_add_cancel hkw)
      have hineq : E*w≤v*w+E*k := by nlinarith
      have hswap : (r^k)^w=(r^w)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      have hpower : (weight (integerPadic p) r P k)^w=q^(v*w+E*k) := by
        rw [weight,highNode_coeff_norm n s hkn,mul_pow,hswap,hrw,
          ←pow_mul,←pow_mul,←pow_add]
      apply le_of_pow_le_pow_left₀ hw.ne' (pow_nonneg hr.le _)
      calc
        _ = q^(v*w+E*k) := hpower
        _ ≤ q^(E*w) := pow_le_pow_of_le_one hq0.le hq1.le hineq
        _ = (r^w)^w := by rw [hrw,←pow_mul]
    · exact (habove k (lt_of_not_ge hkw)).le
  have hgauss : P.gaussNorm (integerPadic p) r=r^w := by
    refine le_antisymm ?_ (hwt0.symm.le.trans (P.le_gaussNorm _ hr.le 0))
    obtain ⟨k,hk⟩ := P.exists_eq_gaussNorm (integerPadic p) r
    rw [hk]
    exact hbound k
  constructor
  · refine ⟨hwt0.trans hgauss.symm,?_⟩
    intro k hk
    change k<0 at hk
    omega
  · refine ⟨hwtw.trans hgauss.symm,?_⟩
    intro k hk
    change w<k at hk
    rw [hgauss]
    exact habove k hk

/-- Corrected occupation divisibility for primes above the square root
of the total degree, including primes below that degree. Its hypotheses
refer only to a genuine
rational factor and explicit arithmetic data. -/
theorem factor_high_node_corrected_occupation {p n : ℕ} (hp : p.Prime)
    (hnp : n<p^2) (s j : ℕ) (hjb : j<n%p) (hnode : p^2∣s+j+1)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f∣H n ((s+1:ℕ):ℚ))
    (hjd : j<f.natDegree) (hd : f.natDegree<n%p-j) :
    ∃ k : ℕ, f.natDegree-j≤k ∧ k≤f.natDegree ∧
      n-j∣((s+j+1).factorization p+n/p)*k := by
  let : Fact p.Prime := ⟨hp⟩
  have hchord := factor_forces_high_node_chord hp hnp s j hjb hnode hf hdiv hjd hd
  let w := n-j
  let E := (s+j+1).factorization p+n/p
  let q : ℝ := (p:ℝ)⁻¹
  let m : ℝ := q^E
  let r : ℝ := m^(w:ℝ)⁻¹
  have hjn : j<n := hjb.trans_le (Nat.mod_le n p)
  have hw : 0<w := Nat.sub_pos_of_lt hjn
  have he : 0<(s+j+1).factorization p := hp.factorization_pos_of_dvd
    (by omega) ((dvd_pow_self p (by decide : (2:ℕ)≠0)).trans hnode)
  have hE : 0<E := he.trans_le (Nat.le_add_right _ _)
  have hq : 0<q := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hq1 : q<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hm : 0<m := pow_pos hq _
  have hm1 : m<1 := by simpa [m] using pow_lt_pow_right_of_lt_one₀ hq hq1 hE
  have hr : 0<r := Real.rpow_pos_of_pos hm _
  have hr1 : r<1 := Real.rpow_lt_one hm.le hm1 (by positivity)
  have hrw : r^w=m := Real.rpow_inv_natCast_pow hm.le hw.ne'
  obtain ⟨hleft,hright⟩ := high_node_merged_endpoints hnp s j hjb hnode hchord.le hr hr1 hrw
  obtain ⟨F,hF,hFd,hmap⟩ := integral_lift_of_factor hf hdiv
  obtain ⟨G,hFG⟩ := hFd
  have hFG' : F*G=H n ((s:ℤ)+1) := by simpa using hFG.symm
  have hG : G.Monic := hF.of_mul_monic_left (hFG'.symm ▸ monic_H _ _)
  have hdeg : F.natDegree=f.natDegree := by
    rw [←hF.natDegree_map (algebraMap ℤ ℚ),hmap]
  have hocc := factor_occupation_of_merged_face p hF hG hFG' hr hrw hleft hright
  simpa only [natDegree_H,hdeg,w,E,Nat.sub_sub_self hjn.le] using hocc

/-- Removing the bounded positive occupation leaves a common factorial
valuation divisibility, with the indispensable background correction. -/
theorem factor_high_node_factorial_valuation_dvd {p n : ℕ} (hp : p.Prime)
    (hnp : n<p^2) (s j : ℕ) (hjb : j<n%p) (hnode : p^2∣s+j+1)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f∣H n ((s+1:ℕ):ℚ))
    (hjd : j<f.natDegree) (hd : f.natDegree<n%p-j) :
    n-j∣((s+j+1).factorization p+n/p)*f.natDegree.factorial := by
  obtain ⟨k,hkl,hku,hdivk⟩ :=
    factor_high_node_corrected_occupation hp hnp s j hjb hnode hf hdiv hjd hd
  have hk : 0<k := (Nat.sub_pos_of_lt hjd).trans_le hkl
  exact hdivk.trans (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hk hku))

end Laguerre
