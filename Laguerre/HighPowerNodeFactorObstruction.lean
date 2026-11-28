import Laguerre.HighPowerNodeGeometry
import Laguerre.LowSlopeFactorCriterion
import Laguerre.ParameterCap

/-!
# Actual factor occupations with the full factorial correction

Let `f` be a monic rational factor of `H n (s+1)`, of degree `d`,
and let `p^a > n` divide `s+j+1`. Assume `a>0`, `j<d`, and

`2*(d+1)*(j+1)*a ≤ n%p-j`.

The explicit residue gap forces the supporting Newton face to merge.
Its width is `n-j` and its height is
`E = v_p(s+j+1) + v_p(n!)`. The proved endpoint is an actual occupation
`k` satisfying

`d-j ≤ k ≤ d` and `(n-j) ∣ E*k`.

In particular `n ≤ 2*d*v_p(s+j+1)+2*j`. This extends the two-digit
local calculation to arbitrary primes with the stated residue gap.
All coefficient and Newton assertions follow from these arithmetic
hypotheses; they are not supplied as external premises. The result does
not eliminate primes that fail the gap, and does not by itself prove
uniform irreducibility.
-/

noncomputable section
namespace Laguerre
open Polynomial Newton

private theorem highPowerNode_coeff_norm {p : ℕ} [hp : Fact p.Prime]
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

private theorem highPowerNode_weight_power {p : ℕ} [Fact p.Prime]
    (n s : ℕ) {k c : ℕ} (hk : k≤n) {r : ℝ}
    (hrc : r^c=(p:ℝ)⁻¹) :
    weight (integerPadic p) r (H n ((s:ℤ)+1)) k=
      r^(c*(((H n (s+1)).coeff k).factorization p)+k) := by
  rw [weight,highPowerNode_coeff_norm n s hk,←hrc,←pow_mul,←pow_add]

/-- The exact high-node coefficient calculation gives the two Newton
endpoints needed by the small-slope factor criterion. -/
theorem high_power_node_initial_endpoints {p a n c : ℕ} [hp : Fact p.Prime]
    (hnp : n<p^a) (ha : 0<a) (s j : ℕ) (hjb : j<n%p)
    (hnode : p^a∣s+j+1)
    (hgap : 2*c*(j+1)*a≤n%p-j)
    (hline : c*((s+j+1).factorization p+n.factorial.factorization p)≤n-j)
    {r : ℝ} (hr : 0<r) (hr1 : r<1)
    (hrc : r^c=(p:ℝ)⁻¹) :
    Endpoint (integerPadic p) r false (H n ((s:ℤ)+1)) 0 ∧
      Endpoint (integerPadic p) 1 false (H n ((s:ℤ)+1)) (n-j) := by
  let P := H n ((s:ℤ)+1)
  let E := (s+j+1).factorization p+n.factorial.factorization p
  have hjn : j<n := hjb.trans_le (Nat.mod_le n p)
  have he : 0<(s+j+1).factorization p := hp.out.factorization_pos_of_dvd
    (by omega) ((dvd_pow_self p ha.ne').trans hnode)
  have hwt0 : weight (integerPadic p) r P 0=r^(c*E) := by
    rw [highPowerNode_weight_power n s (Nat.zero_le n) hrc,
      high_power_node_constant_valuation hp.out hnp s j hjb hnode]
    simp [E]
  have hwt (k : ℕ) : weight (integerPadic p) r P k≤r^(c*E) := by
    by_cases hk : k≤n
    · rw [highPowerNode_weight_power n s hk hrc]
      exact pow_le_pow_of_le_one hr.le hr1.le
        (high_power_node_coefficient_initial_line hp.out hnp ha s j hjb hnode hgap hline hk)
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
    rw [weight,highPowerNode_coeff_norm n s (Nat.sub_le _ _),one_pow,mul_one,
      high_power_node_unit_tail hp.out hnp s j hjb hnode (Nat.sub_le _ _) le_rfl,pow_zero]
  have hgauss1 : P.gaussNorm (integerPadic p) 1=1 := by
    refine le_antisymm ?_ (hwtn.symm.le.trans (P.le_gaussNorm _ (by norm_num) (n-j)))
    obtain ⟨k,hk⟩ := P.exists_eq_gaussNorm (integerPadic p) 1
    rw [hk]
    simpa [weight] using integerPadic_le_one p (P.coeff k)
  refine ⟨hleft,?_⟩
  refine ⟨hwtn.trans hgauss1.symm,?_⟩
  intro k hk
  change k<n-j at hk
  rw [hgauss1,weight,highPowerNode_coeff_norm n s (by omega),one_pow,mul_one]
  have hv : 0<((H n (s+1)).coeff k).factorization p := by
    rw [coeff_factorization_high_power_node hp.out hnp s j
      (hjb.trans (Nat.mod_lt n hp.out.pos)) hnode (by omega),if_pos (by omega)]
    omega
  simpa using pow_lt_pow_right_of_lt_one₀ hq0 hq1 hv

/-- Under the explicit residue gap, an actual rational factor of degree
`d<c` with `j<d` forces the higher-digit corrected intercept past the
merger threshold. All coefficient estimates are supplied internally. -/
theorem factor_forces_high_power_node_chord {p a n c : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (ha : 0<a) (s j : ℕ) (hjb : j<n%p) (hnode : p^a∣s+j+1)
    (hgap : 2*c*(j+1)*a≤n%p-j)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f∣H n ((s+1:ℕ):ℚ))
    (hjd : j<f.natDegree) (hd : f.natDegree<c) :
    n-j<c*((s+j+1).factorization p+n.factorial.factorization p) := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! hline
  let q : ℝ := (p:ℝ)⁻¹
  let r : ℝ := q^(c:ℝ)⁻¹
  have hc : 0<c := by omega
  have hq : 0<q := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hq1 : q<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hr : 0<r := Real.rpow_pos_of_pos hq _
  have hr1 : r<1 := Real.rpow_lt_one hq.le hq1 (by positivity)
  have hrc : r^c=q := Real.rpow_inv_natCast_pow hq.le hc.ne'
  obtain ⟨hsmall,hunit⟩ := high_power_node_initial_endpoints hnp ha s j hjb hnode hgap hline hr hr1 hrc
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
theorem high_power_node_merged_endpoints {p a n c : ℕ} [hp : Fact p.Prime]
    (hnp : n<p^a) (ha : 0<a) (s j : ℕ) (hjb : j<n%p) (hnode : p^a∣s+j+1)
    (hgap : 2*c*(j+1)*a≤n%p-j)
    (hc : 0<c)
    (hchord : n-j≤c*((s+j+1).factorization p+n.factorial.factorization p))
    {r : ℝ} (hr : 0<r) (hr1 : r<1)
    (hrw : r^(n-j)=((p:ℝ)⁻¹)^((s+j+1).factorization p+n.factorial.factorization p)) :
    Endpoint (integerPadic p) r false (H n ((s:ℤ)+1)) 0 ∧
      Endpoint (integerPadic p) r true (H n ((s:ℤ)+1)) (n-j) := by
  let P := H n ((s:ℤ)+1)
  let E := (s+j+1).factorization p+n.factorial.factorization p
  let w := n-j
  let q : ℝ := (p:ℝ)⁻¹
  have hw : 0<w := Nat.sub_pos_of_lt (hjb.trans_le (Nat.mod_le n p))
  have hq0 : 0<q := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hq1 : q<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hwt0 : weight (integerPadic p) r P 0=r^w := by
    rw [weight,highPowerNode_coeff_norm n s (Nat.zero_le n),pow_zero,mul_one,
      high_power_node_constant_valuation hp.out hnp s j hjb hnode]
    exact hrw.symm
  have hwtw : weight (integerPadic p) r P w=r^w := by
    rw [weight,highPowerNode_coeff_norm n s (Nat.sub_le _ _),
      high_power_node_unit_tail hp.out hnp s j hjb hnode (Nat.sub_le _ _) le_rfl,pow_zero,one_mul]
  have habove (k : ℕ) (hk : w<k) : weight (integerPadic p) r P k<r^w := by
    by_cases hkn : k≤n
    · rw [weight,highPowerNode_coeff_norm n s hkn,
        high_power_node_unit_tail hp.out hnp s j hjb hnode hkn (by dsimp [w] at hk; omega),pow_zero,one_mul]
      exact pow_lt_pow_right_of_lt_one₀ hr hr1 hk
    · rw [weight,coeff_eq_zero_of_natDegree_lt (by simpa [P] using lt_of_not_ge hkn),
        map_zero,zero_mul]
      positivity
  have hbound (k : ℕ) : weight (integerPadic p) r P k≤r^w := by
    by_cases hkw : k≤w
    · have hkn : k≤n := hkw.trans (Nat.sub_le _ _)
      let v := ((H n (s+1)).coeff k).factorization p
      have hv := high_power_node_coefficient_chord hp.out hnp ha hc s j hjb hnode hgap hchord hkn
      change E*(w-k)≤w*v at hv
      have hx := congrArg (fun t : ℕ => E*t) (Nat.sub_add_cancel hkw)
      have hineq : E*w≤v*w+E*k := by nlinarith
      have hswap : (r^k)^w=(r^w)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      have hpower : (weight (integerPadic p) r P k)^w=q^(v*w+E*k) := by
        rw [weight,highPowerNode_coeff_norm n s hkn,mul_pow,hswap,hrw,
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

/-- Corrected occupation divisibility at any prime satisfying the
explicit residue gap. The full factorial correction is retained, and
there is no restriction to the two-digit range. -/
theorem factor_high_power_node_corrected_occupation {p a n c : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (ha : 0<a) (s j : ℕ) (hjb : j<n%p) (hnode : p^a∣s+j+1)
    (hgap : 2*c*(j+1)*a≤n%p-j)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f∣H n ((s+1:ℕ):ℚ))
    (hjd : j<f.natDegree) (hd : f.natDegree<c) :
    ∃ k : ℕ, f.natDegree-j≤k ∧ k≤f.natDegree ∧
      n-j∣((s+j+1).factorization p+n.factorial.factorization p)*k := by
  let : Fact p.Prime := ⟨hp⟩
  have hchord := factor_forces_high_power_node_chord hp hnp ha s j hjb hnode hgap hf hdiv hjd hd
  let w := n-j
  let E := (s+j+1).factorization p+n.factorial.factorization p
  let q : ℝ := (p:ℝ)⁻¹
  let m : ℝ := q^E
  let r : ℝ := m^(w:ℝ)⁻¹
  have hjn : j<n := hjb.trans_le (Nat.mod_le n p)
  have hw : 0<w := Nat.sub_pos_of_lt hjn
  have he : 0<(s+j+1).factorization p := hp.factorization_pos_of_dvd
    (by omega) ((dvd_pow_self p ha.ne').trans hnode)
  have hE : 0<E := he.trans_le (Nat.le_add_right _ _)
  have hq : 0<q := inv_pos.mpr (by exact_mod_cast hp.pos)
  have hq1 : q<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hm : 0<m := pow_pos hq _
  have hm1 : m<1 := by simpa [m] using pow_lt_pow_right_of_lt_one₀ hq hq1 hE
  have hr : 0<r := Real.rpow_pos_of_pos hm _
  have hr1 : r<1 := Real.rpow_lt_one hm.le hm1 (by positivity)
  have hrw : r^w=m := Real.rpow_inv_natCast_pow hm.le hw.ne'
  obtain ⟨hleft,hright⟩ := high_power_node_merged_endpoints hnp ha s j hjb hnode hgap (by omega) hchord.le hr hr1 hrw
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
theorem factor_high_power_node_factorial_valuation_dvd {p a n c : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (ha : 0<a) (s j : ℕ) (hjb : j<n%p) (hnode : p^a∣s+j+1)
    (hgap : 2*c*(j+1)*a≤n%p-j)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f∣H n ((s+1:ℕ):ℚ))
    (hjd : j<f.natDegree) (hd : f.natDegree<c) :
    n-j∣((s+j+1).factorization p+n.factorial.factorization p)*f.natDegree.factorial := by
  obtain ⟨k,hkl,hku,hdivk⟩ :=
    factor_high_power_node_corrected_occupation hp hnp ha s j hjb hnode hgap hf hdiv hjd hd
  have hk : 0<k := (Nat.sub_pos_of_lt hjd).trans_le hkl
  exact hdivk.trans (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial hk hku))

/-- A direct degree-dependent version of corrected occupation. The
modulus exponent, node index, and residue gap are the only local inputs;
no Newton-polygon or coefficient-profile hypothesis is left open. -/
theorem factor_high_power_node_occupation_of_degree_gap {p a n : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (ha : 0<a) (s j : ℕ) (hnode : p^a∣s+j+1)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f∣H n ((s+1:ℕ):ℚ))
    (hjd : j<f.natDegree)
    (hgap : 2*(f.natDegree+1)*(j+1)*a≤n%p-j) :
    ∃ k : ℕ, f.natDegree-j≤k ∧ k≤f.natDegree ∧
      n-j∣((s+j+1).factorization p+n.factorial.factorization p)*k := by
  have hpos : 0<2*(f.natDegree+1)*(j+1)*a := by positivity
  have hjb : j<n%p := by omega
  exact factor_high_power_node_corrected_occupation hp hnp ha s j hjb hnode hgap
    hf hdiv hjd (by omega)

/-- The same local restriction forces a quantitatively large node
valuation. The factorial background contributes at most half the degree
once the displayed residue gap holds. -/
theorem factor_high_power_node_valuation_lower {p a n : ℕ} (hp : p.Prime)
    (hnp : n<p^a) (ha : 0<a) (s j : ℕ) (hnode : p^a∣s+j+1)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f∣H n ((s+1:ℕ):ℚ))
    (hjd : j<f.natDegree)
    (hgap : 2*(f.natDegree+1)*(j+1)*a≤n%p-j) :
    n≤2*f.natDegree*(s+j+1).factorization p+2*j := by
  obtain ⟨k,hkl,hku,hdivk⟩ :=
    factor_high_power_node_occupation_of_degree_gap hp hnp ha s j hnode hf hdiv hjd hgap
  have hk : 0<k := (Nat.sub_pos_of_lt hjd).trans_le hkl
  have he : 0<(s+j+1).factorization p := hp.factorization_pos_of_dvd
    (by omega) ((dvd_pow_self p ha.ne').trans hnode)
  have hpos : 0<2*(f.natDegree+1)*(j+1)*a := by positivity
  have hjb : j<n%p := by omega
  have hjn : j<n := hjb.trans_le (Nat.mod_le n p)
  have hwd : n-j≤((s+j+1).factorization p+n.factorial.factorization p)*f.natDegree :=
    (Nat.le_of_dvd (by positivity) hdivk).trans (Nat.mul_le_mul_left _ hku)
  have hcp : 2*f.natDegree≤p-1 := by
    have h1 := Nat.mul_le_mul_left (2*(f.natDegree+1)) (show 1≤j+1 by omega)
    have h2 := Nat.mul_le_mul_left (2*(f.natDegree+1)*(j+1)) ha
    have hb := Nat.mod_lt n hp.pos
    omega
  have hfac := Nat.factorization_factorial_le_div_pred hp n
  have hprod := Nat.mul_le_mul_left (p-1) hfac
  have hmuldiv := Nat.mul_div_le n (p-1)
  have hfg : (p-1)*n.factorial.factorization p≤n := by nlinarith
  have hfg2 : 2*f.natDegree*n.factorial.factorization p≤n :=
    (Nat.mul_le_mul_right _ hcp).trans hfg
  have hsub : n-j+j=n := Nat.sub_add_cancel hjn.le
  nlinarith

end Laguerre
