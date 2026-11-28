import Laguerre.Edges

/-!
# Integral factor restrictions from Newton endpoints

This module proves two general factor criteria for monic integral
polynomials using the weighted Gauss norm and its extreme indices. No
splitting field or assumed Newton-polygon factorization theorem is
needed.

First, if the left endpoint at radius `p^(-1/c)` is zero, an integral
factor of degree less than `c` has a unit constant coefficient. Its
whole degree is consequently bounded by the unit tail of the product.
The discrete step is that an integral `p`-adic norm strictly greater
than `p⁻¹` must be one.

Second, a face of width `w` and integral height `e`, starting at index
zero, forces `w ∣ e*k` for its occupation `k` in each factor. Endpoint
additivity supplies the lower bound `d-(n-w) ≤ k` and the upper bound
`k ≤ d`. These results apply to any monic integral factorization.
-/

namespace Laguerre.Newton
open Polynomial

theorem integerPadic_eq_inv_pow_of_ne_zero (p : ℕ) [Fact p.Prime]
    {z : ℤ} (hz : z≠0) :
    integerPadic p z=((p:ℝ)⁻¹)^(padicValInt p z) := by
  change (padicNorm p (z:ℚ):ℝ)=_
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hz),Rat.cast_zpow,
    padicValRat.of_int,zpow_neg,zpow_natCast,Rat.cast_natCast,←inv_pow]

/-- An integral coefficient whose norm is greater than `p⁻¹` is a
`p`-adic unit. This is the discrete valuation step in the small-slope
factor obstruction. -/
theorem integerPadic_eq_one_of_inv_lt (p : ℕ) [hp : Fact p.Prime]
    {z : ℤ} (hz : (p:ℝ)⁻¹ < integerPadic p z) : integerPadic p z=1 := by
  have hp' : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have hz0 : z≠0 := by
    intro he
    rw [he,map_zero] at hz
    exact (not_lt_of_ge (by positivity)) hz
  have hq : (z:ℚ)≠0 := by exact_mod_cast hz0
  have hval : integerPadic p z=(p:ℝ)^(-((padicValInt p z:ℕ):ℤ)) := by
    change (padicNorm p (z:ℚ):ℝ)=_
    rw [padicNorm.eq_zpow_of_nonzero hq,Rat.cast_zpow,Rat.cast_natCast,
      padicValRat.of_int]
  rw [hval,←zpow_neg_one] at hz
  have he := (zpow_right_strictMono₀ hp').lt_iff_lt.mp hz
  have he0 : padicValInt p z=0 := by omega
  rw [hval,he0]
  simp

private theorem monic_integerPadic_gauss_one (p : ℕ) [Fact p.Prime]
    {f : ℤ[X]} (hf : f.Monic) : f.gaussNorm (integerPadic p) 1=1 := by
  apply le_antisymm
  · obtain ⟨i,hi⟩ := f.exists_eq_gaussNorm (integerPadic p) 1
    rw [hi]
    simpa using integerPadic_le_one p (f.coeff i)
  · have h := f.le_gaussNorm (integerPadic p) (by norm_num : (0:ℝ)≤1) f.natDegree
    simpa [hf.coeff_natDegree] using h

/-- A polynomial with no roots below the radius `p^(-1/c)` cannot
have a factor of degree below `c` unless all roots of that factor lie
in the unit packet. The conclusion is stated only through Newton
endpoints and the residual degree, without choosing a splitting field. -/
theorem factor_degree_le_unit_tail_of_small_slope (p : ℕ) [Fact p.Prime]
    {P f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic) (hfg : f*g=P)
    {r : ℝ} (hr : 0<r) (hr1 : r<1) {c w : ℕ}
    (hrc : r^c=(p:ℝ)⁻¹)
    (hsmall : Endpoint (integerPadic p) r false P 0)
    (hunit : Endpoint (integerPadic p) 1 false P w)
    (hd : f.natDegree<c) : f.natDegree≤P.natDegree-w := by
  obtain ⟨i,hi⟩ := exists_endpoint (integerPadic p) hr false f hf.ne_zero
  obtain ⟨j,hj⟩ := exists_endpoint (integerPadic p) hr false g hg.ne_zero
  have hprod := hi.mul (integerPadic_nonarch p) hr hf.ne_zero hg.ne_zero hj
  rw [hfg] at hprod
  have hij : i+j=0 := hprod.unique hsmall
  have hi0 : i=0 := by omega
  subst i
  have hlead := f.le_gaussNorm (integerPadic p) hr.le f.natDegree
  have hatt := hi.attains
  simp only [weight,pow_zero,mul_one] at hatt
  rw [←hatt,hf.coeff_natDegree,map_one,one_mul] at hlead
  have hconst : integerPadic p (f.coeff 0)=1 :=
    integerPadic_eq_one_of_inv_lt p
      ((hrc ▸ pow_lt_pow_right_of_lt_one₀ hr hr1 hd).trans_le hlead)
  have hfone : Endpoint (integerPadic p) 1 false f 0 := by
    refine ⟨?_,?_⟩
    · simpa [weight,hconst] using (monic_integerPadic_gauss_one p hf).symm
    · intro k hk
      change k<0 at hk
      omega
  obtain ⟨j,hj⟩ := exists_endpoint (integerPadic p) (by norm_num : (0:ℝ)<1)
    false g hg.ne_zero
  have hproduct := hfone.mul (integerPadic_nonarch p) (by norm_num)
    hf.ne_zero hg.ne_zero hj
  rw [hfg] at hproduct
  have hjw : j=w := by simpa using hproduct.unique hunit
  have hjdeg := hj.le_natDegree (by norm_num : (0:ℝ)<1) hg.ne_zero
  have hdeg : f.natDegree+g.natDegree=P.natDegree := by
    rw [←hf.natDegree_mul hg,hfg]
  omega

/-- The denominator of a Newton slope divides its integral occupation
in every rational factor. The coefficient proof needs only two endpoints. -/
theorem endpoint_occupation_dvd (p : ℕ) [hp : Fact p.Prime]
    {f : ℤ[X]} (hf : f≠0) {r : ℝ} (hr : 0<r) {w e k : ℕ}
    (hrw : r^w=((p:ℝ)⁻¹)^e)
    (hleft : Endpoint (integerPadic p) r false f 0)
    (hright : Endpoint (integerPadic p) r true f k) : w∣e*k := by
  have hzero := mem_support_iff.mp (hleft.mem_support hr hf)
  have htop := mem_support_iff.mp (hright.mem_support hr hf)
  have heq := hleft.attains.trans hright.attains.symm
  simp only [weight,pow_zero,mul_one] at heq
  rw [integerPadic_eq_inv_pow_of_ne_zero p hzero,
    integerPadic_eq_inv_pow_of_ne_zero p htop] at heq
  have hpow := congrArg (fun t : ℝ => t^w) heq
  have hswap : (r^k)^w=(r^w)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [mul_pow,hswap,hrw,←pow_mul,←pow_mul,←pow_mul,←pow_add] at hpow
  have hq0 : (0:ℝ)<(p:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hq1 : (p:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hexp := (pow_right_strictAnti₀ hq0 hq1).injective hpow
  have hmod := congrArg (fun t : ℕ => t%w) hexp
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod,
    Nat.zero_add,Nat.mod_mod] at hmod
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.mul_mod] using hmod.symm)

/-- A merged face with width `w` forces an explicit occupation between
`d-(n-w)` and `d` in a monic degree-`d` factor. No splitting field is used. -/
theorem factor_occupation_of_merged_face (p : ℕ) [Fact p.Prime]
    {P f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic) (hfg : f*g=P)
    {r : ℝ} (hr : 0<r) {w e : ℕ} (hrw : r^w=((p:ℝ)⁻¹)^e)
    (hleft : Endpoint (integerPadic p) r false P 0)
    (hright : Endpoint (integerPadic p) r true P w) :
    ∃ k : ℕ, f.natDegree-(P.natDegree-w)≤k ∧ k≤f.natDegree ∧ w∣e*k := by
  obtain ⟨i,hi⟩ := exists_endpoint (integerPadic p) hr false f hf.ne_zero
  obtain ⟨j,hj⟩ := exists_endpoint (integerPadic p) hr false g hg.ne_zero
  have hprod := hi.mul (integerPadic_nonarch p) hr hf.ne_zero hg.ne_zero hj
  rw [hfg] at hprod
  have hij : i+j=0 := hprod.unique hleft
  have hi0 : i=0 := by omega
  subst i
  obtain ⟨k,hk⟩ := exists_endpoint (integerPadic p) hr true f hf.ne_zero
  obtain ⟨l,hl⟩ := exists_endpoint (integerPadic p) hr true g hg.ne_zero
  have hprod' := hk.mul (integerPadic_nonarch p) hr hf.ne_zero hg.ne_zero hl
  rw [hfg] at hprod'
  have hkl : k+l=w := hprod'.unique hright
  have hkd := hk.le_natDegree hr hf.ne_zero
  have hld := hl.le_natDegree hr hg.ne_zero
  have hdeg : f.natDegree+g.natDegree=P.natDegree := by
    rw [←hf.natDegree_mul hg,hfg]
  refine ⟨k,by omega,hkd,?_⟩
  exact endpoint_occupation_dvd p hf.ne_zero hr hrw hi hk

end Laguerre.Newton
