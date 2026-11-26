import Laguerre.Traces
import Laguerre.FourFibers
import Mathlib.NumberTheory.Niven

/-!
# Divisibility at the totally degenerate fiber

If a monic polynomial specializes modulo `m` to `X^n`, its roots divided by
an `n`-th root of `m` are algebraic integers. This gives the prime-power
conclusion for an integral subset trace in a single argument.
-/

namespace Laguerre

open Polynomial

/-- The identity at the fiber `s=0`, before reduction modulo the parameter. -/
theorem parameter_dvd_H_sub_X_pow {R : Type*} [CommRing R] (n : ℕ) (s : R) :
    C s ∣ H n s-X^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨X*q + H n (s+1), ?_⟩
    rw [H_step_parameter, pow_succ]
    linear_combination X * hq

private theorem integral_aeval {z : ℂ} (hz : IsIntegral ℤ z) (q : ℤ[X]) :
    IsIntegral ℤ (aeval z q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial j c =>
    rw [aeval_monomial]
    exact (show IsIntegral ℤ ((algebraMap ℤ ℂ) c) from isIntegral_algebraMap).mul (hz.pow _)

/-- Every root is integral after division by an `n`-th root of the parameter. -/
theorem integral_scaled_root {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : m ≠ 0)
    {P : ℤ[X]} (hP : P.Monic) (hcong : C m ∣ P-X^n) {z t : ℂ}
    (ht : t^n = (m:ℂ)) (hroot : aeval z P = 0) : IsIntegral ℤ (z/t) := by
  have hz : IsIntegral ℤ z := ⟨P,hP,hroot⟩
  obtain ⟨q,hq⟩ := hcong
  have he := congrArg (aeval z : ℤ[X] →ₐ[ℤ] ℂ) hq
  simp only [map_sub, map_pow, aeval_X, map_mul, aeval_C, hroot, zero_sub] at he
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  apply IsIntegral.of_pow hn
  rw [div_pow, ht, show z^n/(m:ℂ) = -aeval z q by
    apply (div_eq_iff hm').mpr
    change -(z^n) = (m:ℂ)*aeval z q at he
    linear_combination -he]
  exact (integral_aeval hz q).neg

/-- An integer centered sum of any selection of Laguerre roots satisfies `s ∣ a^n`.
Distinctness of the selected roots is unnecessary for this assertion. -/
theorem parameter_dvd_centered_trace_pow {n d : ℕ} (hn : 0 < n) {s a : ℤ} (hs : s ≠ 0)
    (x : Fin d → ℂ) (hroots : ∀ j, (H n (s:ℂ)).IsRoot (x j))
    (htrace : ∑ j, (x j + (s:ℂ)) = (a:ℂ)) : s ∣ a^n := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (s:ℂ) hn
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs
  have ht' : t ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow hn.ne'] at ht
    exact hs' ht.symm
  have htint : IsIntegral ℤ t := IsIntegral.of_pow hn (by rw [ht]; exact isIntegral_algebraMap (R := ℤ) (A := ℂ))
  have hst : IsIntegral ℤ ((s:ℂ)/t) := by
    have hdiv : (s:ℂ)/t = t^(n-1) := (div_eq_iff ht').mpr (by
      rw [← ht, ← pow_succ, show n-1+1=n by omega])
    rw [hdiv]; exact htint.pow _
  have hscaled (j) : IsIntegral ℤ (x j/t) := by
    apply integral_scaled_root hn hs (monic_H n s) (parameter_dvd_H_sub_X_pow n s) ht
    have hj := (hroots j).eq_zero
    simpa only [← Polynomial.eval_map_algebraMap, map_H, eq_intCast] using hj
  have hsum : IsIntegral ℤ ((a:ℂ)/t) := by
    rw [← htrace, Finset.sum_div]
    exact IsIntegral.sum _ fun j _ => by rw [add_div]; exact (hscaled j).add hst
  have hquot := hsum.pow n
  rw [div_pow, ht] at hquot
  obtain ⟨z,hz⟩ := hquot.exists_int_iff_exists_rat.mp ⟨(a:ℚ)^n/s, by push_cast; rfl⟩
  have hz' : (a:ℂ)^n = (s:ℂ)*z := by rw [mul_comm]; exact (div_eq_iff hs').mp hz
  exact ⟨z, by exact_mod_cast hz'⟩

/-- The prime-power divisibility for the centered trace of an integral monic factor. -/
theorem factor_parameter_dvd_trace_pow {n s : ℕ} (hn : 0<n) (hs : 0<s) {g : ℤ[X]}
    (hg : g.Monic) (hdiv : g ∣ H n (s:ℤ)) :
    (s:ℤ) ∣ (-g.nextCoeff+(g.natDegree:ℤ)*(s:ℤ))^n := by
  let f := g.map (algebraMap ℤ ℂ)
  have hdeg : f.natDegree = g.natDegree := hg.natDegree_map _
  have hfdiv : f ∣ H n ((s:ℝ):ℂ) := by
    simpa [f,map_H] using map_dvd (algebraMap ℤ ℂ) hdiv
  obtain ⟨x,_,hroot,hsum⟩ := factor_root_enumeration n (s:ℝ) (by exact_mod_cast hs) (hg.map _) hfdiv
  apply parameter_dvd_centered_trace_pow hn (by exact_mod_cast hs.ne') x
  · simpa using hroot
  · rw [Finset.sum_add_distrib,hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      show f.nextCoeff = (g.nextCoeff : ℂ) from nextCoeff_map_of_monic _ hg,hdeg]
    push_cast; rfl

private theorem integral_power_difference {x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (k : ℕ) : ∃ u : ℂ, IsIntegral ℤ u ∧ y^k-x^k = (y-x)*u := by
  induction k with
  | zero => exact ⟨0, isIntegral_zero, by simp⟩
  | succ k ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨y^k + x*u, (hy.pow _).add (hx.mul hu), by
      rw [pow_succ, pow_succ]; linear_combination x*he⟩

private theorem integral_polynomial_difference {x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (q : ℤ[X]) : ∃ v : ℂ, IsIntegral ℤ v ∧ aeval y q-aeval x q = (y-x)*v := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, hu, eu⟩ := hp
    obtain ⟨v, hv, ev⟩ := hq
    exact ⟨u+v, hu.add hv, by rw [map_add, map_add]; linear_combination eu+ev⟩
  | monomial k c =>
    obtain ⟨u, hu, eu⟩ := integral_power_difference hx hy k
    exact ⟨c*u, (show IsIntegral ℤ ((algebraMap ℤ ℂ) c) from isIntegral_algebraMap).mul hu, by
      rw [aeval_monomial, aeval_monomial]; change (c:ℂ)*y^k-(c:ℂ)*x^k=(y-x)*(c*u)
      linear_combination (c:ℂ)*eu⟩

/-- For a polynomial with only one nonzero residue root, every pair product
of distinct roots has `(n-1)`-st power divisible by the modulus in the ring
of algebraic integers. -/
theorem integral_pair_product {k : ℕ} {c m : ℤ} (hm : m ≠ 0) {P : ℤ[X]} (hP : P.Monic)
    (hcong : C m ∣ P-X^k*(X-C c)) {x y : ℂ} (hxy : y ≠ x)
    (hx : aeval x P = 0) (hy : aeval y P = 0) : IsIntegral ℤ ((x*y)^k/m) := by
  have hix : IsIntegral ℤ x := ⟨P,hP,hx⟩
  have hiy : IsIntegral ℤ y := ⟨P,hP,hy⟩
  obtain ⟨q,hq⟩ := hcong
  have he (z : ℂ) (hz : aeval z P = 0) : z^k*(z-c)+(m:ℂ)*aeval z q = 0 := by
    have h := congrArg (aeval z : ℤ[X] →ₐ[ℤ] ℂ) hq
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, hz, zero_sub] at h
    change -(z^k*(z-c)) = (m:ℂ)*aeval z q at h
    linear_combination -h
  obtain ⟨u,hu,eu⟩ := integral_power_difference hix hiy k
  obtain ⟨v,hv,ev⟩ := integral_polynomial_difference hix hiy q
  have hf : (y-x)*(y^k+(x-c)*u+(m:ℂ)*v) = 0 := by
    linear_combination he y hy - he x hx - (x-(c:ℂ))*eu - (m:ℂ)*ev
  have hf' := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hxy)
  have hvv : (x*y)^k/(m:ℂ) = aeval x q*u - x^k*v := by
    apply (div_eq_iff (by exact_mod_cast hm)).mpr
    rw [mul_pow]
    linear_combination x^k*hf' - u*he x hx
  rw [hvv]
  exact ((integral_aeval hix q).mul hu).sub ((hix.pow k).mul hv)

private theorem dvd_of_integral_ratio_pow {k : ℕ} {m b : ℤ} (hm : m ≠ 0)
    (h : IsIntegral ℤ ((b:ℂ)^k/m)) : m ∣ b^k := by
  obtain ⟨z,hz⟩ := h.exists_int_iff_exists_rat.mp ⟨(b:ℚ)^k/m, by push_cast; rfl⟩
  have he : (b:ℂ)^k=(m:ℂ)*z := by
    rw [mul_comm]; exact (div_eq_iff (by exact_mod_cast hm)).mp hz
  exact ⟨z, by exact_mod_cast he⟩

/-- A two-cluster divisibility sufficient for the global parameter cap.
The two families may have any cardinalities; every cross-pair must be distinct. -/
theorem two_cluster_trace_product {k d e : ℕ} (hk : 0 < k) {c m b : ℤ} (hm : m ≠ 0)
    {P : ℤ[X]} (hP : P.Monic) (hcong : C m ∣ P-X^k*(X-C c))
    (x : Fin d → ℂ) (y : Fin e → ℂ) (hx : ∀ i, aeval (x i) P = 0)
    (hy : ∀ j, aeval (y j) P = 0) (hdiff : ∀ i j, y j ≠ x i)
    (hsum : (∑ i, x i)*(∑ j, y j) = (b:ℂ)) : m ∣ b^k := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (m:ℂ) hk
  have hint (i j) : IsIntegral ℤ (x i*y j/t) := by
    apply IsIntegral.of_pow hk
    rw [div_pow,ht]
    exact integral_pair_product hm hP hcong (hdiff i j) (hx i) (hy j)
  have htot : IsIntegral ℤ ((b:ℂ)/t) := by
    rw [←hsum, Finset.sum_mul, Finset.sum_div]
    apply IsIntegral.sum
    intro i _
    rw [Finset.mul_sum,Finset.sum_div]
    exact IsIntegral.sum _ fun j _ => hint i j
  apply dvd_of_integral_ratio_pow hm
  simpa only [div_pow,ht] using htot.pow k

private theorem rising_param_dvd {R : Type*} [CommRing R] (s t : R) (k : ℕ) :
    s-t ∣ rising s k-rising t k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨rising s k + u*(t+k), by rw [rising_succ, rising_succ]; linear_combination (t+k)*hu⟩

/-- Polynomial congruence at any pair of parameter values. -/
theorem parameter_difference_dvd {R : Type*} [CommRing R] (n : ℕ) (s t : R) :
    C (s-t) ∣ H n s-H n t := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  rw [coeff_sub,coeff_H,coeff_H,←mul_sub]
  exact dvd_mul_of_dvd_right (rising_param_dvd s t _) _

end Laguerre
