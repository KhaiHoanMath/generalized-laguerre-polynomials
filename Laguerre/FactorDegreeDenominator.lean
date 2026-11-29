import Laguerre.RationalDensityEnergy
import Laguerre.FactorPacketEnergy

/-!
# Denominators of rational factor degrees

If a proper monic factor has degree ratio `d/n=a/b` in lowest terms,
the exact-density energy estimate gives

`n < 1200 a (b-a) (log(s+n)/log n)^2`.

In particular, a factor of degree exactly `n/2` requires a square-root
logarithmic height. All local occupations and adelic energy hypotheses
are supplied from the actual factor; no logarithmic-form estimate is used.
-/

noncomputable section
namespace Laguerre.Adelic
open Polynomial Finset Energy
open scoped Classical

variable {E : Type*} [Field E] [Algebra ℚ E]

theorem factor_rational_density_bound_in_splittingField
    [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (v : PrimeNorms E) {n s a b : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    (ι : E →ₐ[ℚ] ℂ) (hsplit : (H n (s : E)).Splits)
    (f : ℚ[X]) (hf : f.Monic) (hdiv : f ∣ H n (s : ℚ))
    (hd : 0 < f.natDegree) (hdn : f.natDegree < n)
    (hb : 2 ≤ b) (hab : a.Coprime b)
    (hdensity : (f.natDegree : ℝ)/n = (a : ℝ)/b) :
    (n : ℝ) < 1200*(a : ℝ)*(b-a : ℝ)*
      (Real.log ((s : ℝ)+n)/Real.log n)^2 := by
  have hn0 : 0 < n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hns : n ≤ s := by
    have hpow : (n : ℝ) ≤ (n : ℝ)^(5/2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1 : ℝ) ≤ 5/2)
    exact_mod_cast hpow.trans hbig
  have hspl : ((H n (s : ℚ)).map (algebraMap ℚ E)).Splits := by
    simpa only [map_H,map_natCast] using hsplit
  obtain ⟨hpos,S,_,hout,hupper⟩ :=
    factor_energy_budget v hn hns hu ι f hdiv hd hdn hspl
  apply rational_density_bound_of_packet_energy hn0 hs hb hab hu hbig
    (rationalFactorOccupations v f)
  · intro j hj p hp hpn
    have hpr := Nat.prime_of_mem_primeFactors hp
    simpa only [rationalFactorOccupations,dif_pos hpr,mul_comm] using
      node_factor_occupation_dvd v ⟨p,hpr⟩ hpn hs hj
        (Nat.dvd_of_mem_primeFactors hp) hsplit hf hdiv
  · rw [← hdensity]
    exact (factor_packet_sum_le v hs hsplit f hdiv S hpos hout).trans_lt hupper

end Laguerre.Adelic

namespace Laguerre
open Polynomial

/-- A proper rational factor with reduced degree ratio `a/b` forces
the exact-denominator energy inequality. -/
theorem factor_rational_density_bound {n s a b : ℕ}
    (hn : 2 ≤ n) (hs : 0 < s) (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s : ℚ))
    (hd : 0 < f.natDegree) (hdn : f.natDegree < n)
    (hb : 2 ≤ b) (hab : a.Coprime b)
    (hdensity : (f.natDegree : ℝ)/n = (a : ℝ)/b) :
    (n : ℝ) < 1200*(a : ℝ)*(b-a : ℝ)*
      (Real.log ((s : ℝ)+n)/Real.log n)^2 := by
  let E := (H n (s : ℚ)).SplittingField
  have : IsSplittingField ℚ E (H n (s : ℚ)) :=
    Polynomial.IsSplittingField.splittingField (H n (s : ℚ))
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field
    (p := H n (s : ℚ)) (Adelic.laguerre_separable n hs)
  let v := Adelic.PrimeNorms.canonical E
  let ι : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hsplit : (H n (s : E)).Splits := by
    simpa only [map_H,map_natCast] using SplittingField.splits (H n (s : ℚ))
  exact Adelic.factor_rational_density_bound_in_splittingField v hn hs hu hbig
    ι hsplit f hf hdiv hd hdn hb hab hdensity

/-- A degree ratio with denominator `b` can occur only above its
square-root height threshold. The numerator-free form is convenient
when the reduced denominator is known but the numerator is not. -/
theorem factor_degree_denominator_bound {n s a b : ℕ}
    (hn : 2 ≤ n) (hs : 0 < s) (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s : ℚ))
    (hd : 0 < f.natDegree) (hdn : f.natDegree < n)
    (hb : 2 ≤ b) (hab : a.Coprime b)
    (hdensity : (f.natDegree : ℝ)/n = (a : ℝ)/b) :
    (n : ℝ) < 300*(b : ℝ)^2*
      (Real.log ((s : ℝ)+n)/Real.log n)^2 := by
  have h := factor_rational_density_bound hn hs hu hbig hf hdiv hd hdn hb hab hdensity
  have hnum : 4*(a : ℝ)*(b-a : ℝ) ≤ (b : ℝ)^2 := by
    nlinarith [sq_nonneg ((b : ℝ)-2*a)]
  have hmul := mul_le_mul_of_nonneg_right hnum
    (sq_nonneg (Real.log ((s : ℝ)+n)/Real.log n))
  nlinarith

/-- Half-degree factors are impossible throughout the closed
square-root quotient range. This excludes that factor shape even when
the full irreducibility theorem is not yet available. -/
theorem no_half_degree_factor_of_height {n s : ℕ}
    (hn : 2 ≤ n) (hs : 0 < s) (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    (hheight : 1200*(Real.log ((s : ℝ)+n)/Real.log n)^2 ≤ n)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s : ℚ)) :
    2*f.natDegree ≠ n := by
  intro hhalf
  have hd : 0 < f.natDegree := by omega
  have hdn : f.natDegree < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdensity : (f.natDegree : ℝ)/n = (1 : ℝ)/2 := by
    apply (div_eq_div_iff hn'.ne' (by norm_num)).mpr
    have h : 2*(f.natDegree : ℝ) = n := by exact_mod_cast hhalf
    linarith
  have h := factor_rational_density_bound hn hs hu hbig hf hdiv hd hdn
    (a := 1) (b := 2) (by decide) (by decide) (by simpa using hdensity)
  norm_num at h
  linarith

/-- A formulation using the actual greatest common divisor of the factor
degree and the total degree, with no reduced fraction supplied by the caller. -/
theorem factor_degree_gcd_bound {n s : ℕ}
    (hn : 2 ≤ n) (hs : 0 < s) (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s : ℚ))
    (hd : 0 < f.natDegree) (hdn : f.natDegree < n) :
    (f.natDegree.gcd n : ℝ)^2 < 300*(n : ℝ)*
      (Real.log ((s : ℝ)+n)/Real.log n)^2 := by
  let g := f.natDegree.gcd n
  let a := f.natDegree/g
  let b := n/g
  have hn0 : 0 < n := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn0
  have hga : g*a = f.natDegree := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g*b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hb0 : 0 < b := Nat.div_pos
    (Nat.le_of_dvd hn0 (Nat.gcd_dvd_right _ _)) hg
  have hb : 2 ≤ b := by
    by_contra! h
    have hb1 : b = 1 := by omega
    have hng : n = g := by simpa only [hb1,mul_one] using hgb.symm
    have hgd : g ≤ f.natDegree := Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)
    omega
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
  have hdensity : (f.natDegree : ℝ)/n = (a : ℝ)/b := by
    apply (div_eq_div_iff hn'.ne' hb'.ne').mpr
    have hcross : f.natDegree*b = a*n := by
      calc
        _ = (g*a)*b := by rw [hga]
        _ = a*(g*b) := by ring
        _ = _ := by rw [hgb]
    exact_mod_cast hcross
  have h := factor_degree_denominator_bound hn hs hu hbig hf hdiv hd hdn hb hab hdensity
  have hbreal : (b : ℝ) = (n : ℝ)/g := by
    apply (eq_div_iff hg'.ne').mpr
    exact_mod_cast (show b*g = n by simpa only [mul_comm] using hgb)
  rw [hbreal] at h
  have hscaled := mul_lt_mul_of_pos_right h (sq_pos_of_pos hg')
  have hright : 300*((n : ℝ)/g)^2*(Real.log ((s : ℝ)+n)/Real.log n)^2*(g : ℝ)^2 =
      n*(300*(n : ℝ)*(Real.log ((s : ℝ)+n)/Real.log n)^2) := by
    field_simp
  rw [hright] at hscaled
  exact (mul_lt_mul_iff_right₀ hn').mp hscaled

end Laguerre
