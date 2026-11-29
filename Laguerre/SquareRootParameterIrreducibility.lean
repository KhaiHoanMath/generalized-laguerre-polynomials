import Laguerre.WeightedFareyEnergy
import Laguerre.UniformIrreducibility

/-!
# Unconditional irreducibility through a square-root height range

The weighted Farey exclusion gives an actual-factor alternative
`d < 19200` or `n < 4915200 A²`, where `A = log(s+n)/log n`.
The proved Padé tangent bound excludes the first alternative throughout
the closed second threshold. The small-parameter theorem then covers all
positive integral parameters in this height range, without any estimate
for linear forms in logarithms.
-/

noncomputable section
namespace Laguerre.Adelic
open Polynomial Finset Energy
open scoped Classical
variable {E : Type*} [Field E] [Algebra ℚ E]

/-- The Farey dichotomy in any finite Galois splitting field. The energy
upper bound, packet occupation divisibility, and node selection are all
derived from the polynomial and its monic rational divisor. -/
theorem factor_weighted_farey_bound [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (v : PrimeNorms E) {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hbig : (n:ℝ)^(5/2:ℝ) ≤ s)
    (ι : E →ₐ[ℚ] ℂ) (hsplit : (H n (s:E)).Splits)
    (f : ℚ[X]) (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ))
    (hd : 0 < f.natDegree) (hdhalf : 2*f.natDegree ≤ n) :
    (f.natDegree:ℝ) < 19200 ∨ (n:ℝ) < 4915200 *
      (Real.log ((s:ℝ)+n)/Real.log n)^2 := by
  have hn0 : 0 < n := by omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hns : n ≤ s := by
    have hpow : (n:ℝ) ≤ (n:ℝ)^(5/2:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1:ℝ) ≤ 5/2)
    exact_mod_cast hpow.trans hbig
  have hspl : ((H n (s:ℚ)).map (algebraMap ℚ E)).Splits := by
    simpa only [map_H,map_natCast] using hsplit
  obtain ⟨hpos,S,_,hout,hupper⟩ :=
    factor_energy_budget v hn hns hu ι f hdiv hd (by omega) hspl
  apply weighted_farey_dichotomy_of_packet_bound hn0 hs hu hbig hd hdhalf
    (rationalFactorOccupations v f)
  · intro j hj p hp hpn
    have hpr := Nat.prime_of_mem_primeFactors hp
    simpa only [rationalFactorOccupations,dif_pos hpr,mul_comm] using
      node_factor_occupation_dvd v ⟨p,hpr⟩ hpn hs hj
        (Nat.dvd_of_mem_primeFactors hp) hsplit hf hdiv
  · exact (factor_packet_sum_le v hs hsplit f hdiv S hpos hout).trans_lt hupper

end Laguerre.Adelic

namespace Laguerre
open Polynomial

/-- Lemma 3.20 for every monic rational factor of the actual specialization.
The choice of a splitting field and all local/global energy data are internal
to the proof. -/
theorem weighted_farey_factor_degree {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n:ℝ)) (hbig : (n:ℝ)^(5/2:ℝ) ≤ s)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s:ℚ))
    (hd : 0 < f.natDegree) (hdhalf : 2*f.natDegree ≤ n) :
    (f.natDegree:ℝ) < 19200 ∨ (n:ℝ) < 4915200 *
      (Real.log ((s:ℝ)+n)/Real.log n)^2 := by
  let E := (H n (s:ℚ)).SplittingField
  have : IsSplittingField ℚ E (H n (s:ℚ)) :=
    Polynomial.IsSplittingField.splittingField (H n (s:ℚ))
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field
    (p := H n (s:ℚ)) (Adelic.laguerre_separable n hs)
  let v := Adelic.PrimeNorms.canonical E
  let ι : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hsplit : (H n (s:E)).Splits := by
    simpa only [map_H,map_natCast] using SplittingField.splits (H n (s:ℚ))
  exact Adelic.factor_weighted_farey_bound v hn hs hu hbig ι hsplit f hf hdiv hd hdhalf

/-- The existing logarithmic degree threshold is more than sufficient
for the tangent lower bound to exclude the small-degree alternative. -/
theorem square_root_tangent_comparison {n A : ℝ} (hn : 0<n)
    (hu : 10000≤Real.log n) (hA : 0<A)
    (hheight : 4915200*A^2≤n) :
    19200<n/(16*A) := by
  have hexp := Real.pow_div_factorial_le_exp
    (x:=Real.log n) (by linarith) 2
  rw [Real.exp_log hn] at hexp
  norm_num at hexp
  have hnlarge : 19200<n := by nlinarith
  apply (lt_div_iff₀ (by positivity : 0<16*A)).mpr
  by_contra! h
  have hsquare := pow_le_pow_left₀ hn.le h 2
  nlinarith

/-- Every specialization in the large-parameter range is irreducible at
the exact closed square-root cutoff `4915200 (log(s+n)/log n)² ≤ n`. -/
theorem large_parameter_irreducible_of_square_root_height {n s : ℕ}
    (hn : 0<n) (hs : 0<s) (hu : 10000≤Real.log (n:ℝ))
    (hbig : (n:ℝ)^(5/2:ℝ)≤s)
    (hheight : 4915200*(Real.log ((s:ℝ)+n)/Real.log n)^2≤n) :
    Irreducible (H n (s:ℚ)) := by
  by_contra hr
  obtain ⟨d,hdpos,hdhalf,f,hf,hfd,hdiv⟩ := exists_smallFactor n s hn hr
  subst d
  have hn2 : 2≤n := by
    by_contra! h
    have hn1 : n=1 := by omega
    norm_num [hn1] at hu
  rcases weighted_farey_factor_degree hn2 hs hu hbig hf hdiv hdpos hdhalf with
    hsmall | hlarge
  · have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hlogn : 0<Real.log (n:ℝ) := by linarith
    have hn1 : (1:ℝ)<n := (Real.log_pos_iff hn'.le).mp hlogn
    have hs' : (0:ℝ)<s := by exact_mod_cast hs
    have hA : 0<Real.log ((s:ℝ)+n)/Real.log n :=
      div_pos (Real.log_pos (by linarith)) hlogn
    have htangent := square_root_tangent_comparison hn' hu hA hheight
    have hdegree := tangent_factor_degree hn hs hu hbig hf hdiv hdpos
    linarith
  · exact (not_lt_of_ge hheight) hlarge

/-- One absolute degree threshold covers the full square-root height
range, including the independently proved small-parameter range. -/
theorem exists_square_root_height_irreducible :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      4915200*(Real.log ((s:ℝ)+n)/Real.log n)^2≤n →
      Irreducible (H n (s:ℚ)) := by
  obtain ⟨Nsmall,hsmall⟩ := exists_small_parameter_irreducible
  refine ⟨max Nsmall (3^10000),?_⟩
  intro n s hn hs hheight
  rcases lt_or_ge (s:ℝ) ((n:ℝ)^(5/2:ℝ)) with hlow | hhigh
  · exact hsmall n s ((le_max_left ..).trans hn) hs hlow
  · obtain ⟨hn0,hu⟩ := log_degree_of_exp_threshold ((le_max_right ..).trans hn)
    exact large_parameter_irreducible_of_square_root_height hn0 hs hu hhigh hheight

/-- A parameter-only square-root bound implies the exact normalized
cutoff. The explicit auxiliary degree condition has no parameter dependence. -/
theorem square_root_cutoff_of_parameter_height {n s : ℕ}
    (hn : 10000^2≤n) (hs : 0<s)
    (hheight : Real.log (s:ℝ)≤Real.sqrt n*Real.log n/5000) :
    4915200*(Real.log ((s:ℝ)+n)/Real.log n)^2≤n := by
  have hnlarge : (10000:ℝ)^2≤n := by exact_mod_cast hn
  have hn' : (0:ℝ)<n := by nlinarith
  have hn1 : (1:ℝ)<n := by nlinarith
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hu : 0<Real.log (n:ℝ) := Real.log_pos hn1
  let x := Real.sqrt (n:ℝ)
  have hx : 0<x := Real.sqrt_pos.2 hn'
  have hx2 : x^2=n := Real.sq_sqrt hn'.le
  have hx10000 : 10000≤x := by nlinarith
  let T := x*Real.log (n:ℝ)/5000
  have huT : Real.log (n:ℝ)≤T := by dsimp [T]; nlinarith
  have hsT : (s:ℝ)≤Real.exp T := (Real.log_le_iff_le_exp hs').mp hheight
  have hnT : (n:ℝ)≤Real.exp T := (Real.log_le_iff_le_exp hn').mp huT
  have hsum : Real.log ((s:ℝ)+n)≤T+Real.log 2 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    linarith
  have hlog2 : Real.log (2:ℝ)≤Real.log n :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hnorm : Real.log ((s:ℝ)+n)/Real.log n≤x/2500 := by
    apply (div_le_iff₀ hu).mpr
    dsimp [T] at hsum
    nlinarith
  have hA : 0≤Real.log ((s:ℝ)+n)/Real.log n :=
    div_nonneg (Real.log_nonneg (by linarith)) hu.le
  have hsq := pow_le_pow_left₀ hA hnorm 2
  have hx2500 : (x/2500)^2=(n:ℝ)/6250000 := by
    rw [div_pow,hx2]
    norm_num
  rw [hx2500] at hsq
  nlinarith

/-- In particular, `s ≤ exp (sqrt n · log n / 5000)` gives unconditional
irreducibility once the degree exceeds one absolute threshold. -/
theorem exists_square_root_parameter_irreducible :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Real.log (s:ℝ)≤Real.sqrt n*Real.log n/5000 →
      Irreducible (H n (s:ℚ)) := by
  obtain ⟨N,hN⟩ := exists_square_root_height_irreducible
  refine ⟨max N (10000^2),?_⟩
  intro n s hn hs hh
  exact hN n s ((le_max_left ..).trans hn) hs
    (square_root_cutoff_of_parameter_height ((le_max_right ..).trans hn) hs hh)

end Laguerre
