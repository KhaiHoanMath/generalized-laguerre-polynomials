import Laguerre
import BakerWustholz.BenchmarkContract

/-!
# Public theorem contracts

These examples check the intended mathematical types independently of the
axiom traversal. Historical conditional interfaces are retained below;
the final contracts check the unrestricted arithmetic and measure
statements with no additional mathematical hypothesis.
-/

open Laguerre Polynomial Set Filter MeasureTheory
open scoped Topology ContDiff
attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

example (hMat : MatveevRationalEstimate)
    (hSL : SimultaneousRationalLogarithmLowerBound) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  uniform_from_two_logarithmic_estimates hMat hSL

example : HermiteOddJetSurjectivity := hermiteOddJetSurjectivity

example : CoarseIntegralHermiteJetInterpolation := coarseIntegralHermiteJetInterpolation

example : ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
    Real.log (s : ℝ)≤(Real.log n)^6 →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_polylog_parameter_arithmetic

example : ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
    (s : ℝ)≤(n : ℝ)^(Real.log (Real.log n)/14) →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_superpolynomial_parameter_arithmetic

example : ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
    Real.log (s : ℝ)<(n : ℝ)^(1/8 : ℝ) →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_subexponential_parameter_arithmetic

example : ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
    Real.log ((s : ℝ)+n)/Real.log n ≤ ((n : ℝ)/4800)^(1/4 : ℝ) →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_quarter_root_height_arithmetic

example : ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
    Real.log (s : ℝ) ≤ (n : ℝ)^(1/4 : ℝ)*Real.log n/16 →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_quarter_parameter_arithmetic

example {C : ℕ} (hC : 0 < C) (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Irreducible (H n (s : ℚ)) →
      MulAction.IsPreprimitive (H n (s : ℚ)).Gal ((H n (s : ℚ)).rootSet ℂ) →
      ContainsAlternating (H n (s : ℚ)) :=
  exists_primitive_containsAlternating_of_eight hC hEight

example (hMat : MatveevRationalEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → Odd n → 0<s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  odd_degree_uniform_from_matveev hMat

example {n : ℕ} (hn : 2≤n) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0<s → (H n (s : ℂ)).IsRoot (f s)) :
    ∃ w : ℂ, ∃ μ : Measure (Icc (0 : ℝ) ((n : ℝ)-1)),
      aeval w (Hermite.hermite n)=0 ∧ w.re=0 ∧
      aeval |w.im| (Polynomial.hermite n)=0 ∧
      Tendsto (fun s : ℝ => (f s+(s : ℂ))/(Real.sqrt s : ℂ)) atTop (𝓝 w) ∧
      (fun s : ℝ => f s+(s : ℂ)-w*(Real.sqrt s : ℂ))
        =O[atTop] (fun _ => (1 : ℂ)) ∧
      IsFiniteMeasure μ ∧ μ ≪ volume ∧
      μ {t | (t : ℝ)=0}=0 ∧
      μ univ=ENNReal.ofReal (((n : ℝ)-1)/3+w.im^2/6) ∧
      (∀ s : ℝ, 0<s → ‖f s‖=s+bernsteinExcess μ s) ∧
      (∀ ν : Measure (Icc (0 : ℝ) ((n : ℝ)-1)), IsFiniteMeasure ν →
        (∀ s : ℝ, 0<s → ‖f s‖=s+bernsteinExcess ν s) → ν=μ) ∧
      ContDiffOn ℝ ∞ (fun s : ℝ => ‖f s‖-s) (Ioi 0) ∧
      (∀ s : ℝ, 0<s → ∀ r : ℕ,
        0<(-1 : ℝ)^r*iteratedDeriv (r+1) (fun s : ℝ => ‖f s‖-s) s) ∧
      StrictMonoOn (fun s : ℝ => ‖f s‖-s) (Ioi 0) ∧
      StrictConcaveOn ℝ (Ioi 0) (fun s : ℝ => ‖f s‖-s) :=
  root_modulus_theorem hn hf hr

example {n : ℕ} (hn : 2≤n) {f g q : ℂ → ℂ} {θ : ℝ}
    (hf : AnalyticOnNhd ℂ f Complex.slitPlane)
    (hg : AnalyticOnNhd ℂ g Complex.slitPlane)
    (hq : AnalyticOnNhd ℂ q Complex.slitPlane)
    (hr : ∀ s ∈ Complex.slitPlane, (H n s).IsRoot (f s) ∧
      (H n s).IsRoot (g s) ∧ q s≠0 ∧ (q s)^2=f s*g s)
    (hreal : ∀ x : ℝ, 0<x → q x=(‖f x‖ : ℂ))
    (hlim : Tendsto (fun s => q s-s) (cocompact ℂ ⊓ 𝓟 Complex.slitPlane)
      (𝓝 (θ : ℂ))) :
    IsFiniteMeasure (rootBoundaryCandidateMeasure n q) ∧
      rootBoundaryCandidateMeasure n q univ = ENNReal.ofReal θ ∧
      ∀ s : ℝ, 0<s → (q s).re-s=bernsteinExcess (rootBoundaryCandidateMeasure n q) s :=
  actualRootModulus_candidate_spec hn hf hg hq hr hreal hlim

#check Laguerre.padeTable_uniform_from_two_logarithmic_estimates
#check Laguerre.exists_exact_reducible_pairs_of_matveev
#print axioms Laguerre.uniform_from_two_logarithmic_estimates
#print axioms Laguerre.root_modulus_theorem
#print axioms Laguerre.hermiteOddJetSurjectivity
#print axioms Laguerre.exists_polylog_parameter_arithmetic

#print axioms Laguerre.exists_subexponential_parameter_arithmetic
#print axioms Laguerre.odd_degree_uniform_from_matveev
#print axioms Laguerre.actualRootModulus_bernsteinMeasure_eq_candidate
#print axioms Laguerre.actualRootModulus_candidate_spec

example {n : ℕ} (hn : 2≤n) (B : OrderedRootLogFamily n) (i : Fin n) :
    ∃ w : ℂ,
      IsFiniteMeasure (rootBoundaryCandidateMeasure n (B.modulus i)) ∧
      rootBoundaryCandidateMeasure n (B.modulus i) ≪ volume ∧
      rootBoundaryCandidateMeasure n (B.modulus i) univ=
        ENNReal.ofReal (((n:ℝ)-1)/3+w.im^2/6) ∧
      (Measure.map (fun t : Icc (0:ℝ) ((n:ℝ)-1) => (t:ℝ))
        (rootBoundaryCandidateMeasure n (B.modulus i))).support=
          Icc 0 (OrderedRootLogFamily.supportLength i:ℝ) ∧
      (∀ s : ℝ, 0<s → ‖B.root i s‖=s+
        bernsteinExcess (rootBoundaryCandidateMeasure n (B.modulus i)) s) ∧
      (∀ s : ℝ, 0<s →
        (((n:ℝ)-1)/3+w.im^2/6)*s/(s+(OrderedRootLogFamily.supportLength i:ℝ)) <
            ‖B.root i s‖-s ∧
        ‖B.root i s‖-s < ((n:ℝ)-1)/3+w.im^2/6) := by
  obtain ⟨w,_,_,_,_,_,hfinite,hac,hmass,hsupport,hrep,hbounds,_⟩ :=
    B.sharp_root_modulus_theorem hn i
  exact ⟨w,hfinite,hac,hmass,hsupport,hrep,hbounds⟩

example {n : ℕ} (hn : 2≤n) (B : OrderedRootLogFamily n) (i : Fin n) :
    Tendsto (fun s : ℝ => (B.log i s).im) (𝓝[>] (0:ℝ))
      (𝓝 ((2*(i.val:ℝ)+1)*Real.pi/(n:ℝ))) :=
  B.tendsto_log_im_at_origin hn i

example {n : ℕ} (hn : 2≤n) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0))
    (hr : ∀ s : ℝ, 0<s → (H n (s:ℂ)).IsRoot (f s)) :
    ∃ B : OrderedRootLogFamily n, ∃ i : Fin n,
      ∀ s : ℝ, 0<s → f s=B.root i s :=
  exists_ordered_root_branch_eq hn hf hr

#print axioms Laguerre.OrderedRootLogFamily.sharp_root_modulus_theorem
#print axioms Laguerre.OrderedRootLogFamily.candidate_map_support
#print axioms Laguerre.OrderedRootLogFamily.tendsto_log_im_at_origin
#print axioms Laguerre.exists_ordered_root_branch_eq

#check Laguerre.padeTable_quarter_parameter_arithmetic
#print axioms Laguerre.exists_quarter_root_height_arithmetic
#print axioms Laguerre.exists_quarter_parameter_arithmetic
#print axioms Laguerre.padeTable_quarter_parameter_arithmetic
#print axioms Laguerre.exists_many_blocks_height_of_eight
#print axioms Laguerre.exists_primitive_containsAlternating_of_eight

#check Laguerre.Adelic.node_factor_occupation_lower
#check Laguerre.Adelic.initial_node_factorial_valuation_dvd
#print axioms Laguerre.Adelic.initial_node_valuation_dvd_of_coprime

#check Laguerre.coeff_factorization_at_high_node

example {C : ℕ} (hC : 0 < C) (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N≤n → 0<s →
      Irreducible (H n (s : ℚ)) → Real.log (s : ℝ) ≤ (n : ℝ)*Real.sqrt n →
      ContainsAlternating (H n (s : ℚ)) :=
  exists_containsAlternating_of_log_le_degree_sqrt_of_eight hC hEight

#print axioms Laguerre.exists_no_real_quadratic_block_of_eight
#print axioms Laguerre.exists_containsAlternating_of_log_le_degree_sqrt_of_eight

-- The new local occupation formula concerns an actual polynomial factor.
#check Laguerre.factor_high_node_corrected_occupation
#print axioms Laguerre.factor_high_node_corrected_occupation
#print axioms Laguerre.factor_high_node_factorial_valuation_dvd

-- The rank is that of the chosen basis of all original logarithmic bases.
#check Laguerre.WeightedNearbyPowerData.exists_simultaneousData_rank_nine
#print axioms Laguerre.WeightedNearbyPowerData.exists_simultaneousData_rank_nine
#print axioms Laguerre.square_eight_integer_logarithm_estimate
#print axioms Laguerre.weightedNearbyPowerEstimate_of_nonsquare

example {C : ℕ} (hC : 0 < C) (hEight : FixedEightRationalLogarithmEstimate C) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      1000 * (n : ℝ)^6 * Real.log n ≤ Real.log s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_high_parameter_arithmetic_of_eight hC hEight

example (hPrime : MatveevPrimeEstimate) {C : ℕ} (hC : 0 < C)
    (hEight : FixedEightRationalLogarithmEstimate C) {K : ℝ}
    (hSL : NonsquareEightIntegerLogarithmEstimate K) :
    ∃ N : ℕ, UniformFrom N :=
  uniform_from_prime_eight_and_nonsquare hPrime hC hEight hSL

#print axioms Laguerre.irreducible_of_log_parameter_ge_cap
#print axioms Laguerre.exists_middle_parameter_arithmetic_of_eight
#print axioms Laguerre.exists_high_parameter_arithmetic_of_eight
#print axioms Laguerre.uniform_from_prime_eight_and_nonsquare

#check Laguerre.factor_high_power_node_occupation_of_degree_gap
#print axioms Laguerre.factor_high_power_node_occupation_of_degree_gap
#print axioms Laguerre.factor_high_power_node_valuation_lower

-- The expected universal proposition is defined without the candidate import.
example : BWBenchmarkSpecification.Statement :=
  BWBenchmarkContract.exact_universal_contract

example : FixedEightRationalLogarithmEstimate (2^128) :=
  fixedEightRationalLogarithmEstimate_proved

-- These consequences take no logarithmic-form estimate as a premise.
example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    2 * (n : ℝ) * Real.log n ≤ Real.log s →
    Real.log s ≤ (n : ℝ)^2 / (128000 * (2 : ℝ)^128 * (Real.log n)^7) →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_near_quadratic_parameter_arithmetic

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    2 * (n : ℝ) * Real.log n ≤ Real.log s →
    Real.log s ≤ (n : ℝ) * Real.sqrt n →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_middle_parameter_arithmetic

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    1000 * (n : ℝ)^6 * Real.log n ≤ Real.log s →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_high_parameter_arithmetic

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
    Irreducible (H n (s : ℚ)) → ContainsAlternating (H n (s : ℚ)) :=
  exists_odd_degree_containsAlternating

example (hPrime : MatveevPrimeEstimate) {K : ℝ}
    (hSL : NonsquareEightIntegerLogarithmEstimate K) :
    ∃ N : ℕ, UniformFrom N :=
  uniform_from_prime_and_nonsquare hPrime hSL

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    ¬(Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ))) →
    (((n : ℝ)^(1/(4 : ℝ)) * Real.log n / 16 < Real.log s ∧
        Real.log s < 2 * (n : ℝ) * Real.log n) ∧
      ¬Irreducible (H n (s : ℚ))) ∨
    (Irreducible (H n (s : ℚ)) ∧
      ∃ B : RootBlock (H n (s : ℚ)), B.count = 2 ∧ ¬B.HasRealEmbedding ∧
        (n : ℝ)^2 / (128000 * (2 : ℝ)^128 * (Real.log n)^7) < Real.log s ∧
        Real.log s < 1000 * (n : ℝ)^6 * Real.log n) :=
  exists_arithmetic_counterexample_windows

#print axioms BWBenchmarkContract.exact_universal_contract
#print axioms Laguerre.fixedEightRationalLogarithmEstimate_proved
#print axioms Laguerre.exists_near_quadratic_parameter_arithmetic
#print axioms Laguerre.exists_middle_parameter_arithmetic
#print axioms Laguerre.exists_high_parameter_arithmetic
#print axioms Laguerre.exists_arithmetic_counterexample_windows
#print axioms Laguerre.uniform_from_prime_and_nonsquare
#print axioms Laguerre.odd_degree_uniform_from_prime
#print axioms Laguerre.padeTable_uniform_from_prime_and_nonsquare
#print axioms Laguerre.exists_one_node_bad_residues

-- This historical conditional interface accepts integral coefficient matrices.
-- Expanding UniformFrom checks the degree/parameter quantifiers separately.
example (hPrime : MatveevPrimeEstimate) {K : ℝ}
    (hSL : IntegralNonsquareEightLogarithmEstimate K) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  uniform_from_prime_and_integral hPrime hSL

example (hPrime : MatveevPrimeEstimate) {K : ℝ}
    (hSL : IntegralNonsquareEightLogarithmEstimate K) :
    ∃ N : ℕ,
      (∀ a b : ℕ, N ≤ a → Irreducible (padeNumerator a b) ∧
        ContainsAlternating (padeNumerator a b)) ∧
      (∀ a b : ℕ, N ≤ b → Irreducible (padeDenominator a b) ∧
        ContainsAlternating (padeDenominator a b)) :=
  padeTable_uniform_from_prime_and_integral hPrime hSL

-- The prime-rank restriction has one absolute threshold and no analytic input.
example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    ¬Irreducible (H n (s : ℚ)) →
    ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧
      UniqueFactorizationMonoid.radical ((s+i)*(s+j)) < n^6 ∧
      (let r := ((s+i)*(s+j)).primeFactors.card
       Real.log n < 4096*((r : ℝ)+2)*Real.log ((r : ℝ)+2)) :=
  exists_reducible_four_fiber_growing_rank

-- The factor is an actual proper monic divisor; subtraction is in ℝ.
example {n s a b : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s : ℚ))
    (hd : 0 < f.natDegree) (hdn : f.natDegree < n)
    (hb : 2 ≤ b) (hab : a.Coprime b)
    (hdensity : (f.natDegree : ℝ)/n = (a : ℝ)/b) :
    (n : ℝ) < 1200*(a : ℝ)*((b : ℝ)-(a : ℝ))*
      (Real.log ((s : ℝ)+n)/Real.log n)^2 :=
  factor_rational_density_bound hn hs hu hbig hf hdiv hd hdn hb hab hdensity

example {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s : ℚ))
    (hd : 0 < f.natDegree) (hdn : f.natDegree < n) :
    (f.natDegree.gcd n : ℝ)^2 < 300*(n : ℝ)*
      (Real.log ((s : ℝ)+n)/Real.log n)^2 :=
  factor_degree_gcd_bound hn hs hu hbig hf hdiv hd hdn

example {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hu : 10000 ≤ Real.log (n : ℝ))
    (hbig : (n : ℝ)^(5/2 : ℝ) ≤ s)
    (hheight : 1200*(Real.log ((s : ℝ)+n)/Real.log n)^2 ≤ n)
    {f : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ H n (s : ℚ)) :
    2*f.natDegree ≠ n :=
  no_half_degree_factor_of_height hn hs hu hbig hheight hf hdiv

#check Laguerre.exists_nonsquareEight_iff_integral
#check Laguerre.WeightedNearbyPowerData.exists_simultaneousData_common_denominator
#print axioms Laguerre.uniform_from_prime_and_integral
#print axioms Laguerre.padeTable_uniform_from_prime_and_integral
#print axioms Laguerre.exists_reducible_four_fiber_growing_rank
#print axioms Laguerre.factor_rational_density_bound
#print axioms Laguerre.factor_degree_gcd_bound
#print axioms Laguerre.no_half_degree_factor_of_height
#print axioms Laguerre.exists_nonsquareEight_iff_integral
#print axioms Laguerre.weightedNearbyPowerEstimate_of_integral

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    ¬Irreducible (H n (s : ℚ)) →
    ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧
      UniqueFactorizationMonoid.radical ((s+i)*(s+j)) < n^6 ∧
      (((s+i)*(s+j)).primeFactors.filter (n ≤ ·)).card ≤ 5 ∧
      (let q := (((s+i)*(s+j)).primeFactors.filter (· < n)).card
       Real.log n < 4096*((q : ℝ)+7)*Real.log ((q : ℝ)+7)) :=
  exists_reducible_four_fiber_small_prime_rank

example {n s : ℕ} (hs : 0 < s) (hn : n % 4 = 2 ∨ n % 4 = 3)
    (ha : ContainsAlternating (H n (s : ℚ))) :
    (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  galois_image_eq_top_of_mod_four hs hn ha

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    (n % 4 = 2 ∨ n % 4 = 3) →
    Real.log (s : ℝ) ≤ (n : ℝ)^(1/4 : ℝ)*Real.log n/16 →
    Irreducible (H n (s : ℚ)) ∧
      (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  exists_quarter_parameter_symmetric

#print axioms Laguerre.exists_reducible_four_fiber_small_prime_rank
#print axioms Laguerre.galois_image_eq_top_of_mod_four

example (hPrime : MatveevPrimeEstimate) {K : ℝ}
    (hSL : IntegralNonsquareEightLogarithmEstimate K) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      (n % 4 = 2 ∨ n % 4 = 3) →
      Irreducible (H n (s : ℚ)) ∧
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  uniform_symmetric_from_prime_and_integral hPrime hSL

example (hPrime : MatveevPrimeEstimate) :
    ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → n % 4 = 3 →
      Irreducible (H n (s : ℚ)) ∧
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  uniform_symmetric_three_mod_four_from_prime hPrime

#print axioms Laguerre.uniform_symmetric_from_prime_and_integral
#print axioms Laguerre.uniform_symmetric_three_mod_four_from_prime
#print axioms Laguerre.exists_quarter_parameter_symmetric

-- Literal independence in a quotient by the actual cofactor/prime span.
-- No logarithmic estimate is supplied as an argument of this contract.
example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    (n : ℝ) ≤ Real.log s → Real.log s ≤ (n : ℝ)^7 →
    ∀ W : WeightedNearbyPowerData n s (1000*(Real.log n)^2),
      LinearIndependent ℚ (fun i : Fin 9 =>
        (Submodule.span ℚ (Set.range (fun a : W.SmallLogIndex =>
          Real.log (W.smallLogBase a)))).mkQ
            (Real.log (((Fin.cons (W.node 0) W.root : Fin 9 → ℕ) i : ℕ) : ℝ))) :=
  exists_nearby_large_log_quotient_independent

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    ∀ _hf : Irreducible (H n (s : ℚ)), ∀ B : RootBlock (H n (s : ℚ)),
      B.count = 2 ∧ ¬B.HasRealEmbedding ∧
      bakerWustholzLogCutoff n < Real.log s ∧
      Real.log s < 1000*(n : ℝ)^6*Real.log n ∧
      ∃ W : NearbyBlockWitness n s,
        LinearIndependent ℚ (fun i : Fin 9 =>
          W.weightedPowerData.smallLogSpan.mkQ
            (Real.log (W.weightedPowerData.largeLogBase i))) :=
  exists_imaginary_two_block_quotient_obstruction

#check Laguerre.exists_arithmetic_counterexample_rank_obstructions
#print axioms Laguerre.exists_nearby_large_log_quotient_independent
#print axioms Laguerre.exists_imaginary_two_block_quotient_obstruction
#print axioms Laguerre.exists_arithmetic_counterexample_rank_obstructions

-- Uniformity in a growing Appell scale, with the actual finite exceptional
-- scale set and every rational trace/degree parameter explicitly quantified.
example : ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
    2 ≤ c → c ∉ Appell.exceptionalScales → (c : ℝ) ≤ (n : ℝ)^η →
    ∀ z d : ℚ, 0 < d → d < n →
      ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧
        Appell.fiberValue n c z d i ≠ 0 ∧ Appell.fiberValue n c z d j ≠ 0 :=
  Appell.eventually_four_fibers_growing_scale

#print axioms Laguerre.exists_uniform_small_scale_nonvanishing
#print axioms Laguerre.Appell.eventually_obstructions_growing_scale
#print axioms Laguerre.Appell.eventually_four_fibers_growing_scale

-- General determinant arithmetic, followed by the actual no-premise
-- reciprocal degree bounds for the Appell obstruction.
example {R : Type*} [CommRing R] (N : R) (m k : ℕ) :
    ((Appell.residualFamily (Polynomial.C N) m Polynomial.X).coeff k).natDegree
      ≤ 2*m-k :=
  Appell.residual_coefficient_parameter_degree N m k

example {R : Type*} [CommRing R] (f g : R[X][X])
    (hf : ∀ i, (f.coeff i).natDegree ≤ 14)
    (hg : ∀ i, (g.coeff i).natDegree ≤ 62) :
    (f.resultant g 14 62).natDegree ≤ 1736 :=
  Appell.natDegree_resultant_le_1736 f g hf hg

#print axioms Laguerre.Appell.residual_coefficient_parameter_degree
#print axioms Laguerre.Appell.natDegree_resultant_le_parameter_bound

example {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (N : R) (k l : ℕ) :
    (Appell.obstruction (Polynomial.C N) Polynomial.X k l).natDegree ≤ 1736 :=
  Appell.obstruction_parameter_degree N k l

example (k l i : ℕ) :
    ((Appell.obstruction (Polynomial.X : ℤ[X][X])
      (Polynomial.C (Polynomial.X : ℤ[X])) k l).coeff i).natDegree ≤ 1736 :=
  Appell.obstruction_bivariate_coefficient_degree k l i

example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℤ,
    2 ≤ c → c ∉ Appell.exceptionalScales → (c : ℝ) ≤ (n : ℝ)^(1/3472 : ℝ) →
    ∀ z d : ℚ, 0 < d → d < n →
      ∃ i j : ℕ, i < j ∧ j ≤ 3 ∧
        Appell.fiberValue n c z d i ≠ 0 ∧ Appell.fiberValue n c z d j ≠ 0 :=
  Appell.eventually_four_fibers_explicit_scale

#print axioms Laguerre.Appell.traceAtScale_reciprocity
#print axioms Laguerre.Appell.traceAtScale_coefficient_parameter_degree
#print axioms Laguerre.Appell.obstruction_parameter_degree
#print axioms Laguerre.Appell.obstruction_bivariate_coefficient_degree
#print axioms Laguerre.Appell.eventually_obstructions_explicit_scale
#print axioms Laguerre.Appell.eventually_four_fibers_explicit_scale

-- Fixed-rank arithmetic is unconditional; its threshold may depend on R.
example (R : ℕ) : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → Odd n → 0 < s →
    (∀ i j : ℕ, i < j → j ≤ 3 →
      UniqueFactorizationMonoid.radical ((s+i)*(s+j)) < n^6 →
      ((s+i)*(s+j)).primeFactors.card ≤ R) →
    Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_odd_arithmetic_of_bounded_four_fiber_rank R

example (R : ℕ) : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → n % 4 = 3 → 0 < s →
    (∀ i j : ℕ, i < j → j ≤ 3 →
      UniqueFactorizationMonoid.radical ((s+i)*(s+j)) < n^6 →
      ((s+i)*(s+j)).primeFactors.card ≤ R) →
    Irreducible (H n (s : ℚ)) ∧
      (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  exists_symmetric_three_mod_four_of_bounded_four_fiber_rank R

#print axioms Laguerre.exists_odd_arithmetic_of_bounded_four_fiber_rank
#print axioms Laguerre.exists_symmetric_three_mod_four_of_bounded_four_fiber_rank

-- The simultaneous input is now a proved theorem. Its literal type retains
-- integer coefficients, independent rows and bases, and the eighth-root
-- height product. The fixed logarithmic exponent is 132.
example : ∃ C : ℝ, 0 < C ∧
    ∀ r : ℕ, 9 ≤ r → r ≤ 33 →
      ∀ a : Fin r → ℕ, (∀ j, 0 < a j) →
        LinearIndependent ℚ (fun j => Real.log (a j : ℝ)) →
      ∀ b : Fin 8 → Fin r → ℤ,
        LinearIndependent ℚ (fun i j => (b i j : ℚ)) →
      ∀ A : Fin r → ℝ, ∀ B : ℝ,
        (∀ j, 2 ≤ A j) → 4 ≤ B →
        (∀ j, Real.log (a j : ℝ) ≤ A j) →
        (∀ i j, |(b i j : ℝ)| ≤ B) →
        ∃ i : Fin 8,
          Real.exp (-(C*(∏ j,A j)^(1/(8 : ℝ))*
            (Real.log (B*∏ j,A j))^132)) <
            |∑ j,(b i j : ℝ)*Real.log (a j : ℝ)| :=
  Multiform.exists_weak_integral_eight_logarithm_estimate

example {r t : ℕ} (ht : 1 ≤ t) (htr : t ≤ r) :
    ∃ C : ℝ, 0 < C ∧ Multiform.RationalMultiformEstimate r t C (4*r) :=
  Multiform.exists_rational_multiform_estimate ht htr

-- Actual root-action containment for every irreducible positive integral
-- specialization, with one degree threshold independent of its parameter.
example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    Irreducible (H n (s : ℚ)) →
      alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range :=
  exists_containsAlternating_of_irreducible

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    (n % 4 = 2 ∨ n % 4 = 3) → Irreducible (H n (s : ℚ)) →
      (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  exists_symmetric_of_irreducible

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    2*(n : ℝ)*Real.log n ≤ Real.log s →
      Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ)) :=
  exists_arithmetic_of_log_ge_twice_degree

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    ¬(Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ))) →
      ¬Irreducible (H n (s : ℚ)) ∧
        Real.sqrt n*Real.log n/5000 < Real.log s ∧
        Real.log s < 2*(n : ℝ)*Real.log n :=
  exists_arithmetic_counterexample_reducible_window

#print axioms Laguerre.Multiform.rational_rank_reduction
#print axioms Laguerre.Multiform.exists_rational_multiform_estimate
#print axioms Laguerre.Multiform.exists_weak_integral_eight_logarithm_estimate
#print axioms Laguerre.exists_containsAlternating_of_irreducible
#print axioms Laguerre.exists_symmetric_of_irreducible
#print axioms Laguerre.exists_arithmetic_of_log_ge_twice_degree
#print axioms Laguerre.exists_arithmetic_counterexample_reducible_window

-- A genuinely varying-rank scalar estimate: the constant precedes every
-- prime set, coefficient family and height bound in the quantifier order.
example : ∃ C : ℝ, 2 ≤ C ∧
    ∀ P : Finset ℕ, ∀ b : ℕ → ℤ, ∀ B : ℝ,
      (∀ p ∈ P, p.Prime) → 1 ≤ B → (∀ p ∈ P, |(b p : ℝ)| ≤ B) →
      (∑ p ∈ P, (b p : ℝ)*Real.log p) ≠ 0 →
      -(C^P.card*(∏ p ∈ P, Real.log p)*
        (1+Real.log B+∑ p ∈ P, Real.log p)^4) <
        Real.log |∑ p ∈ P, (b p : ℝ)*Real.log p| :=
  ⟨Slab.scalarEstimateConstant,Slab.scalarEstimateConstant_ge_two,
    Slab.exponential_prime_logarithm_estimate_proved⟩

-- Theorem 1.1's existential arithmetic conclusion, with the actual root
-- action and no imported analytic proposition left as a parameter.
example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    Irreducible (H n (s : ℚ)) ∧
      alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range :=
  theorem_one_one_explicit

example : ∃ N : ℕ,
    (∀ a b : ℕ, N ≤ a → Irreducible (padeNumerator a b) ∧
      ContainsAlternating (padeNumerator a b)) ∧
    (∀ a b : ℕ, N ≤ b → Irreducible (padeDenominator a b) ∧
      ContainsAlternating (padeDenominator a b)) :=
  padeTable_uniform_proved

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s → (n % 4 = 2 ∨ n % 4 = 3) →
    Irreducible (H n (s : ℚ)) ∧
      (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  uniform_symmetric_mod_four

example : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
    ¬Irreducible (H p.1 (p.2 : ℚ))}.Finite := reducible_pairs_finite

example : ∃ N : ℕ, ∀ n s : ℕ, (n,s) ∈ reduciblePairsBelow N ↔
    0 < n ∧ 0 < s ∧ ¬Irreducible (H n (s : ℚ)) := exists_exact_reducible_pairs

#print axioms Laguerre.Slab.scalar_descent_cycle
#print axioms Laguerre.Slab.prime_scalar_logarithm_bound_rank_ge_two
#print axioms Laguerre.Slab.exponential_prime_logarithm_estimate_proved
#print axioms Laguerre.theorem_one_one
#print axioms Laguerre.theorem_one_one_explicit
#print axioms Laguerre.uniform_irreducibility
#print axioms Laguerre.padeTable_uniform_proved
#print axioms Laguerre.uniform_symmetric_mod_four
#print axioms Laguerre.reducible_pairs_finite
#print axioms Laguerre.exists_exact_reducible_pairs


-- Explicit natural constants and numerical component cutoffs.
-- These contracts do not assert an extracted cutoff for the whole theorem.
section ExplicitQuantitativeContracts
open Real Finset UniqueFactorizationMonoid Laguerre.EffectiveCutoff

example : ExponentialPrimeLogarithmEstimate
    ((2^65 * 50000^4 : ℕ) : ℝ) 4 :=
  Slab.exponential_prime_logarithm_estimate_nat

example (K m d n : ℕ) (hd : 0<d)
    (hn : 3^(K*(m+1).factorial*d^(m+1)+1)≤n) :
    (K : ℝ)*(Real.log n)^m < (n : ℝ)^(1/(d : ℝ)) :=
  constant_log_pow_lt_rpow_of_threshold K m d n hd hn

example {r : ℝ} (hr : 1000≤r) :
    (463/10000 : ℝ)*Real.exp (-(4/15)*r) +
      (8+(3/4)*r)*Real.exp (-(3/8)*r) + Real.exp (-r^2) ≤ 1/r^12 :=
  ExplicitPNTDecay.exponential_budget hr

example {C d : ℕ} (hC : 1≤C) (hd : 0<d) (m : ℕ) :
    (∏ p ∈ m.primeFactors,(C : ℝ)*log p) ≤
      (((C*((2*d*C)^(2*d)))^((2*d*C)^(2*d)) : ℕ) : ℝ)*
        ((radical m : ℕ) : ℝ)^(1/(d : ℝ)) :=
  constant_prime_log_product_bound_explicit hC hd m


example :
    ∀ r : ℕ, r ≤ 33 → ∀ t : ℕ, 1 ≤ t → t ≤ r →
      ∀ S : Laguerre.Multiform.RationalLogSystem r t,
        ∃ i : Fin t,
          Real.exp (-((Laguerre.Multiform.Explicit.weakEightCoefficient : ℝ) *
            S.geometricHeight * S.logParameter ^ 132)) < |S.form i| := by
  intro r hr t ht htr
  exact Laguerre.Multiform.Explicit.rational_multiform_estimate_up_to hr ht htr


example {C E n s : ℕ} (hC : 0 < C)
    (hSL : Laguerre.WeakIntegralEightLogarithmEstimate (C : ℝ) E)
    (hn : max (3 ^ 11)
      (max (Laguerre.EffectiveCutoff.logPowerThreshold 1 6 1)
        (Laguerre.EffectiveCutoff.logPowerThreshold
          (512 * (C + 1) ^ 8 * 16 ^ 8 * 2000 ^ ((E + 1) * 8) *
            1000 ^ 8 * 8 ^ ((E + 1) * 8)) (32 + (E + 1) * 8) 1)) ≤ n)
    (hs : 0 < s) (hlo : (n : ℝ) ≤ Real.log s) (hhi : Real.log s ≤ (n : ℝ) ^ 7) :
    ¬Nonempty (Laguerre.WeightedNearbyPowerData n s (1000 * (Real.log n) ^ 2)) := by
  rintro ⟨W⟩
  exact Laguerre.no_weighted_nearby_of_weak_nat hC hSL hn hs hlo hhi W

example {n s : ℕ}
    (hn : Laguerre.EffectiveCutoff.weakNearbyWindowThreshold
      Laguerre.Multiform.Explicit.weakEightCoefficient 132 ≤ n)
    (hs : 0 < s) (hlo : (n : ℝ) ≤ Real.log s) (hhi : Real.log s ≤ (n : ℝ) ^ 7) :
    ¬Nonempty (Laguerre.WeightedNearbyPowerData n s (1000 * (Real.log n) ^ 2)) := by
  rintro ⟨W⟩
  exact Laguerre.no_weighted_nearby_of_weak_nat
    Laguerre.Multiform.Explicit.weakEightCoefficient_pos
    Laguerre.Multiform.Explicit.weak_integral_eight_explicit hn hs hlo hhi W

example : ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    Irreducible (Laguerre.H n (s : ℚ)) →
      Laguerre.ContainsAlternating (Laguerre.H n (s : ℚ)) :=
  Laguerre.exists_containsAlternating_of_weak_nat
    Laguerre.Multiform.Explicit.weakEightCoefficient_pos
    Laguerre.Multiform.Explicit.weak_integral_eight_explicit


#print axioms Laguerre.Slab.exponential_prime_logarithm_estimate_nat
#print axioms Laguerre.Multiform.Explicit.multiformCoefficientNat
#print axioms Laguerre.Multiform.Explicit.weak_integral_eight_explicit
#print axioms Laguerre.EffectiveCutoff.constant_log_pow_lt_rpow_of_threshold
#print axioms Laguerre.EffectiveCutoff.weakNearbyWindowThreshold_bounds
#print axioms Laguerre.EffectiveCutoff.bakerWustholzWindowThreshold_bounds
#print axioms Laguerre.no_weighted_nearby_of_weak_nat
#print axioms Laguerre.exists_containsAlternating_of_weak_nat
#print axioms Laguerre.EffectiveCutoff.constant_prime_log_product_bound_explicit
#print axioms Laguerre.EffectiveCutoff.prime_logarithmic_budget_explicit
#print axioms Laguerre.EffectiveCutoff.nearby_height_explicit
#print axioms Laguerre.EffectiveCutoff.rational_large_parameter_explicit
#print axioms Laguerre.EffectiveCutoff.integral_large_parameter_explicit
#print axioms Laguerre.EffectiveCutoff.uniform_irreducible_with_explicit_large_cutoff
#print axioms Laguerre.ExplicitPNTDecay.exponential_budget

end ExplicitQuantitativeContracts

section EffectiveTheoremOneOneContracts
open scoped BigOperators

-- The analytic divisor is the actual set of nontrivial zeta zeros, with
-- its original multiplicities. These contracts introduce no zero-data premise.
example (ρ : RiemannGaussian.NontrivialZetaZero) : 3 < ρ.1.im^2 :=
  RiemannGaussian.CoarsePNT.ZeroGap.nontrivialZetaZero_im_sq_gt_three ρ

example :
    (∑' ρ : RiemannGaussian.NontrivialZetaZero,
      (RiemannGaussian.analyticZetaZeroMultiplicity ρ : ℝ) / ‖(ρ.1 : ℂ)‖^2) <
        (1/16 : ℝ) :=
  RiemannGaussian.CoarsePNT.ZeroMass.norm_square_mass_lt

example (ρ : RiemannGaussian.NontrivialZetaZero) :
    ρ.1.re ≤ 1 - 1/(24*Real.log (|ρ.1.im|+22)) := by
  simpa only [RiemannGaussian.CoarsePNT.HalfLogStrip.zeroMargin,
    RiemannGaussian.localZetaLogHeight, abs_of_nonneg (abs_nonneg ρ.1.im)] using
    RiemannGaussian.CoarsePNT.HalfLogError.re_le_cutoff_edge
      (T := |ρ.1.im|) (abs_nonneg _) ρ le_rfl

example {t : ℝ} (ht : 0 ≤ t) :
    (RiemannGaussian.RosserSchoenfeldPrimePrimitive.value t : ℂ) =
      RiemannGaussian.CoarsePNT.ExplicitFormula.spectral t :=
  RiemannGaussian.CoarsePNT.ExplicitFormula.prime_eq_spectral ht

example {x : ℝ} (hx : 1 ≤ x) :
    ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n*Real.log (x/n) : ℝ) : ℂ) =
      ((x-1-Real.log (2*Real.pi)*Real.log x : ℝ) : ℂ) -
        RiemannGaussian.CoarsePNT.ZeroPrimitive.value (Real.log x) +
        RiemannGaussian.CoarsePNT.TrivialPrimitive.value (Real.log x) :=
  RiemannGaussian.CoarsePNT.ExplicitFormula.finite_prime_explicitFormula hx

example {r : ℝ} (hr : 1000 ≤ r) :
    (1/16 : ℝ)*Real.exp (-(1/10)*r) +
      (8+(3/4)*r)*Real.exp (-(3/8)*r) + Real.exp (-r^2) ≤ 1/r^12 :=
  CoarsePNTDecay.exponential_budget hr

-- The complete numerical certificate concerns Mathlib's actual theta sum.
-- Its only hypothesis is the displayed numerical lower bound on x.
example {x : ℝ} (hx : Real.exp 2000000 ≤ x) :
    |Chebyshev.theta x - x| ≤ 5 * x / (Real.log x)^2 :=
  ExplicitPNT.theta_error hx

-- The formula and its numerical exponent are checked symbolically, so
-- verification never evaluates the enormous power of three itself.
example (T : ℕ) : EffectiveCutoff.smallParameterCutoff T =
    3^(max (T+1) 50000002) := rfl

example (b : ℕ) : b^(max (2000000+1) 50000002) = b^50000002 :=
  congrArg (fun k : ℕ => b^k)
    (show max (2000000+1) 50000002 = 50000002 from max_eq_right (by omega))

-- Expand both the final maximum and the actual Galois root action.
-- There is no unproved analytic proposition or structural premise.
example : ∀ n s : ℕ,
    max (EffectiveCutoff.uniformIrreducibilityCutoff 2000000)
      (max (EffectiveCutoff.primitiveCutoff 2000000)
        (EffectiveCutoff.primitiveAlternatingCutoff 2000000)) ≤ n →
    0 < s →
      Irreducible (H n (s : ℚ)) ∧
        alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
          (Gal.galActionHom (H n (s : ℚ)) ℂ).range :=
  theorem_one_one_effective_explicit

example : ∀ n s : ℕ, theoremOneOneCutoff ≤ n → 0 < s →
    (n % 4 = 2 ∨ n % 4 = 3) →
      Irreducible (H n (s : ℚ)) ∧
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  uniform_symmetric_mod_four_effective

-- Both normalized Padé polynomials use exactly the same computable cutoff.
example :
    (∀ a b : ℕ, theoremOneOneCutoff ≤ a →
      Irreducible (padeNumerator a b) ∧
        alternatingGroup ((padeNumerator a b).rootSet ℂ) ≤
          (Gal.galActionHom (padeNumerator a b) ℂ).range) ∧
    (∀ a b : ℕ, theoremOneOneCutoff ≤ b →
      Irreducible (padeDenominator a b) ∧
        alternatingGroup ((padeDenominator a b).rootSet ℂ) ≤
          (Gal.galActionHom (padeDenominator a b) ℂ).range) :=
  padeTable_uniform_effective

-- The finite reducibility search has an actual specified cutoff.
example (n s : ℕ) : (n, s) ∈ effectiveReduciblePairs ↔
    0 < n ∧ 0 < s ∧ ¬Irreducible (H n (s : ℚ)) :=
  mem_effectiveReduciblePairs n s

#print axioms RiemannGaussian.CoarsePNT.ZeroGap.nontrivialZetaZero_im_sq_gt_three
#print axioms RiemannGaussian.CoarsePNT.ZeroMass.norm_square_mass_lt
#print axioms RiemannGaussian.CoarsePNT.HalfLogStrip.margin_lt_one_sub_re
#print axioms RiemannGaussian.CoarsePNT.ExplicitFormula.prime_eq_spectral
#print axioms RiemannGaussian.CoarsePNT.HalfLogError.norm_prime_sub_main_lt
#print axioms Laguerre.CoarsePNTDecay.exponential_budget
#print axioms Laguerre.ExplicitPNT.smoothed_error
#print axioms Laguerre.ExplicitPNT.psi_error
#print axioms Laguerre.ExplicitPNT.theta_error
#print axioms Laguerre.EffectiveCutoff.uniformFrom_explicit_of_theta
#print axioms Laguerre.theoremOneOneCutoff
#print axioms Laguerre.theorem_one_one_effective
#print axioms Laguerre.theorem_one_one_effective_explicit
#print axioms Laguerre.uniform_irreducibility_effective
#print axioms Laguerre.padeTable_uniform_effective
#print axioms Laguerre.uniform_symmetric_mod_four_effective
#print axioms Laguerre.effectiveReduciblePairs
#print axioms Laguerre.mem_effectiveReduciblePairs

end EffectiveTheoremOneOneContracts

/-! Additional small-degree, finite-group, and trimmed-polynomial contracts. -/

section LowDegreeArithmeticContracts
open Laguerre Polynomial
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

-- Degree zero is excluded from the positive-degree arithmetic theorem:
-- its polynomial is the unit 1, which is not irreducible.
example (s : ℚ) : ¬Irreducible (H 0 s) := by simp

example {n s : ℕ} (hn : 0 < n) (hn4 : n ≤ 4) (hs : 0 < s) :
    Irreducible (H n (s : ℚ)) ∧
      alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range :=
  arithmetic_degree_le_four hn hn4 hs

example {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hbad : ¬Irreducible (H n (s : ℚ)) ∨
      ¬(alternatingGroup ((H n (s : ℚ)).rootSet ℂ) ≤
        (Gal.galActionHom (H n (s : ℚ)) ℂ).range)) :
    5 ≤ n :=
  five_le_degree_of_arithmetic_exception hn hs hbad

example {n s : ℕ} (hn : n = 2 ∨ n = 3) (hs : 0 < s) :
    Irreducible (H n (s : ℚ)) ∧
      (Gal.galActionHom (H n (s : ℚ)) ℂ).range = ⊤ :=
  symmetric_image_degree_two_or_three hn hs

example {s : ℚ} (hs : 0 < s) : Irreducible (H 2 s) :=
  irreducible_H_two hs

example {s : ℕ} (hs : 0 < s) :
    (Gal.galActionHom (H 4 (s : ℚ)) ℂ).range =
        alternatingGroup ((H 4 (s : ℚ)).rootSet ℂ) ↔
      ∃ u : ℕ, (s+1)^2 = 3*u^2+1 :=
  quartic_galois_image_eq_alternating_iff_pell hs

example {s : ℕ} (hs : 0 < s) :
    (Gal.galActionHom (H 4 (s : ℚ)) ℂ).range = ⊤ ↔
      ¬IsSquare (3*(s : ℚ)*((s : ℚ)+2)) :=
  quartic_galois_image_eq_top_iff hs

#print axioms Laguerre.arithmetic_degree_le_four
#print axioms Laguerre.five_le_degree_of_arithmetic_exception
#print axioms Laguerre.symmetric_image_degree_two_or_three
#print axioms Laguerre.quartic_galois_image_eq_alternating_iff_pell
#print axioms Laguerre.quartic_galois_image_eq_top_iff

end LowDegreeArithmeticContracts

/-!
Independent literal type checks for the two public finite-group endpoints.
The first contract expands `JordanPrimeCycle`; neither contract supplies a
Jordan theorem premise or an arithmetic Runge conclusion.
-/

open MulAction
universe u

namespace Laguerre.EffectiveRungeContracts

example {X : Type u} [Fintype X] [DecidableEq X]
    {p : ℕ} (hp : p.Prime) (hgap : p + 3 ≤ Fintype.card X) :
    ∀ H : Subgroup (Equiv.Perm X), IsPreprimitive H X →
      (∃ σ ∈ H, Equiv.Perm.IsCycle σ ∧ orderOf σ = p) →
      alternatingGroup X ≤ H :=
  Laguerre.Effective.jordanPrimeCycle_proved hp hgap

example {X : Type u} [Fintype X] [DecidableEq X]
    (hn : 5 ≤ Fintype.card X) (σ : Equiv.Perm X)
    (D H : Subgroup (Equiv.Perm X)) [IsPretransitive H X]
    (hD : D ≤ Subgroup.normalizer
      (Subgroup.zpowers σ : Set (Equiv.Perm X)))
    (hσ : σ.cycleType = Multiset.replicate (Fintype.card X / 2) 2)
    (hmiss : ¬ alternatingGroup X ≤ H) :
    1 < Nat.card (MulAction.orbitRel.Quotient D (Equiv.Perm X ⧸ H)) :=
  Laguerre.Effective.multiple_orbits_hermite_inertia_proved
    hn σ D H hD hσ hmiss

end Laguerre.EffectiveRungeContracts

#print axioms Laguerre.Effective.jordanPrimeCycle_proved
#print axioms Laguerre.Effective.multiple_orbits_hermite_inertia_proved

section TrimmedNodesContracts
open Polynomial

example (n u N p : ℕ) (hN : N ≤ n) (hnode : p ∣ u+N) :
    (Laguerre.Trimmed.polynomial n u).map (Int.castRingHom (ZMod p)) =
      X^N * (Laguerre.Trimmed.polynomial (n-N) 0).map
        (Int.castRingHom (ZMod p)) :=
  Laguerre.Trimmed.node_reduction n u N p hN hnode

example (n u N p : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN : N ≤ n) (hnode : p ∣ u+N) :
    let R := (Laguerre.Trimmed.polynomial (n-N) 0).map
      (Int.castRingHom (ZMod p))
    (Laguerre.Trimmed.polynomial n u).map (Int.castRingHom (ZMod p)) = X^N*R ∧
      R.Separable ∧ IsCoprime (X^N) R ∧ R.natDegree = n-N ∧
      R.coeff 0 = ((n-N).factorial : ZMod p) ∧ R.coeff 0 ≠ 0 :=
  Laguerre.Trimmed.node_reduction_separable_residual n u N p hp hnp hN hnode

example (n u N p : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    0 < padicValNat p (u+N) ∧
      ∀ j ≤ n, 0 < (Laguerre.Trimmed.polynomial n u).coeff j ∧
        padicValInt p ((Laguerre.Trimmed.polynomial n u).coeff j) =
          if j < N then padicValNat p (u+N) else 0 :=
  Laguerre.Trimmed.node_coefficient_data n u N p hp hnp hN0 hN hnode

example (n u N p j : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN : N ≤ n) (hnode : p ∣ u+N) (hj : j < N) :
    padicValInt p ((Laguerre.Trimmed.polynomial n u).coeff j) =
      padicValNat p (u+N) := by
  simpa only [if_pos hj] using
    Laguerre.Trimmed.node_coefficient_valuation n u N p j hp hnp hN hnode
      (hj.le.trans hN)

example (n u N p j : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN : N ≤ n) (hnode : p ∣ u+N) (hNj : N ≤ j) (hjn : j ≤ n) :
    padicValInt p ((Laguerre.Trimmed.polynomial n u).coeff j) = 0 := by
  simpa only [if_neg (not_lt.mpr hNj)] using
    Laguerre.Trimmed.node_coefficient_valuation n u N p j hp hnp hN hnode hjn

#print axioms Laguerre.Trimmed.map_polynomial_at_node
#print axioms Laguerre.Trimmed.node_reduction
#print axioms Laguerre.Trimmed.zero_parameter_sub_derivative
#print axioms Laguerre.Trimmed.zero_parameter_reduction_separable
#print axioms Laguerre.Trimmed.node_reduction_separable_residual
#print axioms Laguerre.Trimmed.node_coefficient_valuation
#print axioms Laguerre.Trimmed.node_coefficient_data

end TrimmedNodesContracts

section TrimmedNewtonContracts
open Polynomial

example (n u N p : ℕ) [Fact p.Prime]
    (hnp : n < p) (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      r^N = ((p : ℝ)⁻¹)^(padicValNat p (u+N)) ∧
      Laguerre.Newton.Endpoint (Laguerre.Newton.integerPadic p) r false
        (Laguerre.Trimmed.polynomial n u) 0 ∧
      Laguerre.Newton.Endpoint (Laguerre.Newton.integerPadic p) r true
        (Laguerre.Trimmed.polynomial n u) N ∧
      Laguerre.Newton.Endpoint (Laguerre.Newton.integerPadic p) 1 false
        (Laguerre.Trimmed.polynomial n u) N ∧
      Laguerre.Newton.Endpoint (Laguerre.Newton.integerPadic p) 1 true
        (Laguerre.Trimmed.polynomial n u) n :=
  Laguerre.Trimmed.node_newton_endpoints n u N p hnp hN0 hN hnode

example (n u N p : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hfg : f*g = Laguerre.Trimmed.polynomial n u) :
    ∃ k : ℕ, f.natDegree-(n-N) ≤ k ∧ k ≤ f.natDegree ∧
      N ∣ padicValNat p (u+N)*k :=
  Laguerre.Trimmed.node_factor_occupation n u N p hp hnp hN0 hN hnode hf hg hfg

example (n u N p : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (hc : N.Coprime (padicValNat p (u+N)))
    (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hfg : f*g = Laguerre.Trimmed.polynomial n u) :
    f.natDegree ≤ n-N ∨ N ≤ f.natDegree :=
  Laguerre.Trimmed.node_factor_degree_gap n u N p hp hnp hN0 hN hnode hc hf hg hfg

#print axioms Laguerre.Trimmed.node_coefficient_norm
#print axioms Laguerre.Trimmed.node_newton_endpoints
#print axioms Laguerre.Trimmed.node_factor_occupation
#print axioms Laguerre.Trimmed.node_factor_degree_gap

end TrimmedNewtonContracts

example (n u N p : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    ((Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)).Separable :=
  Laguerre.Trimmed.separable_of_large_prime_node n u N p hp hnp hN0 hN hnode

#print axioms Laguerre.Trimmed.node_derivative_valuation
#print axioms Laguerre.Trimmed.node_derivative_ne_zero
#print axioms Laguerre.Trimmed.separable_of_large_prime_node

section TrimmedInertiaContracts
open Polynomial NumberField IsDedekindDomain MulAction
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

example (n u N p : ℕ)
    [NumberField ((Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)).SplittingField]
    (hNp : N.Prime) (hp : p.Prime)
    (w : HeightOneSpectrum
      (𝓞 ((Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)).SplittingField))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hnp : n < p) (hN : N ≤ n) (hnode : p ∣ u+N)
    (hval : ¬N ∣ padicValNat p (u+N)) :
    let f := (Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)
    ∃ g ∈ w.asIdeal.inertia f.Gal,
      (toPerm g : Equiv.Perm (f.rootSet f.SplittingField)).IsCycle ∧
      (toPerm g : Equiv.Perm (f.rootSet f.SplittingField)).support.card = N ∧
      (toPerm g : Equiv.Perm (f.rootSet f.SplittingField)).support =
        Laguerre.Trimmed.inertiaPacket n u w :=
  Laguerre.Trimmed.exists_inertia_prime_cycle n u N p hNp hp w hnp hN hnode hval

example (n u N p : ℕ)
    (hNp : N.Prime) (hp : p.Prime) (hnp : n < p) (hN : N ≤ n)
    (hnode : p ∣ u+N) (hval : ¬N ∣ padicValNat p (u+N)) :
    let f := (Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)
    ∃ g : f.Gal,
      (toPerm g : Equiv.Perm (f.rootSet f.SplittingField)).IsCycle ∧
      (toPerm g : Equiv.Perm (f.rootSet f.SplittingField)).support.card = N :=
  Laguerre.Trimmed.exists_galois_prime_cycle n u N p hNp hp hnp hN hnode hval

example (n u N p : ℕ)
    (hf : Irreducible ((Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)))
    (hNp : N.Prime) (hp : p.Prime) (hnp : n < p)
    (hlarge : n < 2*N) (hfixed : N+3 ≤ n)
    (hnode : p ∣ u+N) (hval : ¬N ∣ padicValNat p (u+N)) :
    let f := (Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)
    alternatingGroup (f.rootSet ℂ) ≤ (Gal.galActionHom f ℂ).range :=
  Laguerre.Trimmed.containsAlternating_of_prime_node n u N p
    hf hNp hp hnp hlarge hfixed hnode hval

example (n u N p : ℕ)
    (hf : Irreducible ((Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)))
    (hNp : N.Prime) (hp : p.Prime) (hnp : n < p)
    (hlarge : n < 2*N) (hfixed : N+3 ≤ n)
    (hnode : p ∣ u+N) (hval : ¬N ∣ padicValNat p (u+N))
    (hdiscr : ¬IsSquare ((Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)).discr) :
    let f := (Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)
    (Gal.galActionHom f ℂ).range = ⊤ :=
  Laguerre.Trimmed.symmetric_image_of_prime_node n u N p
    hf hNp hp hnp hlarge hfixed hnode hval hdiscr

#print axioms Laguerre.Trimmed.inertia_fixes_unit_root
#print axioms Laguerre.Trimmed.inertiaPacket_card
#print axioms Laguerre.Trimmed.inertia_transitive_packet
#print axioms Laguerre.Trimmed.exists_inertia_prime_cycle
#print axioms Laguerre.Trimmed.exists_galois_prime_cycle
#print axioms Laguerre.Trimmed.prime_node_dvd_galois_order
#print axioms Laguerre.Trimmed.containsAlternating_of_prime_node
#print axioms Laguerre.Trimmed.symmetric_image_of_prime_node

end TrimmedInertiaContracts

section TrimmedDiscriminantContracts
open Polynomial
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

example (n u N p : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N) :
    padicValInt p (Laguerre.Trimmed.polynomial n u).discr =
      padicValNat p (u+N)*(N-1) :=
  Laguerre.Trimmed.node_discriminant_valuation n u N p hp hnp hN0 hN hnode

example (n u N p : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (hodd : Odd (padicValNat p (u+N)*(N-1))) :
    ¬IsSquare ((Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)).discr :=
  Laguerre.Trimmed.discriminant_not_isSquare_of_odd_node n u N p hp hnp hN0 hN hnode hodd

example (n u N p : ℕ) (hp : p.Prime) (hnp : n < p)
    (hN0 : 0 < N) (hN : N ≤ n) (hnode : p ∣ u+N)
    (hEven : Even N) (hOdd : Odd (padicValNat p (u+N))) :
    ¬IsSquare ((Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)).discr :=
  Laguerre.Trimmed.discriminant_not_isSquare_of_even_node n u N p hp hnp hN0 hN hnode hEven hOdd

example (n u N p M q : ℕ)
    (hf : Irreducible ((Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)))
    (hNp : N.Prime) (hp : p.Prime) (hnp : n < p)
    (hlarge : n < 2*N) (hfixed : N+3 ≤ n)
    (hnode : p ∣ u+N) (hval : ¬N ∣ padicValNat p (u+N))
    (hq : q.Prime) (hnq : n < q) (hM0 : 0 < M) (hM : M ≤ n)
    (hnode' : q ∣ u+M) (hEven : Even M) (hOdd : Odd (padicValNat q (u+M))) :
    let f := (Laguerre.Trimmed.polynomial n u).map (Int.castRingHom ℚ)
    (Gal.galActionHom f ℂ).range = ⊤ :=
  Laguerre.Trimmed.symmetric_image_of_prime_and_even_nodes n u N p M q
    hf hNp hp hnp hlarge hfixed hnode hval hq hnq hM0 hM hnode' hEven hOdd

#print axioms Laguerre.Trimmed.node_discriminant_valuation
#print axioms Laguerre.Trimmed.discriminant_not_isSquare_of_odd_node
#print axioms Laguerre.Trimmed.discriminant_not_isSquare_of_even_node
#print axioms Laguerre.Trimmed.symmetric_image_of_prime_and_even_nodes

end TrimmedDiscriminantContracts
