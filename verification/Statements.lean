import Laguerre
import BakerWustholz.BenchmarkContract

/-!
# Public theorem contracts

These examples check the intended mathematical types independently of the
axiom traversal. In particular, the unrestricted arithmetic statement has
only two logarithmic-form inputs, while the measure statement has none.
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

-- The current unrestricted endpoint accepts integral coefficient matrices.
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
