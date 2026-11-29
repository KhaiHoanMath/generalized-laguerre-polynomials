# Numerical cutoff: current formal status

The checked endpoint [`Laguerre.theorem_one_one`](../Laguerre/TheoremOneOne.lean)
proves `∃ N : ℕ, UniformFrom N`. Its explicit version quantifies over every
`n ≥ N` and every positive integral parameter, and concludes rational
irreducibility and containment of the alternating group in the actual
Galois permutation image. The development does **not currently provide a
named numerical value or an executable definition of such an `N`**.

This is a missing formal quantitative extraction, not a claim that the
mathematical theorem is ineffective. The reviewed path uses ordinary
Riemann-zeta prime distribution, explicit logarithmic estimates, and finite
arithmetic/group arguments. No Siegel-type ineffective estimate was found
on this path. Some analytic constants are nevertheless obtained by
compactness and qualitative limit arguments; their positivity alone does
not supply a numerical lower bound or a computable modulus.

## The actual dependency path

[`uniform_from_exponential_prime`](../Laguerre/ExponentialPrimeConsequences.lean)
takes the maximum of an irreducibility threshold and an alternating-group
threshold. The irreducibility threshold is the maximum of a nearby-height
threshold, a small-parameter threshold, and the explicit integer `3^10000`.
The alternating-group threshold is assembled in
[`exists_containsAlternating_of_weak`](../Laguerre/WeakIntegralLogarithms.lean)
from primitive-action, block-reduction, nearby-node, and logarithmic-window
thresholds. These maxima preserve explicitness once their inputs have
numerical bounds.

| Component | Current declarations | What is still needed for a numerical cutoff |
| --- | --- | --- |
| Scalar logarithm estimate | [`scalarEstimateConstant_closed_form`, `exponential_prime_logarithm_estimate_proved`](../Laguerre/SlabScalarEstimate.lean) | The coefficient is already explicit: `C = 2^65 * (1000 * (1 + 49 * log 2))^4`, with logarithmic exponent `4`. A natural upper bound follows from `log 2 ≤ 1`. No unknown analytic constant remains here. |
| Scalar estimate to irreducibility height | [`constant_prime_log_product_bound`, `prime_logarithmic_budget`, `nearby_height_of_exponential_prime`](../Laguerre/ExponentialPrimeLogarithms.lean); [`rational_large_parameter_of_nearby_height`](../Laguerre/LogarithmicFormsFibers.lean) | Expose the displayed finite-product constants and replace `exists_nat_gt` by chosen integer majorants. The private `eventually_rpow_exceeds` already uses the concrete inequality `n > exp (log M / t)`. For the final application, `A = 0`, `ε = 1/8`, `t = 1/16`, and `η = 1/192`. These are elementary extraction tasks. |
| Small positive parameters | [`eventually_small_parameter_irreducible_of_gap`, `exists_small_parameter_irreducible_of_gap`](../Laguerre/SmallParameter.lean); [`exists_small_parameter_irreducible`](../Laguerre/UniformIrreducibility.lean) | Quantify the elementary log/square-root comparisons and the shrinking-interval prime bound `eventually_prime_interval_lower 400000`. The uniform root gap is already supplied by the proved `quarter_root_gap_nat`; it is not an additional unknown threshold. |
| Multiform constants | [`rankReductionConstant`, `rational_rank_reduction`](../Laguerre/MultiformRankReduction.lean); [`rational_multiform_estimates_of_rank_reduction`, `rational_multiform_estimates_up_to_of_rank_reduction`](../Laguerre/MultiformInduction.lean) | Each reduction constant has an explicit formula. The final coefficient for all ranks at most `33` is presently obtained through existential finite choice and strong induction. Replace this packaging by a specified finite recursion and prove its bound. The exponent `132` is already explicit. |
| Galois logarithmic windows | [`exists_no_weighted_nearby_of_weak`](../Laguerre/WeakIntegralLogarithms.lean); [`exists_baker_wustholz_counterexample_window_threshold`](../Laguerre/ArithmeticRankObstructions.lean); [`eventually_constant_log_pow_lt_sqrt`](../Laguerre/FixedLogarithmRealBlocks.lean) | Replace qualitative `isLittleO` bounds by numerical log-power comparisons. For the eight-form estimate with exponent `132`, the first theorem uses `m = 1064`, `P = 1096`, and an explicitly displayed coefficient `K`; it needs `K * (log n)^1096 < n`. |
| Prime distribution and node budgets | [`theta_error_isLittleO_div_log_sq`, `eventually_theta_error_le_div_log_sq`, `eventually_prime_interval_lower`](../Laguerre/PrimeIntervals.lean); [`eventually_primeCounting_le_one_add`](../Laguerre/BlockHeightPrimes.lean); [`exists_nearbyBlockWitness`](../Laguerre/NearbyBlockWitness.lean) | Supply numerical error constants and a starting point for the actual Chebyshev function, then propagate them through the displayed interval and allocation inequalities. The prime-counting upper bound also uses the qualitative Abel-integral estimate `Chebyshev.integral_theta_div_log_sq_isLittleO`; its modulus must be bounded. |

## Where the prime-distribution constants are hidden

The vendored [`MediumPNT`](../PrimeNumberTheoremAnd/MediumPNT.lean) proves

```text
∃ c > 0, (ψ - id) =O[atTop]
  (fun x => x * exp (-c * (log x)^(1/10))).
```

The statement does not give a numerical `c`, the Big-O multiplier, or its
starting point. Its proof obtains zero-free-region and logarithmic-derivative
constants from `LogDerivZetaBoundedAndHolo`, as well as smoothing and contour
integral constants. In particular:

- [`ZetaNoZerosInBox`, `LogDerivZetaHolcSmallT`, `LogDerivZetaHolcLargeT`](../PrimeNumberTheoremAnd/ZetaBounds.lean)
  obtain a strip width using nonvanishing and compactness. The present
  result `σ < 1` does not give a numerical lower bound for `1 - σ`.
- `I5Bound` in [`MediumPNT.lean`](../PrimeNumberTheoremAnd/MediumPNT.lean)
  uses `IsCompact.exists_bound_of_continuousOn` for a zeta logarithmic
  derivative. Other bounds are also existential.
- [`PrimeIntervals.lean`](../Laguerre/PrimeIntervals.lean) subsequently
  composes Big-O/little-o estimates and extracts eventual witnesses. This
  proves every required prime count, but does not turn those witnesses into
  named natural numbers.

Thus a numerical prime-distribution certificate is the substantial analytic
extraction task. One can quantify the existing proof or formally prove a
suitable explicit Chebyshev-error theorem. Merely choosing a witness from
`MediumPNT` or from an eventuality is not numerical extraction.

The same input is used in the Galois branch, not just the small-parameter
irreducibility argument. For example, nearby-node selection needs sharp
prime-counting coefficients. The primitive-action argument also passes
through [`exists_small_power_parameter_arithmetic`](../Laguerre/SmallPowerParameterArithmetic.lean)
and semiprime width counts. Their exponent is not an additional ineffective
constant: [`exists_semiprimeWidthPrimes_reciprocal_budget`](../Laguerre/SemiprimeWidthPrimes.lean)
actually chooses `a = (1/4) * exp (-(2*B + 10))`; what remains unquantified
there is the degree at which the prime-error bounds apply. Some arithmetic
comparisons already have a numerical endpoint, including
[`galoisComparisonThreshold`, `alternatingComparisons_of_threshold`](../Laguerre/Alternating.lean).

## Concrete extraction work

1. **Expose an explicit multiform recurrence.** The square-rank coefficient
   is `r * r! + r + 2`. The nonsquare induction step uses
   `Cprior * K^(4*r+1) + K + 1`, where `K = rankReductionConstant r t`.
   Take finite sums or maxima of specified lower-rank coefficients instead
   of choosing existential witnesses. All ingredients of `K` are displayed
   in [`MultiformParameterChoice.lean`](../Laguerre/MultiformParameterChoice.lean),
   [`MultiformBalancedConstruction.lean`](../Laguerre/MultiformBalancedConstruction.lean),
   and [`MultiformBalancedReduction.lean`](../Laguerre/MultiformBalancedReduction.lean).
   Rational/natural majorants would make the resulting rank-33 coefficient
   directly evaluable.
2. **Replace elementary eventualities by an integer threshold lemma.** A
   useful short prospective endpoint, for positive natural `K,d` and natural
   `m`, is that
   `n ≥ 3^(K*(m+1)!*d^(m+1)+1)` implies
   `K*(log n)^m < n^(1/d)`. This follows from the existing Taylor bound
   `Real.pow_div_factorial_le_exp` and `1 < log 3`. It would cover many of the
   current log-power limits without new analytic number theory. This
   prospective endpoint has **not** been added or advertised as a checked
   theorem in the frozen development.
3. **Produce a numerical prime-error certificate.** Give positive rational
   bounds for the PNT constants and a numerical starting point, or replace
   that proof path with a checked explicit theta bound. Then give numerical
   versions of the prime-counting, interval, reciprocal-prime and semiprime
   budgets used above.
4. **Propagate and evaluate the maxima.** Instantiate the scalar finite
   products, the rank-33 multiform coefficient, and all elementary/prime
   thresholds, then prove `UniformFrom Nexplicit` for the resulting natural
   expression. Only after this step should a numerical or executable
   absolute cutoff be claimed.

This review did not alter any Lean source. It identifies quantitative work
remaining beyond the proved existential uniform theorem; it does not
weaken that theorem or introduce an additional premise into it.
