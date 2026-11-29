# Numerical cutoff: current formal status

The checked endpoint [`Laguerre.theorem_one_one`](../Laguerre/TheoremOneOne.lean)
proves `∃ N : ℕ, UniformFrom N`. Its explicit version quantifies over every
`n ≥ N` and every positive integral parameter, and concludes rational
irreducibility and containment of the alternating group in the actual
Galois permutation image. The development does **not currently provide a
named numerical value or a closed executable definition of the entire
absolute degree cutoff**.

The quantitative continuation now proves considerably more than an
unspecified logarithmic constant: it supplies a natural scalar coefficient,
a computable natural multiform recurrence, explicit prime-product and
nearby-height constants, a closed large-parameter cutoff, and explicit
cutoffs for both elementary Galois windows. The remaining top-level
witnesses are the small-parameter irreducibility cutoff and three structural
Galois cutoffs. Their source theorems are proved; extracting numerical
values from them is additional work.

This distinction concerns formal quantitative extraction, not a claim that
the mathematical theorem is ineffective. The reviewed path uses ordinary
Riemann-zeta prime distribution, explicit logarithmic estimates, and finite
arithmetic/group arguments. No Siegel-type ineffective estimate was found
on this path. Some prime-distribution constants are nevertheless obtained
by compactness and qualitative limit arguments; their positivity alone does
not supply a numerical lower bound or a computable modulus.

## Quantitative ingredients now proved

| Component | Checked declarations | Quantitative output |
| --- | --- | --- |
| Scalar logarithms | [`scalarNaturalCoefficient`, `exponential_prime_logarithm_estimate_nat`](../Laguerre/ScalarNaturalCoefficient.lean) | The natural coefficient `2^65 * 50000^4`, with logarithmic exponent `4`, majorizes the proved dyadic-descent constant. |
| Prime products and nearby heights | [`constant_prime_log_product_bound_explicit`, `prime_logarithmic_budget_explicit`, `nearby_height_explicit`](../Laguerre/EffectivePrimeHeights.lean) | Closed natural coefficients for every reciprocal natural exponent; no finite-product constant is selected existentially. |
| Large integral and rational parameters | [`rational_large_parameter_explicit`, `integral_large_parameter_explicit`, `reducible_height_explicit`](../Laguerre/EffectiveLargeParameter.lean) | A specified natural cutoff proves irreducibility in the large-parameter range, including `log s ≥ n^(1/8)` for the integral family. |
| Multiform coefficient | [`multiformCoefficientNat`, `rational_multiform_estimate_up_to`, `weak_integral_eight_explicit`](../Laguerre/ExplicitMultiformCoefficient.lean) | A computable natural recursion supplies `C33 = multiformCoefficientNat 33` and the eight-form exponent `132`. |
| Elementary log-power comparisons | [`logPowerThreshold`, `constant_log_pow_lt_rpow_of_threshold`](../Laguerre/EffectiveLogThresholds.lean) | `n ≥ 3^(K*(m+1)!*d^(m+1)+1)` implies `K*(log n)^m < n^(1/d)` for natural `K,m` and positive natural `d`. |
| Nearby-node and Baker–Wüstholz windows | [`weakNearbyWindowThreshold`, `bakerWustholzWindowThreshold_bounds`, `exists_containsAlternating_of_weak_nat`](../Laguerre/EffectiveNearbyWindow.lean) | Both elementary window cutoffs are closed natural expressions. The Galois assembly uses these formulas with the proved `C33` coefficient. |
| Pure exponential decay | [`ExplicitPNTDecay.exponential_budget`](../Laguerre/ExplicitPNTDecay.lean) | A fully numerical inequality for real `r ≥ 1000`, proved using only Mathlib. It is not a prime-number theorem. |

### Scalar coefficients and the large-parameter cutoff

The original scalar constant is

$$
C=2^{65}\bigl[1000(1+49\log2)\bigr]^4.
$$

`ScalarNaturalCoefficient` proves $C\le C_{\mathrm{nat}}$, where
$C_{\mathrm{nat}}=2^{65}50000^4$, and supplies the scalar estimate with this
natural coefficient.

For positive natural $d$ and natural $C\ge1$, the explicit height
adapters define

$$
M(C,d)=(2dC)^{2d},\qquad A(C,d)=(CM(C,d))^{M(C,d)},
$$

$$
B(C,k,d)=A(C,2d)(1+2kd)^k,\qquad
D(C,k,d)=8\bigl[B(C,k,d)(1+2k)^k\bigr]^2.
$$

For the nearby-height and irreducibility conclusions, the generic adapter
takes `ExponentialPrimeLogarithmEstimate (C : ℝ) k` as an explicit input.
The actual application supplies the proved instance at
$C=C_{\mathrm{nat}}$, $k=4$. Its nearby-height inequality is

$$
\log x\le2\log h+2+D(C,k,d)\,
  \operatorname{rad}(x(x+h))^{2/d}\qquad(x,h\ge1).
$$

For positive coprime $a,b$, a denominator bound $b\le n^A$ with natural
$A$, and $\log a\ge n^{1/e}$ with positive natural $e$, the rational
large-parameter theorem uses the explicit cutoff

$$
N_{\mathrm{large}}(C,k,A,e)=
\max\!\left\{2,
  \bigl(11+4Ae+D(C,k,4e(3A+6))\bigr)^{2e}\right\}.
$$

In the integral application, $C=C_{\mathrm{nat}}$, $k=4$, $A=0$, and
$e=8$. Put $D_*=D(C_{\mathrm{nat}},4,192)$. Then

$$
N_L=\max\{2,(11+D_*)^{16}\}
$$

is the closed large-parameter cutoff. The proved wrapper
`uniform_irreducible_with_explicit_large_cutoff` leaves only the
small-parameter witness $N_s$ existential and gives irreducibility for

$$
n\ge\max\{N_L,N_s,3^{10000}\},\qquad s>0.
$$

### The multiform coefficient and elementary Galois windows

The short-basis factor is bounded by the natural expression
$2(\rho!)^2r^\rho$. Natural majorants then cover the quotient constants and
every `rankReductionConstant r t`. Let $K_r$ be one plus the sum of those
natural bounds for $0\le t\le r$, and let $Q_r=r\,r!+r+2$. The checked
recursion is

$$
C_0=1,\qquad
C_{r+1}=C_r+Q_{r+1}+C_rK_{r+1}^{4(r+1)+1}+K_{r+1}+1.
$$

It supplies the actual eight-form coefficient $C_{33}$ without choosing
real constants from existential statements. The
[multiform proof note](MULTIFORM_LOGARITHM_PROOF.md) gives the exact theorem
interfaces and the rank-loss argument.

Write

$$
\mathcal T(K,m,d)=3^{K(m+1)!d^{m+1}+1}.
$$

For the weak estimate with natural coefficient $C$ and exponent $E$, put

$$
m=8(E+1),\quad J=512(C+1)^8\,16^8\,2000^m,\quad
K=J\,1000^8\,8^m,\quad P=32+m.
$$

The explicit nearby-node cutoff is

$$
N_e=\max\{3^{11},\mathcal T(1,6,1),\mathcal T(K,P,1)\}.
$$

The actual application uses $C=C_{33}$, $E=132$, $m=1064$, and
$P=1096$. No qualitative log-power limit remains in this window argument.
The companion comparison uses

$$
N_h=\max\{3,\mathcal T(128000\cdot2^{128},7,1)\}.
$$

It gives $(\log n)^6\le n$, the lower near-quadratic window comparison,
and $1000n^6\log n\le n^7$. Both $N_e$ and $N_h$ lie on the actual
Galois proof path through `exists_containsAlternating_of_weak_nat`.

## The remaining structural thresholds

The current explicit assemblies isolate the following four top-level
witnesses. Each source theorem is already proved, with the displayed
uniform quantifier order. The remaining task is a numerical bound for its
threshold, including the eventual estimates in its dependencies.

| Witness | Source theorem | Remaining quantitative work |
| --- | --- | --- |
| $N_s$: small positive parameters | [`exists_small_parameter_irreducible`](../Laguerre/UniformIrreducibility.lean), using [`exists_small_parameter_irreducible_of_gap`](../Laguerre/SmallParameter.lean) | Quantify the shrinking-interval prime bound `eventually_prime_interval_lower 400000` and its elementary degree comparisons. The uniform `quarter_root_gap_nat` is already proved and adds no unknown threshold. |
| $N_g$: primitive alternating containment | [`exists_primitive_containsAlternating`](../Laguerre/BakerWustholzConsequences.lean) | Quantify the primitive-action arithmetic, width budgets, and the eventual prime-distribution estimates they invoke. |
| $N_b$: the remaining imaginary quadratic block and height window | [`exists_imaginary_two_block_obstruction`](../Laguerre/BakerWustholzConsequences.lean) | Quantify the block exclusions and near-quadratic primitivity cutoff. The final Hermite-jet height cap is already a finite theorem and introduces no further eventual threshold. |
| $N_w$: actual nearby-node witness | [`exists_nearbyBlockWitness`](../Laguerre/NearbyBlockWitness.lean) | Give numerical prime-counting and node-allocation budgets for the actual witness, then bound its elementary comparisons. |

The alternating-group cutoff is now assembled as
$\max\{N_g,N_b,N_w,N_h,N_e\}$. The irreducibility cutoff is
$\max\{N_L,N_s,3^{10000}\}$. Their maximum yields the full uniform
arithmetic cutoff once the four remaining witnesses have numerical bounds.
These are top-level dependency packages, not a claim that only four
individual inequalities remain to be quantified.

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
- [`PrimeIntervals`](../Laguerre/PrimeIntervals.lean) composes Big-O/little-o
  estimates and extracts eventual witnesses. The prime-counting upper
  bound in [`BlockHeightPrimes`](../Laguerre/BlockHeightPrimes.lean) also
  uses `Chebyshev.integral_theta_div_log_sq_isLittleO`. These statements
  prove the required prime counts but do not supply numerical starting
  points.

A numerical prime-distribution certificate is therefore a substantial
remaining analytic task. One can quantify the existing proof or formally
prove a suitable explicit Chebyshev-error theorem. Choosing a witness from
`MediumPNT` or from an eventuality is not numerical extraction.

The same input is used in the Galois branch and the small-parameter
irreducibility argument. The primitive-action route also passes through
[`exists_small_power_parameter_arithmetic`](../Laguerre/SmallPowerParameterArithmetic.lean)
and semiprime width counts. Their exponent is not an unspecified ineffective
constant: [`exists_semiprimeWidthPrimes_reciprocal_budget`](../Laguerre/SemiprimeWidthPrimes.lean)
chooses `a = (1/4) * exp (-(2*B + 10))`. The degree at which its prime-error
bounds apply still needs a numerical bound. Some arithmetic comparisons
already have numerical endpoints, including
[`galoisComparisonThreshold`, `alternatingComparisons_of_threshold`](../Laguerre/Alternating.lean).

## The proved decay lemma and the prospective PNT port

[`ExplicitPNTDecay`](../Laguerre/ExplicitPNTDecay.lean) imports only the
pinned Mathlib and proves, for real $r\ge1000$,

$$
\frac{463}{10000}e^{-4r/15}
+\left(8+\frac34r\right)e^{-3r/8}
+e^{-r^2}\le\frac1{r^{12}}.
$$

The proof checks monotonicity and numerical Taylor lower bounds at the
anchor. It contains no asymptotic threshold, but it also makes **no claim
about primes, the Chebyshev functions, or zeros of zeta**. It is a reusable
numerical component for a possible explicit PNT argument.

The prospective external PNT development remains outside the Laguerre
import graph and is not integrated into the theorem. Its precise isolated
replay and provenance status is recorded separately. The decay lemma must
not be treated as a completed port or as an explicit prime-error certificate.

## Work needed to finish the absolute cutoff

1. Supply a checked numerical Chebyshev-error estimate, either by quantifying
   the existing PNT proof or by completing and auditing a suitable explicit
   replacement.
2. Propagate it through the actual prime-counting, shrinking-interval,
   reciprocal-prime, semiprime, and node-allocation budgets. Replace the
   remaining elementary eventualities inside the four structural packages
   by explicit bounds, using `logPowerThreshold` where applicable.
3. Give specified natural majorants for $N_s,N_g,N_b,N_w$, combine them
   with the already explicit constants above, and prove `UniformFrom Nexplicit`
   for that closed expression. Only then should a complete executable
   absolute cutoff be claimed.

The full effective Galois-exception enumeration additionally requires the
fixed-degree Runge argument and finite searches. Those tasks remain
separate from extracting the uniform cutoff itself. The earlier audit and
continuation reports preserve their historical source snapshots; this
note records the quantitative progress beyond them.
