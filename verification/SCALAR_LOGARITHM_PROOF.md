# Scalar prime logarithms by dyadic torus descent

This note describes the varying-rank scalar logarithm argument and the exact
interfaces used to connect it to uniform irreducibility. The proof follows
the dyadic extrapolation and parity-descent strategy of Matveev, with looser
absolute constants and a fourth-power logarithmic budget. The arithmetic
application needs this weaker bound; it does not need the sharp numerical
constant in the manuscript's original `MatveevPrimeEstimate` interface.

The argument is split into ordinary integer-polynomial algebra, complex
extrapolation, and explicit inequalities. The actual cycle and its final
instantiation are proved in
[`SlabScalarCycle`](../Laguerre/SlabScalarCycle.lean) and
[`SlabScalarEstimate`](../Laguerre/SlabScalarEstimate.lean). The endpoint
`Slab.exponential_prime_logarithm_estimate_proved` has no mathematical
premise. The assembly lemmas which accept a cycle or a logarithm estimate
remain independently reusable intermediate results.

## 1. The scalar bound used by the arithmetic application

Let `p₁,…,pᵣ` be distinct primes, let `bᵢ` be integers with `|bᵢ|≤B`, and
assume `B≥1`. Put

$$
 \Lambda=\sum_i b_i\log p_i,\qquad
 \Omega=\prod_i\log p_i,\qquad
 H=1+\log B+\sum_i\log p_i.
$$

The required conclusion, for an absolute constant `C≥1`, is

$$
 \Lambda\ne0\quad\Longrightarrow\quad
 \log|\Lambda|>-C^r\Omega H^4.
$$

The finite-set version is
[`ExponentialPrimeLogarithmEstimate C 4`](../Laguerre/ExponentialPrimeLogarithms.lean).
Its quantifiers range over every finite set of primes and every integral
coefficient family. Neither the rank nor the prime heights are fixed.

The zero-prime case is vacuous. For one prime, integrality gives `|b|≥1`,
while `log p≥1/2`; the lower bound follows directly. The
[finite-set assembly](../Laguerre/SlabPrimeEstimateAssembly.lean) proves these
cases and reindexes arbitrary finite prime sets by `Fin P.card`.

## 2. Explicit initial parameters

Fix

$$
 b_*=2^{40},\qquad a=512b_*=2^{49},\qquad
 R=1000(1+\log a).
$$

Choose the natural numbers

$$
 X_0=\lceil R^2H^2\rceil,\qquad
 L=\lceil a^r\Omega X_0\rceil.
$$

The [initial parameter proof](../Laguerre/SlabInitialParameters.lean) verifies
positivity, all ceiling inequalities, and

$$
 \log\!\left(\max\left(1,\frac{4BL}{\log2}\right)\right)
 \le\frac{X_0}{100},\qquad
 \log(2L+1)\le\frac{X_0}{100},
$$

$$
 LX_0\le (8aR^4)^r\Omega H^4.
$$

No step assumes `Ω≥1`, which would be false for the single prime `2`.
Instead, `log p≥1/2` gives `a^r Ω≥1` whenever `a≥2`. The same parameter
choice controls the norm of the projected derivative coefficients through
`log(1+Σ log pᵢ)≤X₀`.

## 3. The pure torus auxiliary polynomial

The [logarithmic slab count](../Laguerre/LogarithmSlabCounting.lean) constructs
a finite set `S⊂ℤʳ`, containing zero, such that

$$
 |v_i|\le\frac{L}{2\log p_i},\qquad
 \left|\sum_i v_i\log p_i\right|<\frac{L}{b_*^r},
$$

$$
 L^r\le(2b_*)^r(r+1)\Omega\,|S|.
$$

Choose an index `k` with `bₖ≠0`. The integral Euler directions are

$$
 D_j=b_kX_j\frac{\partial}{\partial X_j}
      -b_jX_k\frac{\partial}{\partial X_k},\qquad j\ne k.
$$

There is no ordinary variable in the auxiliary polynomial. Consequently,
the number of genuine derivative equations of total order at most `T` is

$$
 (2X+1)\binom{T+r-1}{r-1},
$$

with `T=10(r+2)L` and `X=2X₀`. Positive-order ordinary derivatives vanish
identically and are not counted as independent equations. Retaining the
factorial denominator in the binomial coefficient is essential: the bound

$$
 \binom{T+r-1}{r-1}\le(128L)^{r-1}
$$

avoids an unwanted factor `rʳ`. The
[dimension calculation](../Laguerre/SlabTorusParameters.lean) shows that
`L≥(512b_*)ʳ Ω X₀` supplies at least twice as many coefficients as equations.

The [integer Siegel construction](../Laguerre/SlabTorusAuxiliary.lean)
therefore produces a nonzero integral coefficient vector. Translating the
signed exponents by

$$
 M_i=\left\lfloor\frac{L}{2\log p_i}\right\rfloor
$$

gives an actual integral polynomial `P`. Its torus degrees are at most
`2Mᵢ`, its additive degree is zero, and its coefficient mass is at most

$$
 \exp(3rLX_0).
$$

Its complete Euler jets through order `T` vanish at every integer with
`|x|≤2X₀`. The
[initial-state theorem](../Laguerre/SlabInitialState.lean) constructs all
these properties together. It also proves that complete jet vanishing is
preserved by recentering at any exponent anchor.

## 4. Data preserved during descent

A [descent state](../Laguerre/SlabDescentState.lean) contains a nonzero
integral pure torus polynomial, coordinate degree bounds, coefficient mass,
and a pairwise phase-diameter bound. Using pairwise differences, rather than
phases relative to a permanently fixed origin, permits a surviving support
monomial to be chosen as the new anchor after each parity extraction.

At stage `s`, write

$$
 X_s=2^sX_0,\quad w_s=L/2^s,\quad
 q_s=\lfloor L/2^s\rfloor+1,\quad P_0=LX_0.
$$

The state has coordinate caps `2Mᵢ/2ˢ` with natural-number division,
phase diameter at most `2L/(b_*ʳ 2ˢ)`, and the original mass bound
`exp(3rP₀)`. In particular its weighted coordinate cost is at most `r wₛ`.

The [anchored analytic bounds](../Laguerre/SlabStateAnalysis.lean) establish:

- exact representation by the signed-support exponential polynomial;
- integral hyperplane eigenvalues bounded by `G=max(1,4BL/log2)`;
- total mixed growth at most `exp(4rP₀)` before the phase contribution;
- exact spanning by the projected hyperplane derivatives;
- perturbation at most `exp(-Z)` if `|Λ|≤exp(-(Z+2L))`.

The projection is literal: only the pivot logarithm changes, by `-Λ/bₖ`.
The nonzero integral pivot satisfies `|bₖ|≥1`.

## 5. Integer and half-integer extrapolation

One cycle starts with all required jets vanishing at signed odd integers
`|x|≤2Xₛ`. It consists of:

1. extrapolation to the full integer grid `|x|≤4Xₛ`;
2. `r` further doublings of the full integer grid;
3. extrapolation to the half-integers `x/2`, for odd `|x|≤4Xₛ`;
4. exact parity extraction to obtain the next polynomial and odd grid.

Each analytic extrapolation spends `qₛ` derivative orders, so the cycle
spends `(r+2)qₛ` in total. The intermediate integer doublings are needed
because the half-integer arithmetic separation contains a factor `2ʳ`.

At integer arguments, multiplying by the explicit common prime-power
denominator makes a centered mixed value an integer. A nonzero value is
therefore separated from zero by the reciprocal denominator.

At half-integer arguments, that reasoning alone would be invalid: the
values lie in a multiquadratic field. The
[multiquadratic norm proof](../Laguerre/MultiquadraticDiscreteness.lean)
instead clears denominators, takes a nonzero integral field norm, and
bounds every conjugate. The resulting
[centered half-grid estimate](../Laguerre/SlabHalfDiscreteness.lean) is

$$
 |F(x/2)|\ge
 \exp\{-2^r(K+5|x|U)\}\qquad\text{if }F(x/2)\ne0,
$$

where `K` is the coefficient-growth exponent and `U` is the weighted
coordinate cost. This is applied to the actual mixed derivative
polynomial, with integer coefficients.

The common perturbation exponent is

$$
 Z=1024\,2^r rP_0.
$$

The [stage inequalities](../Laguerre/SlabStageBounds.lean) verify all four
requirements of the complex interpolation estimate: boundary growth,
local Taylor errors, separation at the target, and the small-radius
perturbation condition. The slab scale satisfies
`20r≤log(b_*ʳ)≤40r`. The estimates retain the actual grid cardinality,
radius, derivative loss, and arithmetic separation.

## 6. Exact Kummer parity extraction

The distinct primes satisfy the required Kummer independence condition.
The proof is in [PrimeKummer](../Laguerre/PrimeKummer.lean), not an additional
number-theoretic assumption.

At an odd half-integer, the `2ʳ` parity monomials in the prime square roots
are linearly independent over `ℚ`. Vanishing therefore passes separately
to every parity component. At least one component is nonzero. Its torus
degrees and pairwise phase diameter are halved; its coefficient mass
does not increase.

The [mixed-jet descent](../Laguerre/PolynomialKummerDerivatives.lean) proves
this for complete jets of a fixed total order. The scalar shifts introduced
by parity and recentering preserve all lower-order vanishing, so this
algebraic step costs no extra derivative order. The
[state-level half-step](../Laguerre/SlabKummerStep.lean) packages the same
fact for the actual integral polynomial and arbitrary new anchors.

## 7. Termination and the absolute scalar constant

Let

$$
 K_*=\lfloor\log_2(2L)\rfloor+1.
$$

The [dyadic budgets](../Laguerre/SlabDyadicParameters.lean) prove

$$
 2^{K_*}>2L,\qquad
 \sum_{s<K_*}q_s\le5L.
$$

Hence the initial order `10(r+2)L` exceeds the total cycle loss by at
least `5(r+2)L`. After `K_*` halvings every coordinate degree is zero.
The final polynomial is a nonzero constant, yet its order-zero jet still
vanishes at the odd point `1`. The
[iteration theorem](../Laguerre/SlabDescentIteration.lean) formalizes this
contradiction.

The parameter estimate absorbs the resulting error budget:

$$
 Z+2L\le (8192D)^r\Omega H^4,
 \qquad D=8aR^4.
$$

Thus the chosen absolute scalar constant is `C=65536aR⁴`. The checked
identity `scalarEstimateConstant_closed_form` makes this explicit:

$$
 C=2^{65}\bigl[1000(1+49\log2)\bigr]^4.
$$

Its numerical size is deliberately generous. Only its independence from
the primes, their number, and the coefficients matters to the application.

[ScalarNaturalCoefficient](../Laguerre/ScalarNaturalCoefficient.lean) now
supplies the computable natural majorant

$$
C_{\mathrm{nat}}=2^{65}\,50000^4.
$$

The proof uses `log 2≤1` to majorize the displayed real constant and proves

```lean
Laguerre.Slab.exponential_prime_logarithm_estimate_nat :
  Laguerre.ExponentialPrimeLogarithmEstimate
    (Laguerre.Slab.scalarNaturalCoefficient : ℝ) 4
```

The actual arithmetic assembly uses this proved natural-coefficient
instance. No unspecified scalar logarithmic constant remains in that path.

## 8. Explicit prime-product and nearby-height constants

The [quantitative scalar adapter](../Laguerre/EffectivePrimeHeights.lean)
now supplies closed natural coefficients for the arithmetic application.
For natural $C\ge1$, positive natural $d$, and natural $k$, define

$$
M(C,d)=(2dC)^{2d},\qquad
A(C,d)=(CM(C,d))^{M(C,d)},
$$

$$
B(C,k,d)=A(C,2d)(1+2kd)^k,\qquad
D(C,k,d)=8\bigl[B(C,k,d)(1+2k)^k\bigr]^2.
$$

For every prime $p\ge M(C,d)$, the elementary real-power estimate gives
$C\log p\le p^{1/d}$. Below that cutoff, all exceptional factors are
bounded by the product over the full finite range, giving $A(C,d)$.
For every positive integer $m$, the resulting theorem is

$$
\prod_{p\mid m}C\log p
\le A(C,d)\operatorname{rad}(m)^{1/d}.
$$

Splitting the exponent between the prime product and the fixed power of
the radical logarithm gives

$$
\left(\prod_{p\mid m}C\log p\right)
\left(1+\sum_{p\mid m}\log p\right)^k
\le B(C,k,d)\operatorname{rad}(m)^{1/d}.
$$

These bounds do not require a prime-distribution theorem. The finite range
is deliberately oversized, so it can be bounded without enumerating the
primes below it.

Given `ExponentialPrimeLogarithmEstimate (C : ℝ) k`, the logarithmic form
$\log((x+h)/x)$ then yields the checked estimate

$$
\log x\le2\log h+2+
D(C,k,d)\operatorname{rad}(x(x+h))^{2/d}
\qquad(x,h\ge1).
$$

The coefficient loss is accounted for explicitly: every integer coefficient
of the nearby logarithmic form has absolute value at most
$1+2\log(x+h)$. The fixed power of the logarithm of this bound is
absorbed by a square root, and squaring gives the radical exponent
$2/d$. The public theorem is `EffectiveCutoff.nearby_height_explicit`.
It supplies the estimate directly, with no existential height constant.
For the unconditional application, the input is the proved estimate at
$C=C_{\mathrm{nat}}$ and $k=4$.

## 9. Explicit large and small parameter cutoffs

[EffectiveLargeParameter](../Laguerre/EffectiveLargeParameter.lean)
combines this height inequality with the actual four-fiber obstruction.
Given the scalar estimate with natural coefficient $C\ge1$ and natural
exponent $k$, for natural $A$, positive natural $e$, positive coprime $a,b$,
$b\le n^A$, and $\log a\ge n^{1/e}$, it proves irreducibility of the
actual scaled rational-parameter polynomial above

$$
N_{\mathrm{large}}(C,k,A,e)=
\max\!\left\{2,
\bigl(11+4Ae+D(C,k,4e(3A+6))\bigr)^{2e}\right\}.
$$

The choice of reciprocal exponent is exact. The four-fiber radical is at
most $b^3n^6\le n^{3A+6}$, so the nearby-height power with
$d=4e(3A+6)$ becomes $n^{1/(2e)}$. The displayed cutoff makes its
coefficient small enough to contradict $\log a\ge n^{1/e}$.

For the actual integral family, take
$C=C_{\mathrm{nat}}$, $k=4$, $A=0$, and $e=8$. Thus
$d=192$, the nearby-height exponent is $1/96$, and

$$
D_*=D(C_{\mathrm{nat}},4,192),\qquad
N_L=\max\{2,(11+D_*)^{16}\}.
$$

`integral_large_parameter_explicit` proves irreducibility whenever
$n\ge N_L$, $s>0$, and $\log s\ge n^{1/8}$.
Equivalently, `reducible_height_explicit` bounds every reducible
specialization by $\log s<n^{1/8}$ in that degree range.

The retained wrapper
`EffectiveCutoff.uniform_irreducible_with_explicit_large_cutoff` obtains
an existential cutoff $N_s$ from the proved
small-parameter theorem. It proves irreducibility for every positive
integral parameter when

$$
n\ge\max\{N_L,N_s,3^{10000}\}.
$$

The small-parameter source theorem applies to $s<n^{5/2}$; the existing
`irreducible_from_two_estimates` argument combines it with the displayed
reducible-height bound. No new scalar logarithm estimate, finite-product
constant, or large-parameter threshold is a premise of this wrapper.

The fully quantitative successor is
[`uniform_irreducible_explicit_of_theta`](../Laguerre/EffectiveIrreducibilityFromTheta.lean).
With the actual certificate from
[`ExplicitChebyshev`](../Laguerre/ExplicitChebyshev.lean), its small-parameter
cutoff is the specified natural number $N_s=3^{50000002}$. This already
dominates the elementary $3^{10000}$ gate, so the irreducibility cutoff is
$\max\{N_L,N_s\}$.

The independent [multiform Galois proof](MULTIFORM_LOGARITHM_PROOF.md)
uses the specified natural coefficient $C_{33}$ and explicit window
cutoffs. The structural prime counts, imaginary-block reduction,
primitivity, and primitive alternating containment also have complete
natural cutoffs. The [cutoff proof note](EFFECTIVE_CUTOFF_STATUS.md)
gives their formulas and the final three-way maximum.

[`theorem_one_one_effective`](../Laguerre/TheoremOneOne.lean) supplies
the entire numerical prime certificate internally and proves the actual
uniform arithmetic conclusion at `theoremOneOneCutoff`. The remaining
fixed-degree Runge and Galois-exception enumeration tasks belong to the
separate full Corollary 1.2.

## Source and verification discipline

The relevant primary source is E. M. Matveev, *An explicit lower bound for
a homogeneous rational linear form in logarithms of algebraic numbers.
II*, Izvestiya: Mathematics 64 (2000), especially the dyadic extrapolation
and parity descent in Section 18:
[article page](https://www.mathnet.ru/eng/im314).

The proof above changes constants and uses a weaker logarithmic power,
so it is checked through its own inequalities. It is not a citation used
as a Lean axiom. The completed [audit](AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md) covers every new
declaration and permits only `propext`, `Classical.choice`, and `Quot.sound`.
