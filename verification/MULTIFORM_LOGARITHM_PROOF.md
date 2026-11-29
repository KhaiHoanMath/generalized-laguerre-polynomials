# Simultaneous logarithms and the alternating-group conclusion

## Proved statements

The simultaneous logarithm input is discharged, and its coefficient is now
an explicit computable natural number. The public analytic endpoint is

```lean
Laguerre.Multiform.Explicit.weak_integral_eight_explicit :
  Laguerre.WeakIntegralEightLogarithmEstimate
    (Laguerre.Multiform.Explicit.weakEightCoefficient : ℝ) 132
```

Here `weakEightCoefficient = multiformCoefficientNat 33`; the natural
recursion and its correctness theorem are in
[ExplicitMultiformCoefficient](../Laguerre/ExplicitMultiformCoefficient.lean).
The earlier existential endpoint
`Multiform.exists_weak_integral_eight_logarithm_estimate` remains available.
The actual Galois proof now uses the explicit coefficient and the elementary
window cutoffs described below.

The constant is uniform over ranks **9 through 33**, all positive integer
bases with rationally independent real logarithms, all integer matrices
with eight rationally independent rows, and all admissible coefficient
and height bounds. In mathematical notation, take $C=C_{33}$ and put

$$
\Omega=\prod_{j=1}^{r}A_j,\qquad A_j\ge\max\{2,\log a_j\},
\qquad B\ge\max\{4,|b_{ij}|\},
$$

at least one row satisfies

$$
\left|\sum_{j=1}^{r}b_{ij}\log a_j\right|
>
\exp\!\left(-C\Omega^{1/8}\bigl(\log(B\Omega)\bigr)^{132}\right).
$$

Both independence conditions are over the rationals. The logarithmic
power is deliberately nonoptimal. It is larger than the power in the
classical Loxton–Stewart estimate, but the eighth-root height product is
preserved, and this is enough for the actual Laguerre argument.

The resulting family theorem has no logarithm estimate as a hypothesis:

```lean
Laguerre.exists_containsAlternating_of_irreducible :
  ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
    Irreducible (H n (s : ℚ)) →
    ContainsAlternating (H n (s : ℚ))
```

`ContainsAlternating` concerns the image of the actual Galois action on
the complex roots. The assertion is uniform in the positive integral
parameter, in both even and odd degree. The varying-rank scalar prime
estimate for irreducibility is also proved in
[SlabScalarEstimate](../Laguerre/SlabScalarEstimate.lean).
[TheoremOneOne](../Laguerre/TheoremOneOne.lean) combines the two arguments
to prove the unconditional uniform arithmetic conclusion of Theorem 1.1.

## The general rational theorem

[MultiformRankReduction](../Laguerre/MultiformRankReduction.lean) proves
more than the required eight-form instance. For each pair of ranks
$1\le t\le r$, there is a positive constant $C_{r,t}$ such that
independent positive rational bases and independent integer coefficient
rows satisfy

$$
\max_{1\le i\le t}\left|\sum_{j=1}^{r}b_{ij}\log\alpha_j\right|
>
\exp\!\left(-C_{r,t}\Omega^{1/t}
                 \bigl(\log(B\Omega)\bigr)^{4r}\right).
$$

Here $A_j\ge2$ bounds the logarithmic rational height of
$\alpha_j$, and $B\ge4$ bounds all integer coefficients.
[MultiformSystems](../Laguerre/MultiformSystems.lean) records these data
in `RationalLogSystem`. In particular, the base family itself is part of
the data; the proof does not assume a lower-bound proposition for it.

The proof uses strong induction on the number of bases. Put

$$
R=\Omega^{1/t},\qquad T=\log(B\Omega).
$$

For every nonsquare pair $1\le t<r$, the proved rank-reduction theorem
constructs a constant $K\ge1$. If all forms are at most $\delta$,
where

$$
0\le\delta\le \exp(-KRT^3),
$$

it produces an actual smaller rational system of ranks
$1\le t'\le r'<r$ satisfying

$$
R'\le KRT^2,\qquad T'\le KT,\qquad
\max_i|\Lambda'_i|\le e^{KT}\delta.
$$

[MultiformInduction](../Laguerre/MultiformInduction.lean) proves that
these bounds imply the exponent $4r$. Since $r'<r$, the additional
two powers of $T$ and the exponential coefficient loss are absorbed
at the next rank. The explicit cumulative recursion below supplies one
coefficient for all ranks at most 33, with common exponent $4\cdot33=132$.

## A computable natural coefficient

The rank reduction already has a displayed real constant. The quantitative
continuation replaces its nonintegral primitive-basis factor by

$$
2^{1-\rho}(\rho!)^2r^\rho\le2(\rho!)^2r^\rho.
$$

`shortBasisUniformNat`, `quotientLogEnvelopeNat`, `quotientBudgetNat`, and
`balancedQuotientConstantNat` are natural expressions majorizing their real
counterparts. They give `rankReductionConstantNat r t`. Put

$$
K_r=1+\sum_{t=0}^{r}\operatorname{rankReductionConstantNat}(r,t),
\qquad Q_r=r\,r!+r+2,
$$

and define

$$
C_0=1,\qquad
C_{r+1}=C_r+Q_{r+1}+C_rK_{r+1}^{\,4(r+1)+1}+K_{r+1}+1.
$$

The theorem `multiformCoefficientNat_correct` proves that $C_R$ controls
every $1\le t\le r\le R$, retaining exponent $4r$. Increasing the
exponent gives `rational_multiform_estimate_up_to` with exponent $4R$.
The proof uses the existing `rank_loss_budget` and contains no finite
choice of real coefficients. All definitions of these natural constants
are executable arithmetic, finite sums, factorials, and recursion.

Thus the eight-form constant is the specified natural number $C_{33}$. It is used by the complete [explicit primitivity cutoff](../Laguerre/EffectivePrimitivity.lean) and ultimately by `theoremOneOneCutoff`; the [cutoff proof note](EFFECTIVE_CUTOFF_STATUS.md) records the remaining constituent formulas.

## Construction of the smaller system

### Square systems

When $t=r$, an integer determinant is nonzero and has absolute value
at least one. Cramer's rule expresses a base logarithm in terms of the
forms, with the factorial coefficient bound. At least one height is at
most $\Omega^{1/r}$. The elementary lower bound for the logarithm of
a positive rational number different from one then gives the result.
[MultiformSquareCase](../Laguerre/MultiformSquareCase.lean) proves this
case directly, with constant $r\,r!+r+2$ and only one logarithmic
power before the common exponent is applied.

### An unbalanced height

If one height is larger than the constructed degree scale, it is at
least $R$. Integer row operations eliminate that column and one row.
The surviving rows are proved independent, their coefficients are
bounded by $2B^2$, and their forms by $2B\delta$. Removing the
large height does not increase the geometric mean of the remaining
height product. The one-form case cannot enter this branch.

These statements are proved in
[MultiformColumnReduction](../Laguerre/MultiformColumnReduction.lean)
and [MultiformColumnSystem](../Laguerre/MultiformColumnSystem.lean).

### Balanced heights and an auxiliary polynomial

For the balanced case, all integer parameters are chosen from the input
system. The height scale $H$ and logarithmic scale $h$ satisfy bounds
of the form

$$
h\asymp_{r,t}T,\qquad H^t\asymp_{r,t}\Omega h,
\qquad H\ll_{r,t}RT.
$$

The polynomial has additive-variable degree $Hh$ and torus-variable
degrees $\lfloor H/A_j\rfloor$. A finite-dimensional Siegel argument
constructs a **nonzero integer polynomial**, with a coefficient bound,
whose required mixed derivatives vanish at the initial rational grid.
The dimension inequality is proved using the chosen integer parameters.

[IntegerKernelProjection](../Laguerre/IntegerKernelProjection.lean)
constructs the integer kernel directions and the projected logarithmic
curve by Cramer's rule. The displacement from the actual curve is
bounded by a displayed multiple of $\delta$. Complex interpolation
then propagates the zeros. The proof explicitly checks the derivative
bounds, polynomial coefficient mass, growth on the outer circle, Taylor
errors, and the rational separation bound for a nonzero value.

The zero estimate is applied only after that propagation has been
proved. It supplies a primitive character matrix of rank $r'<r$.
The full-rank possibilities are excluded by the chosen numerical
parameters. A short primitive basis has a controlled product of weighted
row heights. The character restriction has positive defect, and the
defect is at most the original number of forms.

The complete construction is
[MultiformConstruction](../Laguerre/MultiformConstruction.lean), with
the parameter choices in
[MultiformParameterChoice](../Laguerre/MultiformParameterChoice.lean)
and their actual balanced application in
[MultiformBalancedConstruction](../Laguerre/MultiformBalancedConstruction.lean).
No polynomial, propagated vanishing statement, proper subgroup, or
analytic lower bound is left as an argument of the latter theorem.

### Rational characters and quotient forms

The new bases are actual positive rational monomials in the original
bases. Their logarithms are independent, and their rational heights are
bounded by the weighted heights of the character rows. Bounded integer
kernel vectors give independent new coefficient rows. The reconstruction
through the original coefficient matrix is proved explicitly, including
the determinant and coefficient losses.

[MultiformReducedSystem](../Laguerre/MultiformReducedSystem.lean) builds
the system. [MultiformQuotientBudgets](../Laguerre/MultiformQuotientBudgets.lean)
and [MultiformBalancedReduction](../Laguerre/MultiformBalancedReduction.lean)
prove its geometric-height, logarithmic-parameter, and form bounds.
This completes the actual rank reduction used by the induction.

## Why the weaker logarithmic power closes the Galois proof

The existing arithmetic construction reduces a possible irreducible
specialization without alternating containment to an imaginary
two-block witness. Its actual nearby-node system has rank between 9
and 33 and eight independent forms. The common integer denominator is
retained when the new integral-matrix estimate is applied.

Write $L=\log s$ and $u=\log n$. In the remaining window,
$n\le L\le n^7$. The proved estimate, with any fixed exponent
$E$, gives

$$
L^7\le C_1u^{32+8(E+1)}
          \max\{1,L/n\}^8.
$$

Since $L\ge n$, multiply by $n^8$ and cancel $L^7$:

$$
n^8\le C_1u^{32+8(E+1)}L
\le C_1u^{32+8(E+1)}n^7.
$$

Thus $n\le C_1(\log n)^{32+8(E+1)}$, which is impossible for all
sufficiently large $n$. For $E=132$, the exponent is 1096.
[WeakIntegralLogarithms](../Laguerre/WeakIntegralLogarithms.lean) proves
the entire application, including the common-denominator loss and the
eventual inequality. The continuation in
[EffectiveNearbyWindow](../Laguerre/EffectiveNearbyWindow.lean) replaces
this eventuality by the explicit cutoff below.

## Explicit elementary window cutoffs

[EffectiveLogThresholds](../Laguerre/EffectiveLogThresholds.lean) defines

$$
\mathcal T(K,m,d)=3^{\,K(m+1)!d^{m+1}+1}
$$

and proves, for natural $K,m$, positive natural $d$, and
$n\ge\mathcal T(K,m,d)$, that

$$
K(\log n)^m<n^{1/d}.
$$

For a positive natural coefficient $C$ and exponent $E$, put

$$
m=8(E+1),\qquad J=512(C+1)^8\,16^8\,2000^m,
\qquad K=J\,1000^8\,8^m,\qquad P=32+m.
$$

The proved nearby-node cutoff is exactly

$$
N_e=\max\{3^{11},\mathcal T(1,6,1),\mathcal T(K,P,1)\}.
$$

`no_weighted_nearby_of_weak_nat` excludes the actual weighted data whenever
$n\ge N_e$ and $n\le\log s\le n^7$. Its proof derives every elementary
comparison from this threshold; it does not call the earlier qualitative
logarithmic-window theorem. In the actual application,
$C=C_{33}$, $E=132$, $m=1064$, and $P=1096$.

The other window comparison also has a closed natural threshold:

$$
N_h=\max\{3,\mathcal T(128000\cdot2^{128},7,1)\}.
$$

`bakerWustholzWindowThreshold_bounds` proves, for $n\ge N_h$,

$$
(\log n)^6\le n,\qquad
n\le\frac{n^2}{128000\cdot2^{128}(\log n)^7},\qquad
1000n^6\log n\le n^7.
$$

The retained `exists_containsAlternating_of_weak_nat` therefore combines
these two explicit cutoffs with only the following three structural
threshold-producing theorems:

| Threshold | Proved source theorem |
| --- | --- |
| $N_g$: primitive alternating containment | [`exists_primitive_containsAlternating`](../Laguerre/BakerWustholzConsequences.lean) |
| $N_b$: imaginary quadratic two-block reduction and height window | [`exists_imaginary_two_block_obstruction`](../Laguerre/BakerWustholzConsequences.lean) |
| $N_w$: actual nearby-node witness | [`exists_nearbyBlockWitness`](../Laguerre/NearbyBlockWitness.lean) |

The retained assembly has threshold $\max\{N_g,N_b,N_w,N_h,N_e\}$ and remains a proved existential interface. The effective successor uses [EffectiveImaginaryWindow](../Laguerre/EffectiveImaginaryWindow.lean), [EffectivePrimeCounting](../Laguerre/EffectivePrimeCounting.lean), [EffectivePrimitivity](../Laguerre/EffectivePrimitivity.lean), and [EffectivePrimitiveGalois](../Laguerre/EffectivePrimitiveGalois.lean). All structural starting degrees are specified natural expressions. [ExplicitChebyshev](../Laguerre/ExplicitChebyshev.lean) supplies their common numerical prime input, so the final `theorem_one_one_effective` has no additional mathematical premise. The [cutoff proof note](EFFECTIVE_CUTOFF_STATUS.md) gives the complete construction.

## Consequences and scalar completion

The proof also gives the full symmetric action in sufficiently large
degrees two and three modulo four, conditional only on irreducibility. Both arithmetic
conclusions hold unconditionally for $\log s\ge2n\log n$, in every
degree above one threshold. Together with the new square-root lower
region, the intermediate reduction confined any hypothetical failure to
a reducible member in

$$
\frac{\sqrt n\log n}{5000}<\log s<2n\log n.
$$

The separate [scalar descent proof](SCALAR_LOGARITHM_PROOF.md) now excludes
this possibility beyond one absolute degree threshold. Its exponential-rank
constant comes from a different construction: the fixed-rank constants
constructed in this multiform argument are not asserted to have suitable
growth as the rank tends to infinity.

[ExponentialPrimeLogarithms](../Laguerre/ExponentialPrimeLogarithms.lean)
and [ExponentialPrimeConsequences](../Laguerre/ExponentialPrimeConsequences.lean)
prove that the scalar target may use any absolute $C\ge1$ and any
fixed natural exponent $k$:

$$
\log|\Lambda|>
-C^r\left(\prod_{p\in P}\log p\right)
\left(1+\log B+\sum_{p\in P}\log p\right)^k.
$$

The product and the radical-logarithm factor are uniformly subpolynomial
in the radical. The coefficient-logarithm factor is bounded by a
constant times $\sqrt B$, which closes the nearby-integer height
inequality. The conversion is independent of the scalar proof. Its premise
is now supplied, with `k=4`, by
[`Slab.exponential_prime_logarithm_estimate_proved`](../Laguerre/SlabScalarEstimate.lean).
[`theorem_one_one`](../Laguerre/TheoremOneOne.lean) combines both completed
arguments and has no additional mathematical hypothesis.

## Verification

The public analytic and Galois endpoints have passed normal builds on
the pinned Lean 4.33.1/mathlib toolchain. Their actual imported transitive
axiom checks report only `propext`, `Classical.choice`, and `Quot.sound`.
The complete repository-wide gate and independent literal statements
passed; their results are recorded in the [audit report](AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md).
No new logarithmic axiom or admitted proof is used.
