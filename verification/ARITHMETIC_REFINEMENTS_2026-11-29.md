# Arithmetic refinements and uniform Appell trace separation

**Historical snapshot (an earlier stage of 2026-11-29).** The status statements below describe that earlier development. The unrestricted effective Theorem 1.1 is now proved by [`theorem_one_one_effective`](../Laguerre/TheoremOneOne.lean), with a specified computable cutoff and no additional logarithmic or classification premise. See the [current proof map](PROOF_MAP.md) and [completed verification report](AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md). The full arithmetic Runge and Galois-exception construction remains separate unfinished work.

These results strengthen the formal restrictions on a possible exception to
Theorem 1.1. They do **not** complete its unrestricted Lean proof. The remaining
analytic inputs are the varying-rank prime estimate and the nonsquare eight-form
simultaneous estimate. The effective uniform cutoff and full Galois exception
enumeration also remain unfinished.
Section 6 completes the separate Appell parameter-degree calculation and
proves uniform four-fiber separation through the explicit scale `n^(1/3472)`.

## 1. A reducible example must have growing prime rank

[PrimeRankConstants.lean](../Laguerre/PrimeRankConstants.lean) retains the
rank dependence of the complete Baker–Wüstholz theorem. Its explicit positive
coefficient `C_R = boundedRankBWConstant R` satisfies

$$
C_R\le (64(R+2))^{5(R+2)}
       \le \exp(40(R+2)\log(R+2)).
$$

[BoundedPrimeLogarithms.lean](../Laguerre/BoundedPrimeLogarithms.lean)
specializes the actual proved number-field theorem, rather than accepting it
as an additional hypothesis. For positive integers `x,h`, writing
`r=ω(x(x+h))`, it proves the exact nearby-integer inequality

$$
\log x\le 2\log h+2+
8\left(C_r\prod_{p\mid x(x+h)}64\log p\right)^2.
$$

For each fixed `η>0`, the already proved prime-product estimate bounds the
product by `C_η rad(x(x+h))^η`, with `C_η` independent of both the integers
and the number of distinct primes. Thus the new result gives a uniform
nearby-height bound whenever the rank is bounded, while keeping the cost of
that rank explicit.

The sharper application permits the rank itself to grow. If

$$
4096(r+2)\log(r+2)\le\log n,
$$

then `C_r²≤n^(1/32)`. With `η=1/384` and the four-fiber radical bound
`rad((s+i)(s+j))<n⁶`, the remaining radical contribution is at most
`n^(1/32)`. The resulting `n^(1/16)` bound, multiplied by one absolute
constant, is eventually smaller than `n^(1/8)`. The completed tangent,
Farey, and small-parameter arguments then prove irreducibility.

Consequently [BoundedPrimeIrreducibility.lean](../Laguerre/BoundedPrimeIrreducibility.lean)
proves the following with **one absolute degree threshold**:

> If `H n s` is reducible, every pair `0≤i<j≤3` satisfying
> `rad((s+i)(s+j))<n⁶` must have
> `log n<4096(r+2)log(r+2)`, where `r=ω((s+i)(s+j))`.

The existing four-fiber theorem supplies at least one such pair. The public
endpoints are `exists_reducible_four_fiber_rank_lower_bound` and
`exists_reducible_four_fiber_growing_rank`. The fixed-rank versions
`exists_irreducible_of_bounded_four_fiber_rank` and
`exists_reducible_four_fiber_rank_gt` are also available.

This identifies a necessary rank growth of order at least
`log n/log log n`. It does not exclude all possible ranks. Matveev's
rank-exponential bound is still stronger in the way needed by the unrestricted
radical argument; the existence of a fixed-rank Baker–Wüstholz theorem alone
does not remove that distinction.

[SmallPrimeSupport.lean](../Laguerre/SmallPrimeSupport.lean) sharpens the
location of this rank. For positive `k`, if `n≥2` and `rad(k)<n^m`, fewer than
`m` distinct prime divisors of `k` can be at least `n`: their product is
at least `n` to the power of their number and divides the radical. In the
four-fiber application there are at most five such primes. If

$$
q=\#\{p\mid(s+i)(s+j):p<n\},
$$

then the actual pair additionally satisfies

$$
\log n<4096(q+7)\log(q+7).
$$

Thus the growing support necessarily comes from primes smaller than the
degree. The endpoint `exists_reducible_four_fiber_small_prime_rank`
includes the small radical, the upper bound five, and this inequality in
one witness. A stronger endpoint again applies to every eligible pair.

There is also a positive arithmetic criterion. For each fixed `R`, if
every eligible pair among `s,s+1,s+2,s+3` has at most `R` prime divisors,
then the fixed-rank irreducibility theorem applies beyond `N(R)`.
Combining it with the proved odd-degree Galois theorem gives
`exists_odd_arithmetic_of_bounded_four_fiber_rank`: both arithmetic
conclusions hold in odd degree. In degree `3 (mod 4)`,
`exists_symmetric_three_mod_four_of_bounded_four_fiber_rank` gives the
full symmetric action. These are unconditional finite-support criteria;
the threshold depends on the prescribed `R`.

## 2. The reduced denominator of a factor degree matters

Let `f` be a proper monic rational factor of `H n s`, let `d=deg f`, and put

$$
x=\frac dn=\frac ab,\qquad \gcd(a,b)=1,\qquad
A=\frac{\log(s+n)}{\log n}.
$$

The hypotheses in this section are `n≥2`, `s>0`, `log n≥10000`, and
`s≥n^(5/2)`. They appear explicitly in every actual-factor theorem. No
irreducibility or transcendence premise is supplied.

An admissible local occupation `k/N` satisfies `N|ke`, where `e≤A` is the
positive large-prime valuation. Its reduced denominator is at most `e`.
If `b` does not divide `N`, the fraction `k/N` cannot equal `a/b`. The
integral cross-determinant therefore gives the exact gap

$$
\left|\frac{k}{N}-\frac ab\right|\ge\frac1{bA}.
$$

[RationalDensityEnergy.lean](../Laguerre/RationalDensityEnergy.lean)
chooses more than `7n/16−2` widths not divisible by `b`, each at least
`n/8`. The existing maximal-valuation deletion retains rough logarithmic
mass greater than `(n/50)log s`. The total packet energy is consequently
greater than

$$
\frac{n^2}{400b^2A^2}\log s.
$$

The actual factor's adelic charge matrix gives the strict upper bound
`3nx(1−x)log s`. Cancelling positive factors yields

$$
\boxed{n<1200a(b-a)A^2.}
$$

[FactorDegreeDenominator.lean](../Laguerre/FactorDegreeDenominator.lean)
constructs the splitting field and canonical prime norms internally, supplies
every occupation and energy premise, and exports this as
`factor_rational_density_bound`. Since `4a(b−a)≤b²`, it also proves

$$
n<300b^2A^2,
\qquad
\boxed{\gcd(d,n)^2<300nA^2.}
$$

The second conclusion, `factor_degree_gcd_bound`, requires no reduced
fraction from the caller. For `d=n/2`, the exact numerator-dependent
inequality gives `n<1200A²`. Thus
`no_half_degree_factor_of_height` excludes a half-degree factor throughout
the closed region `1200A²≤n`, under the stated large-parameter hypotheses.
This excludes a particular factor shape and does not prove full
irreducibility in that region.

## 3. Integer coefficient matrices suffice

The logarithmic bases in the actual nearby-node construction are already
positive integers. Previously its simultaneous estimate allowed rational
coefficient matrices. [IntegralSimultaneousLogarithms.lean](../Laguerre/IntegralSimultaneousLogarithms.lean)
proves both directions between existence of one absolute coefficient for
the rational-matrix estimate and existence of one for integer matrices.

For a rational row with `r≤33` columns and entry heights at most `B`, let
`q` be the product of its reduced denominators. Then `0<q≤B^r`, and each
integer coefficient after clearing denominators has absolute value at most
`B^r`. Nonzero row scaling preserves linear independence over `ℚ`.
Accounting for the denominator and the logarithmic coefficient bound gives
the general transfer

$$
K\longmapsto 33K+33\qquad(K\ge0).
$$

The actual Laguerre data permit a sharper transfer.
[NearbyIntegralLogarithms.lean](../Laguerre/NearbyIntegralLogarithms.lean)
retains the nonzero determinant `D` from the bounded-coordinate construction.
The same determinant clears **every** entry in all eight rows, and both
`|D|` and the uncancelled integer numerators satisfy the original bound
`B=nearbyCoefficientHeight n s`. The selected basis, its independence, and
the lower rank bound `9≤r` are all preserved.

Writing `T=(Ω log Ω)^(1/8)`, the height floors imply `T≥1`. The cost of
dividing by `|D|≤B` is absorbed because

$$
B\exp(-(K+1)T\log(B\Omega))
\le \exp(-KT\log(B\Omega)).
$$

Thus the actual transfer costs only `K+1`. The public witness is
`WeightedNearbyPowerData.exists_simultaneousData_common_denominator`;
`weightedNearbyPowerEstimate_of_integral` supplies the required weighted
power estimate from the remaining integer-matrix hypothesis.

[IntegralLogarithmConsequences.lean](../Laguerre/IntegralLogarithmConsequences.lean)
exports `uniform_from_prime_and_integral` and
`padeTable_uniform_from_prime_and_integral`. They take an arbitrary real
coefficient `K`, enlarging it internally to a nonnegative one. Their
unrestricted conclusions retain the same degree/parameter quantifier order
and the actual Padé normalizations.

## 4. Nine large logarithms are independent modulo the small logarithms

The actual nearby-node data have a reference node `a₀`, eight extracted
roots `γᵢ`, and at most 24 cofactor and exceptional-prime bases. Let `S`
be the rational span of the logarithms of those small bases.
[NearbyQuotientRank.lean](../Laguerre/NearbyQuotientRank.lean) proves,
with one absolute degree threshold, that

$$
[\log a_0],[\log\gamma_1],\ldots,[\log\gamma_8]
\quad\text{are linearly independent over }\mathbb Q
\text{ in }\mathbb R/S
$$

whenever `n≤L=log s≤n⁷` and the cofactor budget is `1000(log n)²`.
This is a literal `LinearIndependent` statement in a quotient vector space.
No logarithmic estimate is a premise of the public theorem.

[BoundedLogRelations.lean](../Laguerre/BoundedLogRelations.lean) first
shows that a rational relation nonzero at a specified original coordinate
has an integral relation nonzero at the same coordinate, with a uniform
determinant bound. This avoids losing the relevant large base during a
choice of dependence. Applied to the full powers, it gives coefficients
bounded by `V=34(132L)³³`.

Write the eight small forms as `Λᵢ=pᵢ log γᵢ+sᵢ−log a₀`, where `sᵢ`
is the corresponding small-log combination. For a mixed relation with
large coefficients `v₀,v₁,…,v₈`, put `U=v₀+Σvᵢ`.
[NearbyRelationElimination.lean](../Laguerre/NearbyRelationElimination.lean)
treats both cases. If `U=0`, a nonzero combination of the `Λᵢ` uses only
small bases. If `U≠0`, a suitable combination
`UΛⱼ−ΣvᵢΛᵢ` uses at most one extracted root and the small bases.
Independence of the original eight forms supplies nonvanishing. In both
cases the resulting coefficients are at most `18nV`, and the form has
absolute value at most `80Vn/s`.

The actual proved rank-25 scalar Baker–Wüstholz estimate applies. Its
one large height is `O(L/n)` and its other heights have logarithmic size.
Writing `u=log n`, `H=1000u²`, and
`C₂₅=boundedRankBWConstant 25`, the resulting inequality is

$$
L<5000u+20000C_{25}H^8u^{17}\max(1,L/n).
$$

On `L≥n`, the maximum is `L/n`. After one threshold, each term on the
right is at most half of `L`, contradicting the strict inequality. The
proof checks this threshold using `u³³=o(n)` and retains uniformity over
the parameter, the nearby data, and every proposed rational relation.
Nonzero width scaling then passes from the full powers to the raw roots.

[ArithmeticRankObstructions.lean](../Laguerre/ArithmeticRankObstructions.lean)
connects the result to an actual surviving root-block system. The previous
window `Q(n)<log s<1000n⁶log n` eventually lies inside `n≤log s≤n⁷`, and
the existing nearby-block theorem constructs the required witness. The
combined endpoint `exists_arithmetic_counterexample_rank_obstructions`
attaches this quotient independence to the imaginary-block alternative
and the small-prime-rank bound to the reducible alternative.

The independent quotient case remains. This argument does not prove the
general nonsquare simultaneous estimate or unrestricted Theorem 1.1.

## 5. Exact symmetric action in the negative-sign degree classes

[PositiveDiscriminant.lean](../Laguerre/PositiveDiscriminant.lean) retains
the sign in Schur's discriminant formula. For positive rational `s`, all
product factors apart from `(-1)^(n(n-1)/2)` are positive. The triangular
exponent is odd when `n≡2` or `3 (mod 4)`. Hence the discriminant is
negative and is not a rational square in those degrees.

The existing Vandermonde and fixed-field proof identifies a square
discriminant with containment of the actual Galois image in the alternating
group. Together with a supplied alternating-containment conclusion, the
image is exactly the alternating group in the square case and the full
symmetric group in the nonsquare case. The new specialization exposes
this dichotomy for the actual Laguerre polynomial.

The full symmetric conclusion is therefore unconditional in both degree
classes throughout the proved fourth-root region. For arbitrary positive
integral parameters in degree `3 (mod 4)`, only the prime estimate remains;
the already proved odd-degree argument supplies alternating containment.
In degree `2 (mod 4)`, the general unrestricted endpoint retains both
analytic inputs. These group refinements do not enlarge the proved
irreducibility region.

## 6. Appell trace separation has the explicit scale exponent 1/3472

[PolynomialScaleSeparation.lean](../Laguerre/PolynomialScaleSeparation.lean)
proves a general fact for `P∈ℤ[c][N]`. There are a positive integer
coefficient budget `C` and a natural degree budget `K` such that every
coefficient of `P(N,c)`, considered as a polynomial in `N`, has absolute
value at most `Cc^K` whenever `c≥1`. Both budgets are constructed from
finite sums of the original coefficients and their degrees.

For a supplied positive degree bound `K`, choose `η=1/(2K)`. If
`c≤n^η`, every specialized coefficient is at most `C√n`. Whenever
the specialized polynomial is nonzero, its leading
coefficient is a nonzero integer and has absolute value at least one.
Cauchy's bound would therefore put any root at `N=n` below `C√n+1`.
For `n>(C+2)²` that is impossible. This argument is uniform in `c` and
tolerates every possible drop in specialization degree.

[AppellParameterDegrees.lean](../Laguerre/AppellParameterDegrees.lean)
proves the residual and Sylvester parameter-degree bounds.
For every commutative coefficient ring and every size parameter `N`,
the coefficient of `X^k` in the residual has `c`-degree at most `2m-k`.
For arbitrary polynomials `f,g` with coefficient-degree bounds `df,dg`,
the fixed-size Sylvester determinant satisfies

$$
\deg_c\operatorname{Res}_{m,n}(f,g)\le m\,dg+n\,df.
$$

The determinant proof adds column-wise polynomial degree bounds and
allows specialization degree drops.

[AppellReciprocity.lean](../Laguerre/AppellReciprocity.lean) proves the
proper-trace coefficient bounds. Interchanging the two residual summation
indices shows that replacing `c` by `c⁻¹` and scaling every root by `c`
recovers the original residual. Subset sums scale with the roots. The
proof uses multisets, so every subset is retained with its multiplicity;
removing the empty and full subsets is justified even when their sums
coincide. The resulting proper trace commutes with root scaling.

After substituting `Z=(c+1)aX`, the proper trace has reciprocal weight
`D=2^(2m)-2`. Each of its coefficient polynomials `P(c)` satisfies
`P(c)=c^D P(c⁻¹)` for every nonzero field element `c`. If `e=deg P`,
the reverse-polynomial identity gives

$$
P(c)c^e=c^D P^{\mathrm{rev}}(c).
$$

Over an infinite field this is a polynomial identity, and comparison of
degrees yields `2e≤D+e`, hence `e≤D`. Descent through an injective
fraction-field map gives the result over every characteristic-zero
integral domain. In the actual two traces, `m=2,3`, so the bounds are
`14,62`. Their Sylvester determinant therefore has parameter degree
`14·62+62·14=1736`, with no degree premise supplied by the caller.

[AppellBivariateDegrees.lean](../Laguerre/AppellBivariateDegrees.lean)
uses coefficient transposition under variable swapping to put this bound
in the variable order needed for Cauchy's argument.
[AppellUniformScales.lean](../Laguerre/AppellUniformScales.lean) then
applies the exact `1/(2K)` bound separately to the two obstruction
determinants, with `K=1736`. The existing test at degree eleven makes each
specialization nonzero outside `Appell.exceptionalScales`. Taking the
larger threshold gives simultaneous nonvanishing throughout
`2≤c≤n^(1/3472)` outside that finite exceptional set.

The exported `Appell.eventually_four_fibers_explicit_scale` has one
threshold independent of the scale and both rational parameters. It
supplies two nonzero fiber evaluations for every rational centered trace
`z` and every rational `0<d<n`. The existential-exponent interfaces remain
available as direct corollaries. The convolution root-strip theorem and
the full two-scale Appell irreducibility theorem remain separate tasks;
the reciprocal degree calculation and numerical scale exponent are complete.

## 7. Verification and source checks

Run `bash verification/check.sh --fetch-cache`. The new modules are included
in the umbrella library, the independent public theorem contracts in
[Statements.lean](Statements.lean), and the transitive declaration audit.
The audit permits only `propext`, `Classical.choice`, and `Quot.sound`.
None of these additions introduces `sorry`, a mathematical axiom, or a
kernel-checking override.

The previous published CI run aborted in `BakerWustholz.BWPublic010` at
Lean's configured 3600 MB limit. The sequential vendor allowance is now
4800 MB; proof-source hashes and historical timing records are preserved.
See the [vendor build record](../BakerWustholz/README.md) and
[verification guide](README.md) for build outcomes.

The source checks distinguish the two remaining estimates:

* [E. M. Matveev, Corollary 2.3](https://www.mathnet.ru/eng/im314),
  *Izvestiya: Mathematics* **64** (2000), 1217–1269, gives the additive-log
  estimate with the admissible coefficient `2^(6r+20)`. The coefficient
  maximum may be used as its `B*`. The current prime statement matches that
  source.
* [C. L. Stewart, Lemma 1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf),
  *Acta Arithmetica* **133** (2008), 97–108, states the simultaneous
  estimate with multiplicatively independent bases, full row rank, and
  the height-product root. Its cited source is J. H. Loxton,
  *Some problems involving powers of integers*, *Acta Arithmetica*
  **46** (1986), 113–123, Theorem 4. A complete Lean proof of that
  simultaneous estimate has not been supplied here.
