# Arithmetic refinements: prime rank, factor degrees, and integral logarithmic coordinates

These results strengthen the formal restrictions on a possible exception to
Theorem 1.1. They do **not** complete its unrestricted Lean proof. The remaining
analytic inputs are the varying-rank prime estimate and the nonsquare eight-form
simultaneous estimate. The effective uniform cutoff and full Galois exception
enumeration also remain unfinished.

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

## 4. Verification and source checks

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
