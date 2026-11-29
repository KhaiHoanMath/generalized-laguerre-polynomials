# The proved route through double transitivity and coprime widths

The current [`theorem_one_one_effective`](../Laguerre/TheoremOneOne.lean) proves uniform irreducibility and alternating containment at a specified computable cutoff, with no additional classification or logarithmic-form hypothesis. This note explains the elementary group route that removed classification from the arithmetic proof. Its historical assembly lemmas retain the displayed Matveev and simultaneous logarithm premises; the current endpoint uses the proved weaker estimates described in the [logarithmic review](LOGARITHMIC_INPUT_REVIEW.md) and [explicit-cutoff note](EFFECTIVE_CUTOFF_STATUS.md).

This note records the elementary group and arithmetic arguments that removed the classification premise, including the treatment of the parameter interval that was previously left open.

## 1. Double transitivity and small support

`PrimitiveDoubleTransitive.lean` proves that a doubly transitive group of degree `n`, with minimum nonidentity support `m ≥ 4`, satisfies `n ≤ 6*m`. Its exact counting inequality is

\[
 m(n-m)\le 3\bigl((n-m)+(m-2)(m-1)\bigr).
\]

Minimum support two and three are handled by the proved primitive swap and three-cycle theorems. A doubly transitive group containing a nonidentity permutation supported on at most one tenth of its letters therefore contains the alternating group. The proof follows Schomburg's presentation of Bochert's commutator argument; the code attribution and pinned upstream sources are recorded in [DoubleTransitiveSupport_PROVENANCE](../third_party/DoubleTransitiveSupport_PROVENANCE.md).

The actual inertia construction and the cubic prime-cycle theorem supply arbitrarily small fixed reciprocal support uniformly over all positive integral parameters. Thus `exists_two_pretransitive_containsAlternating` has no classification or logarithmic-form premise.

## 2. Joining two inertia orbits

`PrimitiveTwoOrbitSmallSupport.lean` proves the following elementary statement. Suppose a faithful primitive action contains a nonidentity element moving at most `m` letters. Let a subgroup fix the complement of two finite sets `A` and `B` pointwise and act transitively on each set. If

\[
 m<|A|,\qquad m<|B|,\qquad |A\cup B|+m<n,
\]

then the ambient action is doubly transitive.

The proof has two parts. First, the normal closure of all elements moving at most `m` letters is a nontrivial normal subgroup and hence is transitive. If none of those elements sent a letter of `A` into `B`, consider the set of letters reachable from `A` by one such element. The local subgroup spreads each connection across `A`, while every small-support element fixes some letter of `A`. These observations make the reachable set invariant under the whole normal closure. It contains `A` and avoids the nonempty set `B`, contradicting transitivity.

Second, take a small-support element `g` crossing from `A` into `B`. It fixes at least one letter in each set. The original subgroup and its conjugate by `g` therefore join `A`, `B`, `gA`, and `gB` into a single orbit. Their support lies in

\[
 (A\cup B)\cup g(A\cup B),
\]

whose cardinality is at most `|A ∪ B| + m`. This is a proper transitive packet with at least two letters. Mathlib's proved Jordan fixing-subgroup criterion gives double transitivity.

For a Newton node of width `2P`, where `P` is prime and does not divide the node valuation, each inertia orbit in the packet has at least `P` roots. `TwoOrbitInertiaPackets.lean` proves that the packet is consequently one orbit or precisely two orbits of size `P`. `DoublePrimePacketAlternating.lean` transports the actual packet to the complex roots and applies the preceding argument. The endpoint

`exists_containsAlternating_of_one_or_two_prime_width_node`

has one uniform degree threshold and applies at widths `P` and `2P` whenever

\[
 n<3P,\qquad 100P\le49n.
\]

At width `P`, `PrimePacketCycles.lean` supplies the actual prime cycle and the proved prime-cycle Jordan theorem. At width `2P`, support at most `n/100` fits inside both prime-sized orbits and inside the fixed complement.

Liebeck's general two-orbit theorem is stronger in a different direction: it needs no small-support premise. See Martin W. Liebeck, *Extensions of a theorem of Jordan on primitive permutation groups*, J. Austral. Math. Soc. Series A **34** (1983), 155–171, Theorem 1, [DOI](https://doi.org/10.1017/S1446788700023181). That general theorem has not been imported or assumed. The argument needed here is proved directly with the additional small-support information already available for the Laguerre action.

## 3. The primitive exceptional height cap

For a primitive action without alternating containment, the preceding local result forces `P` to divide every large-prime valuation at both selected nodes of widths `P` and `2P`.

`PrimitiveHeightPrimes.lean` proves that the trimmed interval `(n/3,49n/100]` still meets the same finite allocation budget as the original many-block argument:

\[
 \frac{\pi(n)}7+\frac{n}{1000\log n}
 <\#\{P\text{ prime}:n/3<P\le49n/100\}.
\]

`PrimitiveHeightWitness.lean` therefore constructs the complete paired-node arithmetic witness: at most six assigned exceptional primes and combined cofactor logarithmic height at most `1000 (log n)^2`. Every prime ideal, inertia subgroup, and packet used in that construction belongs to the actual splitting field and root action.

The existing rational Matveev calculation then gives

\[
 \log s\le K(\log n)^9,
 \qquad K=24000\cdot2^{68},
\]

whenever alternating containment fails in a sufficiently large primitive action. The endpoint is `exists_primitive_nonalternating_height_of_matveev`. Its only external input is `MatveevRationalEstimate`.

## 4. Coprime widths and the exact deletion budget

Let

\[
 E=\left\lceil\frac{\log(s+n)}{\log n}\right\rceil.
\]

Every positive valuation at a prime `p > n` is at most `E`. A width `w` coprime to every integer from `1` through `E` consequently has a coprime Newton slope at every such prime dividing its node. Its entire inertia packet is one orbit, so a proper packet upgrades a primitive action to double transitivity.

The remaining issue is to obtain a rough prime at one of those nodes. `CoprimeWidthCriterion.lean` solves exactly the finite counting problem needed here. For a set `W` of proper widths, maximal-valuation deletion removes at most `π(n)` nodes. The retained smooth parts have product dividing `(n−1)!`. Thus a rough-prime node exists whenever

\[
 n\log n < (|W|-\pi(n))\log s.
\]

This inequality is proved as an explicit premise-to-conclusion theorem and is then verified by the two constructions below. No existence of a rough prime is inferred merely from a small upper bound on its possible valuation.

### Primorial widths

Write `Q = primorial(E)`. `PrimorialTotient.lean` proves the elementary bound

\[
 Q^2\le4E\varphi(Q)^2,
 \qquad Q\le2\sqrt E\,\varphi(Q).
\]

For an odd prime `p`, the inequality

\[
 \left(\frac p{p-1}\right)^2\le\frac p{p-2}
\]

is the telescoping mechanism behind the bound. Together with `Q ≤ 4^E` and periodic counting of integers coprime to `Q`, `CoprimeWidthDensity.lean` produces widths in `[2,n/2]` with

\[
 n\le32\sqrt E\,|W|
\]

whenever `n ≥ 8`, `E ≥ 1`, and `E ≤ (log n)/100`. `PolylogWidthMass.lean` verifies the required logarithmic mass for `E ≥ 100000000`. The bounded range of `E` is handled by the already proved fixed-polynomial parameter theorem.

### Semiprime widths

For larger `E`, choose primes `q` in `(n^a,n^{1/4}]` and partner primes

\[
 \frac{n}{4q}<p\le\frac{n}{2q}.
\]

The products `pq` are proper widths, and `p > q` for sufficiently large `n`. Different smaller prime factors give disjoint products. The uniform partner-prime count and Abel summation show that choosing a sufficiently small fixed positive `a` gives an arbitrarily large prescribed constant `C` in

\[
 |W|\ge C\frac n{\log n}.
\]

Every prime factor of each selected width exceeds `n^a`. The construction therefore avoids every exponent `E ≤ n^a`. `SemiprimeWidthCounting.lean` also exports the convenient consequence that it avoids all `E ≤ (log n)^k`, for every fixed natural `k`, after one degree threshold.

The subtraction of `π(n)` is essential: a positive constant smaller than one in this width count would not suffice for the deletion argument. The proved assembly uses `C = 1000` and verifies the mass inequality in `PolylogWidthMass.lean`.

## 5. Unconditional parameter ranges

`PolylogParameterArithmetic.lean` combines the fixed-polynomial, primorial, and semiprime branches. Its endpoint

`exists_polylog_parameter_arithmetic`

proves irreducibility and actual alternating containment, with one degree threshold, for every positive integer parameter satisfying

\[
 \log s\le(\log n)^6.
\]

`SmallPowerParameterArithmetic.lean` strengthens this to one fixed positive power of the degree:

\[
 \exists\varepsilon>0\;\exists N\;\forall n\ge N\;\forall s>0,
 \quad \log s\le n^\varepsilon
 \Longrightarrow
 H_{n,s}\text{ irreducible and }A_n\le G_{n,s}.
\]

This uses the same fixed-power semiprime construction, with `ε` chosen smaller than both its exponent cutoff and the existing unconditional irreducibility/primitivity exponent. Both endpoints are unconditional. The earlier fixed-polynomial and least-common-multiple ranges remain useful concrete special cases.

The final extension reaches the entire previously proved irreducibility range. `SemiprimeEighthWidths.lean` fixes the smaller-prime interval to `(n^(1/8),n^(1/4)]` and obtains at least `n/(1000 log n)` composite widths whose prime factors all exceed `n^(1/8)`. `PrimeSemiprimeWidths.lean` adds every prime width strictly between `n^(1/8)` and `n`. The two families are disjoint. The omitted small primes and the endpoint cost at most `n^(1/8)+2`, so the union satisfies

\[
 |W|-\pi(n)\ge\frac{n}{2000\log n}
\]

eventually. This proves a positive surplus after the full deletion cost has been paid. Above the already proved `n^ε` lower branch, `log s` eventually dominates every fixed multiple of `(log n)^2`, so the surplus satisfies the strict mass inequality. The ceiling exponent remains at most `n^(1/8)` throughout this range.

Consequently `SubexponentialParameterArithmetic.lean` proves the unconditional endpoint

\[
 \exists N\;\forall n\ge N\;\forall s>0,
 \quad \log s<n^{1/8}
 \Longrightarrow
 H_{n,s}\text{ irreducible and }A_n\le G_{n,s}.
\]

The exported theorem is `exists_subexponential_parameter_arithmetic`; the actual normalized Padé polynomials inherit the same range in `padeTable_subexponential_parameter_arithmetic`. The inequality at the eighth-root boundary is strict, matching the proved irreducibility theorem. These remain existential uniform degree thresholds; the code does not supply a practical numerical cutoff.

## 6. Historical assemblies after removing classification

`PrimitiveMatveev.lean` applies the unconditional power range to the primitive exceptional cap. Every fixed multiple of `(log n)^9` is eventually below `n^ε`. Hence `exists_primitive_containsAlternating_of_matveev` needs the rational Matveev estimate alone. The odd-degree two-block obstruction then gives `odd_degree_uniform_from_matveev` and its normalized Padé counterparts with the same single external input.

For arbitrary degree, `HighParameterAlternating.lean` proves alternating containment for all `log s ≥ (log n)^6`, with no upper parameter bound, from the rational Matveev and simultaneous rational logarithm inputs. Primitive actions are placed in the existing nearby-node window by the primitive cap. Nonprimitive actions are reduced to two blocks and then bounded by the proved real or imaginary quadratic block estimates. The simultaneous nearby-node theorem excludes that window.

`MainLogarithmic.lean` combines the unconditional lower range with this complementary upper range. Its `uniform_from_two_logarithmic_estimates` proves the unrestricted `UniformFrom` conclusion from precisely the two displayed logarithmic estimates.

The legacy `InnerSoclePrimitiveClassification` statement itself remains unproved. It is available as a premise of the older classification route and is not a dependency of the current effective theorem. The historical Matveev and sharper simultaneous signatures also retain their explicit hypotheses. Separate proved scalar and simultaneous estimates discharge all logarithmic inputs needed by the current theorem; the audit of the older conditional interfaces alone would not establish that fact. The [current public contracts](Statements.lean) independently check the unrestricted effective endpoint.
