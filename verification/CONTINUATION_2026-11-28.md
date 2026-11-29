# Continuation: complete root-modulus theorem and classification-free arithmetic reductions

**Historical snapshot (2026-11-28).** The status statements below describe that earlier development. The unrestricted effective Theorem 1.1 is now proved by [`theorem_one_one_effective`](../Laguerre/TheoremOneOne.lean), with a specified computable cutoff and no additional logarithmic or classification premise. See the [current proof map](PROOF_MAP.md) and [completed verification report](AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md). The full arithmetic Runge and Galois-exception construction remains separate unfinished work.

## Status at this snapshot

The strongest unrestricted arithmetic endpoint is now
[`uniform_from_two_logarithmic_estimates`](../Laguerre/MainLogarithmic.lean):

```lean
(hMat : MatveevRationalEstimate)
(hSL : SimultaneousRationalLogarithmLowerBound) :
  ∃ N : ℕ, UniformFrom N
```

**Theorem 1.1 remains conditional on these two unformalized logarithmic-form
estimates.** Finite-group classification and Hermite odd-jet surjectivity are
no longer hypotheses. The conclusion quantifies over every degree above one
threshold and every positive integral parameter, using the actual complex-root
Galois action. The same two-input endpoint is supplied for both normalized
Padé polynomials.

**Theorem 1.3 is proved in every degree at least two.**
[`root_modulus_theorem`](../Laguerre/RootModulusMain.lean) takes only continuity
and the actual root equations for a positive-axis branch. It constructs the
unique finite positive absolutely continuous representing measure on `[0,n−1]`,
exposes the Hermite root matching at infinity, identifies the exact mass, and
proves smoothness and every strict derivative sign.

The odd-degree arithmetic theorem now needs rational Matveev alone; see
[`PrimitiveMatveev.lean`](../Laguerre/PrimitiveMatveev.lean). The unrestricted
threshold has not been converted into a complete executable cutoff. The full
Galois exceptional-pair enumeration still needs effective Runge theory. An axiom
audit proves trust in the formal implications, not their unsupplied premises.

## 1. The odd Hermite jet rank is proved

The new theorem

```lean
Laguerre.hermiteOddJetSurjectivity : HermiteOddJetSurjectivity
```

proves the original rank assertion with its full quantifiers: every even degree
`n=2b≥4`, every complete injective Hermite root family, every corresponding actual
analytic branch family, and every system of common polynomial representatives
satisfying the stated evaluation and degree conditions. It does not replace the
matrix by another matrix, or assume that a hypothetical annihilator is already
represented by a rational function.

The proof uses finite trace duality and a symmetric ordered-pair product. A
[detailed proof note](HERMITE_JET_PROOF.md) includes the exact finite indices,
parity arguments, coefficient support and degree comparisons. The main steps are:

1. Normalize the actual Taylor representatives by the already proved common
   denominator. Enlarge the odd coefficient matrix to include the even rows.
2. Identify a unit triangular block in the primal matrix. Construct the
   complementary dual block explicitly from Euler interpolation sums
   `Σ ζ_i^m/h_n′(ζ_i)`. The monic recurrence bounds all higher formal moments.
3. Reconstruct every left annihilator from complementary-row coordinates.
   A nonzero coordinate vector gives a nonzero polynomial `W(Z,S)` with root
   degree below `n` and weighted degree at most `n−2`.
4. Use actual opposite-branch reflection and the zero even rows to obtain
   divisibility by `v^(D+3)` for every opposite-pair numerator, where `D=2n²`.
   The opposite-root permutation is fixed-point-free because zero is not a
   root of the even Hermite polynomial.
5. Form the product of all ordered off-diagonal pair numerators. The symmetric
   polynomial theorem expresses this as a genuine polynomial in `S`. It is
   nonzero: the already proved generic doubly transitive action transports a
   single opposite ratio pair to every pair, and three distinct indices would
   force every ratio to vanish, contradicting `W≠0` and `deg_X W<n`.
6. Under the exact substitution `S=v⁻²`, the product clears by
   `v^((2n−3)n(n−1))`. Its `n` designated opposite ordered pairs would force
   divisibility by `v^(n(2n²+3))`. These exponents differ by `5n²>0`. A nonzero
   polynomial in `v⁻²` has a nonzero coefficient at a nonpositive even exponent,
   so it cannot have positive Laurent order. This contradiction proves rank.

The argument constructs its generic splitting field internally. The Laurent
specialization is used through a universal symmetric identity; it need not be
presented as a finite Galois extension. The generic Galois theorem used here is
proved in the repository and is independent of the remaining classification
for specialized primitive groups.

### Quantitative consequence

The original bounded-lifting argument now receives an actual proof of rank:

```lean
Laguerre.coarseIntegralHermiteJetInterpolation :
  CoarseIntegralHermiteJetInterpolation
```

Together with the existing analytic and integral construction, it supplies:

| Quantity | Proved bound or identity |
| --- | --- |
| Common disk | `|v|<1/(n+1)` |
| Common Taylor denominator | `q=(n!)^(4n²+2)` |
| Integral representative coefficients | At most `exp(8n³ log n)` |
| Integral matrix lifts | `AV=qcI`, with one common nonzero integer `c` |
| Lift coefficient budget | At most `exp(11n⁶ log n)` |
| Exported integral jet coefficient budget | At most `exp(80n⁶ log n)` |
| Actual imaginary quadratic block height | `log s<1000n⁶ log n` |

The last conclusion is
`RootBlock.imaginary_block_height_sixth` in
[MainProvedJets.lean](../Laguerre/MainProvedJets.lean). Its hypotheses concern the
actual positive integral specialization, irreducibility, a block with exactly
two translates, and absence of a real embedding. It has no rank or analytic-jet
premise. The sixth-power budget fits the already proved nearby-node window
`log s≤n⁷` for sufficiently large degree. The manuscript's sharper fourth-power
height budget remains a separate, stronger numerical assertion; it is not
claimed by this construction.

## 2. Retained classification route: reduction to a simple socle

[PrimitiveSocleCoordinates.lean](../Laguerre/PrimitiveSocleCoordinates.lean)
and [PrimitiveSocleProduct.lean](../Laguerre/PrimitiveSocleProduct.lean) supply
literal factor, stabilizer and Cartesian coordinates for the minimal normal
subgroup. The stabilizer maximality used is that of the ambient primitive group;
the proof does not assume that the socle action is itself primitive.

[PrimitiveAlmostSimple.lean](../Laguerre/PrimitiveAlmostSimple.lean) proves the
four alternatives for an arbitrary finite faithful primitive action: a regular
normal subgroup, a literal diagonal model, a literal Cartesian model, or a
nonabelian simple normal subgroup with trivial centralizer. The family-specific
exclusions already proved in the repository force the last alternative in the
range where it is needed. No classification of finite simple groups is used in
this structural reduction.

[PrimitiveSocleInnerWitness.lean](../Laguerre/PrimitiveSocleInnerWitness.lean)
places an actual nonidentity small-support element inside the simple socle.
Triviality of the centralizer supplies a nontrivial commutator; its support is
at most twice the original support. A suitable power has prime order and no
larger support. The previously proved family witness has arbitrarily small fixed
relative support, so it supplies fixed-point ratio at least `4/5` after this
loss.

The remaining proposition `InnerSoclePrimitiveClassification` asks for the
classification consequence only in this setting. It is strictly a remaining
input: the socle construction does not classify its possible nonabelian simple
groups or all their primitive actions. The original Burness–Guralnick input
implies the new one, and every theorem uses an explicit proof argument.

The coordinate arguments adapted from existing Lean developments have
[exact pinned provenance and retained licenses](../third_party/SocleProduct_PROVENANCE.md).

## 3. Unconditional arithmetic from coprime widths

There are now two complementary counting constructions. Let
`E=ceil(log(s+n)/log n)`. Every positive valuation at a prime `p>n` of any
node `s+j`, `j<n`, is at most `E`.

For bounded `E`, the fixed-polynomial theorem applies. For
`1≤E≤log n/100`, [PrimorialTotient](../Laguerre/PrimorialTotient.lean) proves
`primorial(E)≤2 sqrt(E) φ(primorial(E))` by an elementary odd-integer product
comparison. [CoprimeWidthDensity](../Laguerre/CoprimeWidthDensity.lean) counts
complete residue periods and supplies proper widths with
`n≤32 sqrt(E) card(W)`, all coprime to every positive exponent at most `E`.
For larger `E` below any fixed logarithmic power,
[SemiprimeWidthCounting](../Laguerre/SemiprimeWidthCounting.lean) supplies
arbitrarily large fixed multiples of `n/log n` distinct proper widths. Their
prime factors exceed a fixed positive power of `n`, hence exceed `E`.

Maximal-valuation deletion removes at most `π(n)` nodes. The strict inequality

\[
 n\log n < (|W|-\pi(n))\log s
\]

forces an actual prime `p>n` at a retained node. The Newton packet width is
coprime to its actual valuation, so the proved inertia orbit-divisibility
forces the entire packet to be transitive. The complementary roots are fixed.
Jordan's fixing-subgroup theorem gives double transitivity; the elementary
small-support theorem then gives alternating containment.

[PolylogParameterArithmetic](../Laguerre/PolylogParameterArithmetic.lean)
assembles this into a single unconditional threshold for
`log s≤(log n)^6`. [SmallPowerParameterArithmetic](../Laguerre/SmallPowerParameterArithmetic.lean)
strengthens it to `log s≤n^ε` for one absolute `ε>0`. The constants are chosen
before both `n` and `s`; the proof uses the already proved subexponential
irreducibility and primitivity to supply the required group hypotheses.
See [the detailed proof note](SMALL_POWER_PARAMETER_PROOF.md).

The subsequent [prime–semiprime refinement](SUBEXPONENTIAL_PARAMETER_PROOF.md)
adds all prime widths between `n^(1/8)` and `n`, excluding `n` itself.
Their loss from `π(n)` is at most `n^(1/8)+2`; they are disjoint from the
semiprime widths. The resulting union has a surplus of `n/(2000 log n)`
over the exact deletion budget. [SubexponentialParameterArithmetic](../Laguerre/SubexponentialParameterArithmetic.lean)
therefore proves both arithmetic conclusions for every positive integral
parameter with `log s<n^(1/8)`, with one absolute degree threshold and no
external mathematical inputs.

The separate lcm progression argument is also complete. In
[UniformParameterArithmetic](../Laguerre/UniformParameterArithmetic.lean), one
threshold works for all `n,s,A` satisfying `0<s≤n^A` and
`96000 lcm(1,…,A+2)≤log n`. The elementary Chebyshev bound
`log lcm(1,…,a)≤7a` gives `s≤n^(log log n/14)`. This also proves the stronger
linear factorial-budget version, replacing the earlier proposed fourth-power
budget. The new counting route proves larger regions, but the explicit lcm
interface remains independently useful.

## 4. The two-orbit obstruction is proved directly

[PrimitiveTwoOrbitSmallSupport](../Laguerre/PrimitiveTwoOrbitSmallSupport.lean)
proves the particular two-orbit implication needed by the arithmetic argument.
A primitive group with a subgroup transitive on two disjoint `P`-element
packets, fixing their complement, and a nonidentity element of sufficiently
small support is doubly transitive. A nontrivial normal-closure argument finds
a small element crossing the packets; a conjugate-support argument and the
proved Jordan theorem finish the proof. No general two-orbit classification
theorem is assumed.

[DoublePrimePacketAlternating](../Laguerre/DoublePrimePacketAlternating.lean)
constructs the actual one-or-two-orbit inertia packets. Failure of alternating
containment forces valuation divisibility by `P` at widths `P` and `2P` for
`P` in `(n/3,49n/100]`. The trimmed interval still meets the allocation budget.
[PrimitiveHeight](../Laguerre/PrimitiveHeight.lean) consequently supplies the
primitive Matveev height cap. [HighParameterAlternating](../Laguerre/HighParameterAlternating.lean)
combines it with the actual two-block, real quadratic, proved imaginary
quadratic, and simultaneous-node arguments for the whole region
`log s≥(log n)^6`, with no upper parameter bound. The unconditional lower
region completes the two-input general endpoint.

The primitive cap is eventually inside the unconditional small-power region.
Thus primitive alternating containment, and then all odd-degree arithmetic,
need Matveev alone. [The full route and exact boundaries](DOUBLE_TRANSITIVITY_ROUTE.md)
record the statements and retained legacy classification interfaces.

## 5. The root-modulus measure is constructed

The proof compactifies the upper half-plane by the Cayley map and fills its
pole by the actual Hermite infinity limit. Disk Poisson/Schwarz reconstruction
gives the exact complex Stieltjes formula for a finite positive weighted
pushforward of angular measure. The boundary datum vanishes where the Cayley
coordinate is clipped to `[0,n−1]`. A one-dimensional Jacobian theorem proves
absolute continuity of the pushforward.

The inverse weight `1/t` is singular at zero. Its integrability is derived by
Fatou's lemma from the actual positive-axis zero limit, then dominated
convergence identifies its integral with the Hermite mass. Weighting gives the
Bernstein measure and exact transform. No atom at zero is left unaccounted for.
Moment recovery and polynomial approximation give uniqueness. Dominated
differentiation and positive mass away from zero give all strict signs.

The final theorem additionally states
`(α(s)+s)/sqrt(s)→w` and `α(s)=-s+w*sqrt(s)+O(1)`, with `w` the same purely
imaginary Hermite root used in `(n−1)/3+(Im w)^2/6`. It also proves that
`|Im w|` is a root of Mathlib's probabilists' Hermite polynomial. Thus the
mass is attached to the corresponding branch. [ROOT_MEASURE_PROOF](ROOT_MEASURE_PROOF.md)
gives the complete dependency chain.

The full Cayley change of variables in
[RootModulusDensity](../Laguerre/RootModulusDensity.lean) identifies the
constructed measure with the explicit boundary-density candidate. The theorem
`actualRootModulus_candidate_spec` proves its transform and exact mass. The
branch-specific exact support is now proved in
[RootModulusExactSupport](../Laguerre/RootModulusExactSupport.lean). The exact
active-label count and strict complementary-angle inequalities give support
`[0,n−1−j]` for the smaller conjugate label, including the odd-degree middle
branch. [RootOriginLabels](../Laguerre/RootOriginLabels.lean) proves the phase
limit `(2j+1)π/n` at zero. [RootModulusSharpMain](../Laguerre/RootModulusSharpMain.lean)
assembles the actual mass and transform with this support and both strict mass
bounds, with no asymptotic or representing-measure premise.

## 6. Remaining formalization work

| Item | Exact remaining work |
| --- | --- |
| Rational Matveev | Prove `MatveevRationalEstimate` with arbitrary rank and unbounded coefficients. The elementary Liouville theorem and the full stated Matveev bound for `B≤2^26` are now proved in [RationalLogGap](../Laguerre/RationalLogGap.lean). |
| Simultaneous logarithms | Prove `SimultaneousRationalLogarithmLowerBound`. The independent bases, coefficient rank, common denominator, rational heights, and final scalar comparison are already constructed. |
| Effectivity and Corollary 1.2 | Supply a complete computable uniform cutoff and effective Runge theory for the Galois exception rows. The executable reducibility row search and its exact finite global assembly conditional on Matveev are proved in [ReducibleExceptions](../Laguerre/ReducibleExceptions.lean). |

The primary logarithmic statements are Matveev's
[Corollary 2.3](https://www.mathnet.ru/eng/im314) and the simultaneous estimate
in Stewart's [Lemma 1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf).
They identify mathematical theorems still to formalize; they are not installed
as trusted Lean declarations. [The input review](LOGARITHMIC_INPUT_REVIEW.md)
records the source and compatibility checks of candidate developments.

## 7. Reproducible verification

The project retains Lean 4.33.1 and the exact pinned Mathlib revision:

```sh
bash verification/check.sh --fetch-cache
```

The script checks the complete module inventory, builds every project and
vendored proof module, compiles [public theorem contracts](Statements.lean),
audits all transitive axiom dependencies, and recomputes the Appell certificate.
Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The public
contracts separately check that the new main theorem has exactly two inputs
and the complete measure theorem has no representability premise.
