# Effective Galois proof through double transitivity and small support

The current [Theorem 1.1 endpoint](../Laguerre/TheoremOneOne.lean) proves
uniform irreducibility and alternating containment at a closed computable
degree cutoff. This note follows the elementary group route used by
that effective proof.

Write $G_{n,s}$ for the actual Galois permutation image on the complex
roots of $H_{n,s}$. Irreducibility supplies a transitive action on
exactly $n$ roots. The final assembly first proves primitivity, then
alternating containment for every primitive action. Both steps have
specified natural degree cutoffs, independent of the positive integer
parameter $s$.

The common numerical prime input is

$$
|\vartheta(x)-x|\le\frac{5x}{(\log x)^2}
\qquad(x\ge e^T).
$$

[ExplicitChebyshev](../Laguerre/ExplicitChebyshev.lean) proves it for
$T=2000000$. The statements below use
`EffectiveCutoff.ThetaLogSquareBound T` in their reusable forms; the
public endpoint supplies the proved certificate. Effective theorem and
cutoff names below are in namespace `Laguerre.EffectiveCutoff`.

## 1. Double transitivity and small support force alternating containment

[PrimitiveDoubleTransitive](../Laguerre/PrimitiveDoubleTransitive.lean)
proves the commutator-counting inequality

$$
m(n-m)\le3\bigl((n-m)+(m-2)(m-1)\bigr)
$$

for a nonidentity element of minimum support $m$ in a doubly transitive
group. When $m\ge4$, it implies $n\le6m$. Minimum support two and
three are handled by the proved primitive transposition and three-cycle
theorems. Consequently a doubly transitive group with a nonidentity
element supported on at most $n/10$ letters contains $A_n$.

The action-level endpoint is
`Primitive.alternatingGroup_le_range_of_two_pretransitive_small_support`.
The elementary argument follows the source attribution in
[DoubleTransitiveSupport_PROVENANCE](../third_party/DoubleTransitiveSupport_PROVENANCE.md).

[EffectiveSmallSupport](../Laguerre/EffectiveSmallSupport.lean) constructs
the required small-support elements for the actual Laguerre action.
Above the cubic parameter boundary
$s>n^3/(10\log n)$, the rough-prime noncube progression theorem supplies
a node whose valuation is not divisible by three. Its inertia packet
gives a nonidentity element with

$$
c\,|\operatorname{supp}(g)|\le n
$$

at the named natural threshold `smallSupportCutoff c`. In the cubic
range, the effective prime-cycle argument already gives alternating
containment and hence a three-cycle. Together these give
`smallSupport_all_parameters_explicit`.

The conclusion needed later is
`two_pretransitive_containsAlternating_explicit`: an irreducible,
doubly transitive actual Laguerre action contains the alternating group
past `twoTransitiveAlternatingCutoff T`.

## 2. Two local packets become one transitive packet

[PrimitiveTwoOrbitSmallSupport](../Laguerre/PrimitiveTwoOrbitSmallSupport.lean)
proves a finite-group statement. Suppose a faithful primitive action has
a nonidentity element moving at most $m$ letters. Let a subgroup fix
the complement of $A\cup B$ and act transitively on each of $A$ and
$B$. If

$$
m<|A|,\qquad m<|B|,\qquad |A\cup B|+m<n,
$$

then the ambient action is doubly transitive.

The normal closure of the small-support elements is nontrivial and
therefore transitive. This forces a small-support element to carry a
point of $A$ into $B$. Such an element fixes a point in each packet.
The local subgroup and its conjugate then act transitively on their
combined packet, while fixing its complement. The support has size at
most $|A\cup B|+m<n$. The proved Jordan fixing-subgroup criterion
upgrades this proper transitive packet to double transitivity.

The endpoint is
`Primitive.two_pretransitive_of_two_packets_and_small_support`.
[TwoOrbitInertiaPackets](../Laguerre/TwoOrbitInertiaPackets.lean) and
[DoublePrimePacketAlternating](../Laguerre/DoublePrimePacketAlternating.lean)
apply it to actual inertia.

Specifically, let $P$ be prime with
$n<3P$ and $100P\le49n$. A node of width $P$ or $2P$, divisible
by a prime $p>n$ with node valuation not divisible by $P$, forces
alternating containment in a primitive action. At width $P$, the
actual prime cycle and the proved prime-cycle Jordan theorem apply.
At width $2P$, the packet is either transitive or consists of two
orbits of size $P$. Support at most $n/100$ meets the two-packet
inequalities.

The effective endpoint
`containsAlternating_of_one_or_two_prime_width_node_explicit` is in
[EffectiveSmallSupport](../Laguerre/EffectiveSmallSupport.lean).

## 3. A primitive exception has small logarithmic height

Suppose a primitive action fails to contain $A_n$. The preceding node
criterion forces $P$ to divide the large-prime valuations at both
selected widths $P$ and $2P$.

[EffectivePrimeCounting](../Laguerre/EffectivePrimeCounting.lean) supplies
the finite allocation budget for primes
$n/3<P\le49n/100$.
[PrimitiveHeightWitness](../Laguerre/PrimitiveHeightWitness.lean)
constructs the resulting paired-node witness with its bounded cofactors.
[BlockHeight](../Laguerre/BlockHeight.lean) applies the proved fixed-eight
rational logarithm estimate to that witness.

The estimate's coefficient is $C=2^{128}$, supplied by
`fixedEightRationalLogarithmEstimate_proved` in
[BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean).
Thus `primitive_nonalternating_height_explicit` in
[EffectivePrimitiveGalois](../Laguerre/EffectivePrimitiveGalois.lean)
gives

$$
\log s\le K(\log n)^9,\qquad K=24000\cdot2^{128}.
$$

The natural cutoff also requires $n\ge3^K$, which gives $K\le\log n$.
Every remaining primitive exception therefore satisfies

$$
\log s\le(\log n)^{10}.
$$

The next step excludes this entire range at a specified natural degree.

## 4. Coprime widths pay the full smooth-node deletion cost

Set

$$
E=\left\lceil\frac{\log(s+n)}{\log n}\right\rceil.
$$

[ParameterHeightExponent](../Laguerre/ParameterHeightExponent.lean)
proves that $E$ bounds every positive node valuation at a prime
$p>n$, and that $s\le n^E$. If a proper width $w\ge2$ is coprime
to every positive integer at most $E$, its inertia packet is transitive.
A primitive action with such a packet is doubly transitive.

[CoprimeWidthCriterion](../Laguerre/CoprimeWidthCriterion.lean) proves
the required existence of a large-prime node. For a finite set $W$ of
proper widths, maximal-valuation deletion removes at most $\pi(n)$
nodes, and the retained smooth parts have product dividing $(n-1)!$.
A prime greater than $n$ therefore occurs at a selected node whenever

$$
n\log n < \bigl(|W|-\pi(n)\bigr)\log s.
$$

Its endpoint `two_pretransitive_of_many_coprime_widths` combines this
strict mass inequality with coprimality. In
[EffectivePrimitivePolylog](../Laguerre/EffectivePrimitivePolylog.lean),
the inequality is discharged by three exhaustive constructions.

| Range | Construction and proved bounds |
| --- | --- |
| $s\le n$, or $E\le10^8$ | Reduce to $s\le n^{10^8}$. [EffectivePolynomialOddNodes](../Laguerre/EffectivePolynomialOddNodes.lean) constructs a proper odd width coprime to its node valuation using a factorial-step progression. |
| $E>10^8$ and $E\le(\log n)/100$ | [PrimorialTotient](../Laguerre/PrimorialTotient.lean) proves $Q^2\le4E\varphi(Q)^2$ for $Q=\operatorname{primorial}(E)$. [CoprimeWidthDensity](../Laguerre/CoprimeWidthDensity.lean) constructs widths in $[2,n/2]$ with $n\le32\sqrt E\,|W|$. [PolylogWidthMass](../Laguerre/PolylogWidthMass.lean) proves the strict mass inequality. |
| $E>10^8$ and $E>(\log n)/100$ | The parameter-height bound gives $E\le(\log n)^{10}$. [EffectiveSemiprimeWidths](../Laguerre/EffectiveSemiprimeWidths.lean) constructs proper semiprime widths with $|W|\ge1000n/\log n$, each coprime to every integer from $1$ through $E$. [PolylogWidthMass](../Laguerre/PolylogWidthMass.lean) again proves the mass inequality. |

The semiprime construction uses disjoint products of a smaller prime
with suitable partner primes. Its explicit prime estimates pay the
entire subtraction of $\pi(n)$ in the deletion budget.

`primitive_polylog_containsAlternating_explicit` now proves alternating
containment for every irreducible primitive action with
$\log s\le(\log n)^{10}$. Combining it with the height cap proves
`primitive_containsAlternating_explicit` for **every** positive parameter,
past `primitiveAlternatingCutoff T`.

## 5. Excluding all nontrivial block systems

The remaining input is primitivity itself.
[EffectiveBlockReduction](../Laguerre/EffectiveBlockReduction.lean)
uses the proved subpower block bounds, rough-prime progressions, and
fixed-eight logarithm estimate to reduce a nontrivial block system to
two blocks.

[EffectiveImaginaryWindow](../Laguerre/EffectiveImaginaryWindow.lean)
excludes the real quadratic case. The actual imaginary block-height
construction then forces

$$
n\sqrt n<\log s<1000n^6\log n.
$$

The coefficient and rank estimates behind this construction are
explained in the [Hermite jet note](HERMITE_JET_PROOF.md).
At the explicit degree threshold, the displayed interval lies inside

$$
n\le\log s\le n^7.
$$

[EffectivePrimeCounting](../Laguerre/EffectivePrimeCounting.lean)
constructs the actual weighted nearby-node witness.
[EffectiveNearbyWindow](../Laguerre/EffectiveNearbyWindow.lean) excludes
such a witness throughout this window using the simultaneous eight-form
estimate from
[ExplicitMultiformCoefficient](../Laguerre/ExplicitMultiformCoefficient.lean).
Its coefficient is the natural number
`Multiform.Explicit.weakEightCoefficient` and its exponent is $132$.

Consequently `galois_primitive_explicit` in
[EffectivePrimitivity](../Laguerre/EffectivePrimitivity.lean) proves
primitivity for every irreducible member past `primitiveCutoff T`.

## 6. The effective public conclusion

[EffectiveTheoremOneOne](../Laguerre/EffectiveTheoremOneOne.lean)
defines the common cutoff as

$$
\max\!\left\{
\texttt{uniformIrreducibilityCutoff}(T),
\texttt{primitiveCutoff}(T),
\texttt{primitiveAlternatingCutoff}(T)
\right\}.
$$

The first component supplies irreducibility, the second supplies
primitivity, and the third supplies alternating containment.
[TheoremOneOne](../Laguerre/TheoremOneOne.lean) instantiates the entire
construction at $T=2000000$ with `ExplicitPNT.theta_error`.
The final statement has no remaining classification, logarithmic-form,
packet, or prime-distribution premise.

The [cutoff note](EFFECTIVE_CUTOFF_STATUS.md) records the natural
expressions. The [public statement checks](Statements.lean) verify the
actual polynomial, root action, and uniform quantifiers. The
[proof map](PROOF_MAP.md) relates this argument to the retained
root-modulus, low-degree, generic-group, and Runge results.
