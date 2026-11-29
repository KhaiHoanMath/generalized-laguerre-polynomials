# Continuation: logarithmic coordinates, primitive groups, and finite Hermite jets

**Historical snapshot (2026-11-27).** The status statements below describe that earlier development. The unrestricted effective Theorem 1.1 is now proved by [`theorem_one_one_effective`](../Laguerre/TheoremOneOne.lean), with a specified computable cutoff and no additional logarithmic or classification premise. See the [current proof map](PROOF_MAP.md) and [completed verification report](AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md). The full arithmetic Runge and Galois-exception construction remains separate unfinished work.

## Status of Theorem 1.1 at this snapshot

**Theorem 1.1 is still conditional for unrestricted positive integral parameters.**
This continuation proves substantial parts of the four previously identified
gaps. It does not supply a Lean proof of the universal Matveev theorem, the
remaining finite primitive-group classification, the simultaneous logarithmic
lower bound, or surjectivity of the concrete full odd Hermite jet matrix.
The actual analytic branches, integral representatives, coefficient bounds,
and quantitative lifting from that qualitative rank assertion are now proved.

The strongest current assembly is
[`uniform_from_matveev_nondiagonal_simultaneous_and_jet_surjectivity`](../Laguerre/MainFiniteJets.lean):

```lean
(hMat : MatveevRationalEstimate)
(hClass : NondiagonalPrimitiveClassification)
(hSL : SimultaneousRationalLogarithmLowerBound)
(hRank : HermiteOddJetSurjectivity) :
  ∃ N : ℕ, UniformFrom N
```

`UniformFrom N` is the original uniform arithmetic conclusion: irreducibility
and alternating containment for every degree at least `N` and every positive
integral parameter. The four premises are visible mathematical obligations.
Proving the implication and checking its axiom dependencies does not prove
those premises. The corresponding normalized Padé numerator and denominator
inherit exactly these inputs in the same module.

## 1. Rational Matveev: elementary cases and an exact core reduction

[`MatveevElementary`](../Laguerre/MatveevElementary.lean) proves the required
bound without any transcendence input when the logarithmic form has at most
one nonzero summand, or when its absolute value equals the sum of the absolute
values of its summands. The elementary ingredient is

\[
0<a<b\quad\Longrightarrow\quad
\frac1b<\log b-\log a.
\]

Consequently, for distinct positive integers and a nonzero integer coefficient,
the logarithm of the absolute form is larger than minus the supplied height.
This is stronger than the required one-term Matveev bound. A separate product
lemma checks that deleting zero coefficients or unit bases and reinserting
them preserves the original numerical budget: every inserted slot contributes
at least `64·(4/25)>1`.

[`MatveevReduction`](../Laguerre/MatveevReduction.lean) proves the equivalence

```lean
MatveevRationalEstimate ↔ MatveevCoprimeNondegenerateEstimate
```

The right side has at least two terms, positive coprime numerator/denominator
pairs, nonzero coefficients, nonunit bases, and genuine cancellation. Gcd
normalization preserves the form and decreases both height bounds. The constants
are unchanged. This equivalence isolates the remaining transcendence theorem;
it is not a proof of its nondegenerate case.

## 2. Nearby powers: the quantitative coordinate gap is closed

The original nodes, power decompositions and eight independent log ratios were
already constructed. The new work supplies the missing quantitative passage
to an independent logarithmic basis.

[`BoundedCoordinates`](../Laguerre/BoundedCoordinates.lean) selects an independent
subfamily of the original integer vectors and a nonsingular original-coordinate
minor. Cramer's rule produces one nonzero integer denominator `D`, shared by
every coefficient. If the rank is `r` and the vector entries are bounded by `V`,
both `|D|` and every integer numerator are bounded by `r! V^r`. The coordinate
identities hold on all original coordinates. The proof does not infer global
identities from an arbitrary subset of primes.

[`NearbySimultaneousData`](../Laguerre/NearbySimultaneousData.lean), through
`NearbyLogCoordinates`, `NearbyLogBasis` and `NearbyLogHeights`, applies this
construction to the actual valuation vectors. It proves:

* the basis consists of original positive integer bases;
* the rank satisfies `8≤r≤33`;
* all eight rational coefficient rows are independent;
* the representations are exact, with one common integer denominator before
  reducing rational fractions;
* both reduced numerator and denominator heights are bounded by
  `5n·r!·(4 log s)^r`;
* the product of logarithmic heights retains the individual base weights.

Put `L=log s`, `u=log n`, `U=max(1,L/n)`, and `T=log(nL)`. The proved weighted
product estimate has the form

\[
\Omega\le 2L(16HUu^2)^8.
\]

[`SimultaneousLogarithmInput`](../Laguerre/SimultaneousLogarithmInput.lean)
states the literal degree-one, positive-rational specialization of Stewart,
*On heights of multiplicatively dependent algebraic numbers*, Lemma 1, p. 103
([primary PDF](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf)).
With independent bases and independent coefficient rows, polynomial heights
bounded by `A_j≥4` and `B≥4`, it asks that one form satisfy

\[
|\Lambda_i|>
\exp\!\left(-(16r)^{200r}
 (\Omega\log\Omega)^{1/t}\log(B\Omega)\right),
\qquad \Omega=\prod_j\log A_j.
\]

This is an explicit unproved proposition, never an axiom.
[`NearbyLoxtonBounds`](../Laguerre/NearbyLoxtonBounds.lean) proves
`log Ω≤66T` and `log(BΩ)≤2000T` for the actual data. Then
[`NearbyLoxtonReduction`](../Laguerre/NearbyLoxtonReduction.lean) proves

```lean
SimultaneousRationalLogarithmLowerBound → WeightedNearbyPowerEstimate
```

including the universal constant

\[
C=132\cdot64000^8\cdot528^{52800}.
\]

The eighth-power calculation is kernel checked and gives
`L⁷≤C H⁸ u¹⁶ U⁸ T⁹`. No coordinate or height estimate remains an additional
premise of this reduction. The simultaneous lower bound itself remains open.

### A larger usable height window

[`NearbyPowerWindow`](../Laguerre/NearbyPowerWindow.lean) strengthens the upper
window from `L≤n⁵` to `L≤n⁷`. After substituting the actual cofactor bound,
the contradiction is `L⁷≤K u⁴¹ max(1,L/n)⁸`.
For `L≤n`, the lower bound `L≥u⁶` contradicts this when `u` is large.
For `L>n`, the upper bound `L≤n⁷` gives `n≤K u⁴¹`, contradicting the eventual
growth comparison. The full root-block exclusion is proved from the literal
simultaneous input, uniformly in the parameter.

## 3. Primitive groups: regular, solvable, and diagonal cases

The new group arguments do not assume a classification theorem.

[`PrimitiveAutomorphismBounds`](../Laguerre/PrimitiveAutomorphismBounds.lean)
proves that a nonidentity prime-order automorphism of a finite abelian group
has fixed subgroup of index at least that prime. For a general finite group,
a nonidentity automorphism fixes at most half its elements.
[`PrimitiveRegularNormal`](../Laguerre/PrimitiveRegularNormal.lean) transports
this to faithful actions with a regular normal subgroup.
[`PrimitiveAbelianNormal`](../Laguerre/PrimitiveAbelianNormal.lean) constructs
the abelian normal subgroup from the derived series of a nontrivial solvable
normal subgroup and proves the corresponding prime-order fixed-point bound.
The actual Laguerre applications are in
[`PrimitiveRegularNormalExclusion`](../Laguerre/PrimitiveRegularNormalExclusion.lean).

[`PrimitiveCentralizer`](../Laguerre/PrimitiveCentralizer.lean) proves that,
in a faithful primitive action with no regular normal subgroup, every
nontrivial normal subgroup has trivial centralizer. It constructs the unique
perfect minimal normal subgroup and a faithful conjugation representation.
The direct-product decomposition into conjugate simple factors is proved in
[`PrimitiveSimpleFactors`](../Laguerre/PrimitiveSimpleFactors.lean), adapted
from the pinned, attributed AxiomMath source listed in
[the provenance note](../third_party/AxiomMath_CFSG_PROVENANCE.md).
No general CFSG theorem is imported.

The literal `DiagonalActionModel` in
[`PrimitiveDiagonal`](../Laguerre/PrimitiveDiagonal.lean) consists of a
nontrivial normal subgroup isomorphic to a direct product of simple groups,
with a point stabilizer projecting onto every factor. Simplicity,
faithfulness and transitivity imply that each supported factor acts freely.
The commutator support estimate is

\[
|\operatorname{supp}([g,h])|\le2|\operatorname{supp}(g)|.
\]

One use gives a half-degree support bound in the normal subgroup; a second
use, with its trivial centralizer, gives a quarter-degree support bound in
the whole group. The actual element moving at most one fifth of the roots
therefore excludes this model. These are theorems about actual actions,
not assertions that all primitive groups have been classified.

[`PrimitiveSocleRootAction`](../Laguerre/PrimitiveSocleRootAction.lean)
also constructs the unique perfect minimal normal subgroup, its nonabelian
simple factors, and a proper stabilizer projection at every actual root.

The remaining input is
[`NondiagonalPrimitiveClassification`](../Laguerre/PrimitiveClassificationNondiagonal.lean):
a universal alternative for faithful primitive actions without regular normal
subgroups or literal diagonal models, with a prime-order element fixing at
least four fifths of the points. The conclusion is alternating containment,
a proper subset model, or a Cartesian model. All additional premises and
both exceptional-action exclusions are proved in the Laguerre application.
The universal alternative itself remains unproved. The original
Burness–Guralnick statement implies this restricted input by a proved
specialization; [Corollary 2 and Remark 2 of the primary paper](https://research-information.bris.ac.uk/ws/portalfiles/portal/352858685/1_s2.0_S0001870822005953_main.pdf)
remain the mathematical source.

## 4. Imaginary quadratic blocks: quantitative construction from finite rank

[`PolynomialRootContinuation`](../Laguerre/PolynomialRootContinuation.lean)
gives a reusable analytic root-continuation argument.
[`HermiteBranchDisk`](../Laguerre/HermiteBranchDisk.lean) applies it to the
actual scaled Laguerre family and constructs each branch on

\[
|v|<\frac1{n+1}.
\]

The excluded discriminant parameters are checked against this numerical
disk. [`HermiteDiskFamily`](../Laguerre/HermiteDiskFamily.lean) proves the
reflection identity, positivity, distinctness and conjugate pairing on the
whole real interval inside the disk. The branches and their radius are not
supplied hypotheses.

[`HermiteBranchBounds`](../Laguerre/HermiteBranchBounds.lean) bounds the
scaled coefficients by `2ⁿn!` and the roots by `n^(2n+1)` for `n≥2`.
[`HermiteJetCoefficients`](../Laguerre/HermiteJetCoefficients.lean) derives
actual Taylor coefficient bounds by Cauchy's estimate:

\[
\left|[v^k]f(v)^i\right|
\le n^{(2n+1)i}(2(n+1))^k.
\]

For `n≥4`, `i<n` and `k≤2n²+1`, the common bound is `exp(8n² log n)`.
These coefficients are also proved independent of the chosen branch through
the same initial root.

[`IntegralPolynomialJets`](../Laguerre/IntegralPolynomialJets.lean) uses
integer arrays for polynomials of `Z`-degree below `n` and weighted degree
at most `D=2n²`, with weights `wt(Z)=1`, `wt(S)=2`. The actual substitution
is `Z=X+s`. Clearing the weighted Laurent pole gives an analytic function.
[`OddLaurentRegularization`](../Laguerre/OddLaurentRegularization.lean)
shows that vanishing of the finitely many odd derivatives below `D` removes
the pole. The normalized derivative of order `D+1` is exactly the required
leading coefficient of the regularized odd part.

### Common denominators and bounded integral representatives

[`AnalyticTaylorSeries`](../Laguerre/AnalyticTaylorSeries.lean) and
[`HermiteFormalTaylor`](../Laguerre/HermiteFormalTaylor.lean) connect the actual
analytic branches to formal power series satisfying the scaled polynomial
equation. [`PowerSeriesIntegralRoot`](../Laguerre/PowerSeriesIntegralRoot.lean)
proves coefficient integrality for an implicit equation whose linear term
is a unit. The denominator argument in
[`ImplicitRootDenominators`](../Laguerre/ImplicitRootDenominators.lean),
[`ImplicitPolynomialDenominators`](../Laguerre/ImplicitPolynomialDenominators.lean)
and [`HermiteRootDenominators`](../Laguerre/HermiteRootDenominators.lean) applies
this to the actual Hermite derivative inverse.

[`HermiteTaylorIntegral`](../Laguerre/HermiteTaylorIntegral.lean) carries out
the construction in the product ring of all branch values. It therefore
produces **one integer polynomial simultaneously representing each jet at
all Hermite roots**, rather than separate witnesses at individual roots.
Reduction modulo the monic Hermite polynomial keeps its degree below `n`.
[`HermiteJetDenominator`](../Laguerre/HermiteJetDenominator.lean) gives the
common denominator for every `i<n` and `k≤2n²+1`:

\[
q=(n!)^{4n^2+2},\qquad q\le\exp(5n^3\log n).
\]

For an enumeration `z` of all Hermite roots and actual branches `f_a`
through them, the resulting integer polynomials satisfy

\[
\deg P_{i,k}<n,\qquad
P_{i,k}(z_a)=q\,[v^k]f_a(v)^i.
\]

[`HermiteInterpolationBounds`](../Laguerre/HermiteInterpolationBounds.lean)
uses the proved Hermite root separation and a Vandermonde determinant bound
to control polynomial coefficients by their values at these roots.
Combining it with the actual Cauchy estimate and the denominator bound,
[`HermiteJetHeights`](../Laguerre/HermiteJetHeights.lean) proves

\[
|\operatorname{coeff}_{\ell}(P_{i,k})|
\le\exp(8n^3\log n)\qquad(n\ge4).
\]

Neither integrality nor this height bound is an additional premise of the
final rank reduction.

### The actual full matrix and its bounded lifts

[`HermiteTaylorParity`](../Laguerre/HermiteTaylorParity.lean) proves the
reflection identities of the actual Taylor coefficients and the resulting
parity of their polynomial representatives.
[`HermiteFiniteJetFormula`](../Laguerre/HermiteFiniteJetFormula.lean) computes
the actual cleared odd jets of each supported weighted monomial.
[`HermiteOddJetMatrix`](../Laguerre/HermiteOddJetMatrix.lean) uses those
representatives to define the integral matrix `A` and rational matrix `J`,
with the proved exact identity

\[
A=qJ.
\]

Rows are an odd cleared order `2r+1`, with `0≤r≤n²`, and an odd Hermite
quotient-basis coordinate `Z^(2k+1)`, with `0≤k<b`, where `n=2b`.
There are `b(n²+1)≤n³` rows. Columns correspond to weighted monomials;
columns outside the permitted weighted support are identically zero.
All entries of `A` have the already proved bound `exp(8n³ log n)`.

**Assuming only surjectivity of `J`**,
[`HermiteFullJetLifts`](../Laguerre/HermiteFullJetLifts.lean) constructs an
integer matrix `V` and one nonzero integer `c` such that

\[
AV=qcI,\qquad |V_{ij}|\le\exp(11n^6\log n).
\]

This is the adjugate construction with at most `n³` rows, followed by an
extension to the full column index set. It requires no asserted existence
of bounded integer interpolants. The weaker sixth-power budget avoids
needing the sharper reduced-matrix denominator estimates for this route.

[`HermiteJetVector`](../Laguerre/HermiteJetVector.lean) zeros unsupported
monomials without changing the matrix product and reconstructs the whole
odd coefficient polynomial from its matrix coordinates. The identity
`AV=qcI` gives actual lower odd derivative cancellation and the normalized
target derivative `c·z^(2k+1)`; the factor `q` cancels explicitly.

[`HermiteJetSurjectivity`](../Laguerre/HermiteJetSurjectivity.lean) retains
any supplied positive branches literally in a complete reflected family.
It proves the precise implication

```lean
HermiteOddJetSurjectivity → CoarseIntegralHermiteJetInterpolation
```

The premise is a qualitative rank assertion about the actual rational
matrix, with the fixed denominator and actual common representatives.
It asks for no coefficient bound and no analytic estimate. Its truth is
not proved in this continuation.

### From the coarse coefficient budget to the arithmetic window

The original fourth-power analytic estimates remain available in
[`IntegralPolynomialJetBounds`](../Laguerre/IntegralPolynomialJetBounds.lean)
and [`ImaginaryPolynomialJets`](../Laguerre/ImaginaryPolynomialJets.lean).
[`ImaginaryHeightPower`](../Laguerre/ImaginaryHeightPower.lean) generalizes
the argument to every exponent `e≥4`. In particular, the proved lift bound
fits the coefficient budget `exp(80n⁶ log n)`, giving the circle bound
`exp(90n⁶ log n)` and, for an actual imaginary quadratic root block of
an irreducible specialization with positive integral parameter,

\[
\log s<1000n^6\log n.
\]

This conclusion is conditional only on the finite interpolation input,
which the preceding construction derives from `HermiteOddJetSurjectivity`.
The branch geometry, integral polynomial specialization, quadratic-field
trace norms, cancellation-to-regularity step and numerical circle estimates
are all proved. If the actual scale lies outside the common disk, the
simpler bound `s≤(n+1)²` suffices; no small-scale hypothesis remains.

For sufficiently large `n`, `1000n⁶ log n≤n⁷`. The enlarged nearby-power
window from section 2 therefore suffices for the uniform arithmetic
assembly in [`MainFiniteJets`](../Laguerre/MainFiniteJets.lean). This is why
the coarser proved denominator and direct full-matrix lifts can replace
the paper's sharper fourth-power interpolation budget for Theorem 1.1.

## 5. Unconditional generic symmetric monodromy and the remaining rank bridge

[`GenericNodeValuation`](../Laguerre/GenericNodeValuation.lean) and
[`GenericInertiaDenominator`](../Laguerre/GenericInertiaDenominator.lean)
construct the generic Newton slopes and the valuation denominator argument
over `F(S)` in characteristic zero. The necessary inertia fixed-field
results over perfect residue fields are proved in
[`PerfectInertiaField`](../Laguerre/PerfectInertiaField.lean) and
[`PerfectInertiaOrbit`](../Laguerre/PerfectInertiaOrbit.lean).

[`GenericInertiaPackets`](../Laguerre/GenericInertiaPackets.lean) internally
chooses a prime above each parameter node and constructs the actual inertia
action. At `S=-j`, the packet has size `n-j`, inertia acts transitively on
it, and every root outside it is fixed. These are properties of the actual
generic polynomial and its actual inertia groups, not supplied cycle types.

[`GenericGalois`](../Laguerre/GenericGalois.lean) combines the packet of width
`n-1` and the packet of width `2` to prove double transitivity and then the
full symmetric permutation image. For every `n≥2` over a characteristic-zero
field, the canonical generic splitting-field Galois action is the full
symmetric group on its `n` roots. No finite primitive-group classification
input is used for this generic theorem.

[`GenericRootField`](../Laguerre/GenericRootField.lean) applies the Galois
correspondence to show that adjoining any one generic root gives an atom
in the lattice of intermediate fields. Equivalently, this root field has
no proper nontrivial intermediate field over `F(S)`. Together with the
existing [`Laurent`](../Laguerre/Laurent.lean) trace argument, it excludes
the nonzero character-trace obstruction under that theorem's specified
order and degree conditions.

**The missing step is the global rank-duality bridge:** starting from a
nonzero functional annihilating the finite odd jet map, construct the
appropriate nonzero rational function in the generic root field, with
controlled finite poles and the trace vanishings needed by the Laurent
obstruction. Generic full symmetric monodromy proves the contradiction
once such an element has been obtained. It does not, by itself, construct
that element or prove `HermiteOddJetSurjectivity`. This distinction is
retained in the strongest exported interface and the four open inputs.

An independent optional [finite rank calculation](hermite_jet_rank_examples.py)
checks the same formal recurrence and quotient-basis matrix using only
Python's standard library. The first relevant degrees have full row rank:

| Degree | Matrix size | Exact rational rank | Full-row minor modulo 1000003 |
| --- | --- | --- | --- |
| 2 | 5 × 18 | 4 | No full-row minor; excluded from the input |
| 4 | 34 × 132 | 34 | 17491 |
| 6 | 111 × 438 | 111 | 721336 |

The script verifies primality, derivative inversion over the rationals,
all denominator units, the formal equation through order `2n²+1`, parity,
structural zero columns, and the displayed modular minors. A nonzero
minor modulo this good prime certifies the corresponding rational rank.
These finite cases check the formulation; they do not establish the
universal rank premise and are not represented as Lean theorems.

## Verification and presentation

The Lean and Mathlib pins are unchanged. The manuscript is unchanged.
New declarations are included in the aggregate import and therefore in the
same transitive axiom audit as the existing development. The allowed axioms
remain exactly `propext`, `Classical.choice`, and `Quot.sound`.

The full gate `bash verification/check.sh` completed successfully on
2026-11-27 with exit status zero. It built every module and the aggregate,
ran the transitive axiom audit, and recomputed the Appendix B certificate.
The integrated build emitted no warnings or errors.

| Audited library | Declarations | Modules |
| --- | --- | --- |
| Laguerre, including the aggregate import | 5655 | 308 |
| Vendored quantitative PNT | 1096 | 14 |
| Vendored prime-cycle Jordan theorem | 39 | 2 |

The Laguerre total includes 64 new source modules in this continuation.
All audited transitive axiom closures contain only the three allowed
foundational axioms. Every one of the 106 distinct inspection commands
printed in the main README and verification guide also compiled successfully.
All 28 printed Appendix B residues were recomputed, and both specialized
Sylvester resultants were nonzero modulo 479.

The optional exact Hermite rank script passed for degrees 2, 4, and 6,
with the results above. A lexical check of all new Lean sources found no
proof holes, added axioms, unsafe declarations, or native-evaluation proof
bypasses. `git diff --check` and the changed documentation's local-link
checks passed. The toolchain pins, dependency manifest, and manuscript
were unchanged.

These checks establish the stated formal results and their proof dependencies.
They do not discharge the four explicit mathematical premises of the
strongest uniform reduction, and no unconditional proof of Theorem 1.1 or
computable uniform cutoff is claimed.
