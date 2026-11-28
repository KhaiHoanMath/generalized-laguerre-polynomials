# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

Lean proofs and verification programs for the paper by **Khai-Hoan Nguyen-Dang**. The family is the monic normalization

$$
H_{n,s}(X)=\sum_{k=0}^n\binom nk(s)_kX^{n-k},
\qquad (s)_k=s(s+1)\cdots(s+k-1).
$$

[Revised manuscript](paper/Generalized_Laguerre_Revised.tex) · [Public preprint](https://hexagonmath.org/pdf/2611.00087v1) · [Verification guide](verification/README.md) · [Detailed proof map](verification/PROOF_MAP.md)

**Theorem 1.1 remains conditional for arbitrary positive integral parameters.** Its strongest unrestricted endpoint now takes only two explicitly stated universal inputs: rational Matveev and the simultaneous rational-logarithm bound. Finite-group classification is no longer a hypothesis. The Hermite odd-jet rank and the resulting imaginary quadratic block estimate are proved internally. A complete effective absolute cutoff and the full exceptional-pair enumeration remain unfinished.

**Theorem 1.3 is proved in every degree `n≥2`.** The development constructs the finite positive absolutely continuous measure for every continuous actual root branch, proves uniqueness and the exact Hermite mass, and derives the strict derivative signs in every positive order. The explicit density, branch-dependent exact support, and strict mass bounds are also proved. No representing-measure hypothesis is supplied.

There is also an **unconditional subexponential parameter range** for both arithmetic conclusions: one absolute degree threshold works whenever

$$
\log s\le \frac{1}{16}n^{1/4}\log n.
$$

The threshold is chosen before both the degree and the positive integral parameter. The sharper exact statement allows `log(s+n)/log n≤(n/4800)^(1/4)`. This enlarges the previous eighth-root range and contains every fixed logarithmic-power and polynomial parameter range eventually; it still does not cover arbitrary `s`.

## Main results

Declaration names are in namespace `Laguerre`. The linked source gives each exact type. Numbering follows the revised manuscript.

| Manuscript result | Public Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1.1: uniform irreducibility and alternating containment | `uniform_from_two_logarithmic_estimates` | [All positive integral parameters, conditional on the two logarithmic inputs below](Laguerre/MainLogarithmic.lean) |
| Theorem 1.1: unconditional fourth-root height region | `exists_quarter_root_height_arithmetic`, `exists_quarter_parameter_arithmetic` | [One threshold for the exact quotient cutoff and the simpler bound above](Laguerre/QuarterRootParameterArithmetic.lean) |
| Theorem 1.1: previous eighth-root region | `exists_subexponential_parameter_arithmetic` | [One threshold for `log s<n^(1/8)`](Laguerre/SubexponentialParameterArithmetic.lean) |
| Theorem 1.1: explicit logarithmic-power region | `exists_polylog_parameter_arithmetic` | [One threshold for `log s≤(log n)^6`, without external inputs](Laguerre/PolylogParameterArithmetic.lean) |
| Theorem 1.1: entire upper parameter range | `exists_arithmetic_of_logarithms_above_sixth` | [All `log s≥(log n)^6`, with no upper bound on `s`; only the two logarithmic estimates](Laguerre/HighParameterAlternating.lean) |
| Theorem 1.1 in odd degree | `odd_degree_uniform_from_matveev` | [Rational Matveev alone; no simultaneous estimate or classification](Laguerre/PrimitiveMatveev.lean) |
| Uniform irreducibility | `uniform_irreducible_of_matveev` | [Matveev's prime-logarithm estimate is the sole remaining input](Laguerre/UniformIrreducibility.lean) |
| Corollary 1.2: reducible exceptions | `reducibleParameterRow`, `exists_exact_reducible_pairs_of_matveev` | [Executable fixed-degree search](Laguerre/ExceptionalPairsSearch.lean) and [exact finite global assembly conditional on Matveev](Laguerre/ReducibleExceptions.lean); no computed uniform cutoff |
| Corollary 1.2: full effective exception set | `Effective.exceptionalPairsBelow_spec` | [Finite-list assembly](Laguerre/Effective.lean) is proved; effective Runge theory and the Galois exception lists are unfinished |
| Theorem 1.3: root-modulus representation, mass, and derivative signs | `root_modulus_theorem` | [Proved for every continuous actual root branch and every `n≥2`](Laguerre/RootModulusMain.lean) |
| Exact root-modulus density, support, and mass bounds | `OrderedRootLogFamily.sharp_root_modulus_theorem` | [Explicit boundary density, exact support `[0,n−1−j]`, and both strict bounds for every ordered branch](Laguerre/RootModulusSharpMain.lean) |
| Corollary 1.4: exponential Padé table | `padeTable_uniform_from_two_logarithmic_estimates` | [The same two logarithmic inputs as the unrestricted arithmetic theorem](Laguerre/MainLogarithmic.lean) |
| Corollary 1.4: unconditional fourth-root regions | `padeTable_quarter_parameter_arithmetic` | [Both normalized polynomials, with exact shifts and the enlarged logarithmic bounds](Laguerre/QuarterRootParameterArithmetic.lean) |
| Corollary 1.4: previous eighth-root regions | `padeTable_subexponential_parameter_arithmetic` | [Both normalized polynomials, with the exact shifts `b+1` and `a+1`](Laguerre/SubexponentialParameterArithmetic.lean) |
| Generic Galois group | `generic_splittingField_galois_image_eq_top` | [Full symmetric action over the rational function field, in every characteristic-zero base field and `n≥2`](Laguerre/GenericGalois.lean) |
| Small-degree irreducibility | `irreducible_H_three`, `irreducible_H_four` | [Every positive integral parameter, without an external arithmetic input](Laguerre/SmallDegree.lean) |

`ContainsAlternating` means containment in the image of the **actual Galois action on the complex roots**. `UniformFrom N` quantifies over every `n≥N` and every positive integral `s`.

## What the unrestricted arithmetic proof still uses

The current unrestricted endpoint has type

```lean
(hMat : MatveevRationalEstimate)
(hSL : SimultaneousRationalLogarithmLowerBound) :
  ∃ N : ℕ, UniformFrom N
```

| Explicit input | Mathematical content and status |
| --- | --- |
| `MatveevRationalEstimate` | [Rational linear forms in logarithms](Laguerre/MatveevRational.lean), with the stated dependence on the number of terms and unbounded integral coefficients. [Matveev, Corollary 2.3](https://www.mathnet.ru/eng/im314). The estimate is proved for coefficient bound `B≤2^26` in [RationalLogGap](Laguerre/RationalLogGap.lean); the unrestricted version has not been formalized here. |
| `SimultaneousRationalLogarithmLowerBound` | [The precise simultaneous lower bound](Laguerre/SimultaneousLogarithmInput.lean) for independent rational bases and a full-row-rank rational coefficient matrix. The nearby-node bases, rank, denominator, height bounds, and final reduction are proved. [Primary statement used: Stewart, Lemma 1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf). The lower bound itself has not been formalized here. |

The group-height proofs now also expose [a smaller fixed-rank interface](Laguerre/FixedRationalLogarithms.lean): an estimate for at most eight rational logarithms with any fixed positive coefficient. [FixedLogarithmGalois](Laguerre/FixedLogarithmGalois.lean) derives primitive alternating containment and the two-block reduction from that interface alone. [NearbyPairLogarithms](Laguerre/NearbyPairLogarithms.lean) cancels the reference term between two nodes and uses at most seven bases. This gives [primitivity and alternating containment for irreducible members with `log s≤n√n`, and excludes every real quadratic two-block](Laguerre/FixedLogarithmRealBlocks.lean), using the fixed-eight input alone. That estimate remains an explicit hypothesis; these reductions do not discharge the varying-rank estimate used for irreducibility.

The earlier classification-based interfaces remain available for compatibility. Their classification propositions are not used as hypotheses of `uniform_from_two_logarithmic_estimates`.

The two logarithmic estimates are theorem parameters, not axioms added to Lean. An axiom audit verifies the proof of the implication; it does not supply these mathematical premises. The existential threshold has not been turned into the paper's complete effective numerical cutoff.

## New completed arguments

### Root-modulus measures

For a continuous choice of roots `α(s)` on `s>0`, the constructed measure satisfies

$$
|\alpha(s)|=s+\int_{[0,n-1]}\frac{s}{s+t}\,d\mu(t),
\qquad
\mu([0,n-1])=\frac{n-1}{3}+\frac{\xi^2}{6}.
$$

Here `ξ=|w.im|` is proved to be a root of Mathlib's probabilists' Hermite polynomial. The same `w` is the actual limit of `(α(s)+s)/√s`, and the theorem proves `α(s)=-s+w√s+O(1)`. The exact rotation identity relating the two Hermite normalizations is proved in [HermiteProbabilists](Laguerre/HermiteProbabilists.lean), and the bounded root remainder is proved in [RootHermiteRemainder](Laguerre/RootHermiteRemainder.lean).

The proof compactifies the upper half-plane by the Cayley map, applies the disk Schwarz formula, and constructs a weighted pushforward of angular measure. A Jacobian argument proves absolute continuity. Fatou's lemma derives integrability of the singular normalizing weight `1/t`; dominated convergence identifies its integral with the Hermite limit. Moment recovery and polynomial approximation prove uniqueness. Dominated differentiation gives smoothness and every strict derivative sign. The full Cayley change of variables also identifies the measure with the explicit boundary density `Im(q(-t+i0))/(π*t)` in [RootModulusDensity](Laguerre/RootModulusDensity.lean), and proves that candidate's transform and exact mass. The exact boundary-root count and complementary-angle inequalities then prove the branch-dependent support in [RootModulusExactSupport](Laguerre/RootModulusExactSupport.lean).

For the smaller label `j` in a conjugate pair, set `L_j=n−1−j` and `Θ_j=μ_j([0,n−1])`. The measure has support exactly `[0,L_j]`, its density is positive on every `(m,m+1)` with `0≤m<L_j`, and

$$
\Theta_j\frac{s}{s+L_j}<|\alpha_j(s)|-s<\Theta_j\qquad(s>0).
$$

[RootOriginLabels](Laguerre/RootOriginLabels.lean) proves the precise phase limit `(2j+1)π/n` at zero, identifying the paper's labeling. [RootModulusSharpMain](Laguerre/RootModulusSharpMain.lean) assembles density, actual Hermite mass, exact support, and both strict bounds with no supplied measure or asymptotic premise. [Complete proof note](verification/ROOT_MEASURE_PROOF.md)

### Hermite odd-jet rank

`hermiteOddJetSurjectivity` and `coarseIntegralHermiteJetInterpolation` are unconditional. Finite trace duality converts a hypothetical matrix annihilator into a nonzero polynomial of low weighted degree. The symmetric product over ordered root pairs is nonzero by the proved generic doubly transitive action. Its exact Laurent scaling contradicts the required vanishing order. This gives the actual imaginary two-block bound

$$
\log s<1000n^6\log n,
$$

which fits the proved nearby-node window `log s≤n^7`. The manuscript's sharper fourth-power budget is not asserted by this coarser construction. [Proof note](verification/HERMITE_JET_PROOF.md)

### Coprime widths and unconditional arithmetic

The new [fourth-root proof](verification/QUARTER_ROOT_PARAMETER_PROOF.md) uses the existing Farey factor-degree dichotomy at its full cutoff. The Padé tangent bound rules out its small-degree alternative. A larger prime-and-semiprime family, with all prime factors above `n^(1/4)`, leaves a surplus of `n/(2000 log n)` over the exact `π(n)` deletion budget. The actual ceiling on valuations stays below `n^(1/4)`, and the existing square-root primitivity theorem applies. This proves both conclusions without logarithmic-form or classification premises whenever `log(s+n)/log n≤(n/4800)^(1/4)`.


The main counting proof chooses widths coprime to every possible positive large-prime valuation. For bounded valuation exponent it uses the fixed-polynomial theorem. At moderate exponent it counts coprime residue classes modulo a primorial, using the elementary bound `primorial(E)≤2√E·φ(primorial(E))`. At larger exponent it counts distinct semiprime widths. Maximal-valuation deletion leaves an actual prime `p>n` at one of these nodes. This first proves the region `log s≤(log n)^6` and then `log s≤n^ε` for some absolute `ε>0`. Adding all prime widths above `n^(1/8)` to the semiprime widths leaves a proved surplus of `n/(2000 log n)` over the exact `π(n)` deletion budget. That earlier construction proves both arithmetic conclusions for `log s<n^(1/8)`; the fourth-root construction above enlarges this region. [Counting and assembly](Laguerre/PolylogParameterArithmetic.lean) · [Full subexponential proof](verification/SUBEXPONENTIAL_PARAMETER_PROOF.md)

### A growing exponent with one threshold

`exists_uniform_lcm_parameter_arithmetic` proves the arithmetic conclusions simultaneously for all natural exponents `A` satisfying

$$
0<s\le n^A,
\qquad 96000\,\operatorname{lcm}(1,\ldots,A+2)\le\log n.
$$

The progression modulus uses the least common multiple instead of a factorial. The elementary Chebyshev bound `log(lcm(1,…,a))≤7a` yields the displayed superpolynomial region. Coprime Newton slopes make the inertia packet transitive; Jordan's fixing-subgroup theorem gives double transitivity, and an elementary small-support theorem gives alternating containment. The prime–semiprime counting route now proves both arithmetic conclusions on the larger region `log s<n^(1/8)`. [Arithmetic proof](Laguerre/UniformParameterArithmetic.lean) · [Underlying fixed-exponent proof](verification/POLYNOMIAL_PARAMETER_PROOF.md)

### Two inertia orbits

The new permutation argument treats a subgroup with two equal prime-sized orbits and a sufficiently small nonidentity support in the primitive ambient action. A normal-closure argument connects the two orbits; Jordan's theorem then gives double transitivity. This is proved directly. Applied to packet widths `P` and `2P`, it yields the common-prime valuation divisibility and a primitive height bound. Together with the existing two-block and nearby-node arguments, it proves the entire range `log s≥(log n)^6` from the two logarithmic inputs alone. The unconditional coprime-width argument covers the complementary range, completing the classification-free reduction for every positive integral parameter. [Group proof](Laguerre/PrimitiveTwoOrbitSmallSupport.lean) · [Arithmetic endpoint](Laguerre/HighParameterAlternating.lean) · [Remaining boundary](verification/DOUBLE_TRANSITIVITY_ROUTE.md)

## Build and verification

The project pins **Lean 4.33.1** and Mathlib revision **`0df444a360eaa60ab8c11dca51a86af692955474`**.

```sh
bash verification/check.sh --fetch-cache
```

With the dependency cache already present:

```sh
bash verification/check.sh
```

The script builds every project module in dependency order, checks the umbrella imports, checks the public theorem contracts, audits every project and vendored proof declaration, and independently recomputes the finite Appell certificate. [GitHub Actions](.github/workflows/verify.yml) runs the same command.

The audit permits only `propext`, `Classical.choice`, and `Quot.sound`. Inspect theorem types as well as logical axioms:

```lean
import Laguerre
#check Laguerre.root_modulus_theorem
#check Laguerre.exists_quarter_parameter_arithmetic
#check Laguerre.uniform_from_two_logarithmic_estimates
#print axioms Laguerre.root_modulus_theorem
#print axioms Laguerre.hermiteOddJetSurjectivity
```

[Verification details](verification/README.md) · [Manuscript coverage](verification/REVIEW.md) · [Latest arithmetic proof](verification/QUARTER_ROOT_PARAMETER_PROOF.md) · [Continuation record](verification/CONTINUATION_2026-11-28.md) · [PNT provenance](PrimeNumberTheoremAnd/PROVENANCE.md) · [Jordan provenance](PrimeCycleJordan/PROVENANCE.md) · [Finite-group source provenance](third_party/SocleProduct_PROVENANCE.md)
