# Uniform irreducibility and Galois groups of generalized Laguerre polynomials

Lean proofs and verification programs for the paper by **Khai-Hoan Nguyen-Dang**. The family is the monic normalization

$$
H_{n,s}(X)=\sum_{k=0}^n\binom nk(s)_kX^{n-k},
\qquad (s)_k=s(s+1)\cdots(s+k-1).
$$

[Revised manuscript](paper/Generalized_Laguerre_Revised.tex) · [Public preprint](https://hexagonmath.org/pdf/2611.00087v1) · [Verification guide](verification/README.md) · [Detailed proof map](verification/PROOF_MAP.md)

**Theorem 1.1 remains conditional for arbitrary positive integral parameters.** The full Baker–Wüstholz proof is now incorporated and checked on the pinned toolchain, discharging the fixed-eight logarithmic input used in the Galois arguments. The strongest unrestricted endpoint retains only the varying-rank prime estimate and an eight-form simultaneous estimate at ranks 9–33. Finite-group classification and Hermite interpolation are not hypotheses. A complete effective absolute cutoff and the full exceptional-pair enumeration remain unfinished.

**Theorem 1.3 is proved in every degree `n≥2`.** The development constructs the finite positive absolutely continuous measure for every continuous actual root branch, proves uniqueness and the exact Hermite mass, and derives the strict derivative signs in every positive order. The explicit density, branch-dependent exact support, and strict mass bounds are also proved. No representing-measure hypothesis is supplied.

There is also an **unconditional subexponential parameter range** for both arithmetic conclusions: one absolute degree threshold works whenever

$$
\log s\le \frac{1}{16}n^{1/4}\log n.
$$

The threshold is chosen before both the degree and the positive integral parameter. The sharper exact statement allows `log(s+n)/log n≤(n/4800)^(1/4)`. This enlarges the previous eighth-root range and contains every fixed logarithmic-power and polynomial parameter range eventually; it still does not cover arbitrary `s`.

## Main results

Declaration names are in namespace `Laguerre`. The linked source gives each exact type. Numbering follows the revised manuscript.

The new logarithmic cutoff is

$$
Q(n)=\frac{n^2}{128000\cdot 2^{128}(\log n)^7}.
$$

| Manuscript result | Public Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1.1: uniform irreducibility and alternating containment | `uniform_from_prime_and_nonsquare` | [All positive integral parameters, with the two narrowed logarithmic inputs below](Laguerre/BakerWustholzConsequences.lean) |
| Theorem 1.1: unconditional fourth-root height region | `exists_quarter_root_height_arithmetic`, `exists_quarter_parameter_arithmetic` | [One threshold for the exact quotient cutoff and the simpler bound above](Laguerre/QuarterRootParameterArithmetic.lean) |
| Theorem 1.1: unconditional near-quadratic range | `exists_near_quadratic_parameter_arithmetic` | [Both conclusions for `2n log n≤log s≤Q(n)`](Laguerre/BakerWustholzConsequences.lean) |
| Theorem 1.1: unconditional middle range | `exists_middle_parameter_arithmetic` | [Both conclusions for `2n log n≤log s≤n√n`](Laguerre/BakerWustholzConsequences.lean) |
| Theorem 1.1: unconditional unbounded upper range | `exists_high_parameter_arithmetic` | [Both conclusions for `1000n⁶ log n≤log s`](Laguerre/BakerWustholzConsequences.lean) |
| Primitive and odd-degree Galois conclusions | `exists_primitive_containsAlternating`, `exists_odd_degree_containsAlternating` | [No logarithmic-form hypothesis; irreducibility is explicit](Laguerre/BakerWustholzConsequences.lean) |
| Theorem 1.1: previous eighth-root region | `exists_subexponential_parameter_arithmetic` | [One threshold for `log s<n^(1/8)`](Laguerre/SubexponentialParameterArithmetic.lean) |
| Theorem 1.1: explicit logarithmic-power region | `exists_polylog_parameter_arithmetic` | [One threshold for `log s≤(log n)^6`, without external inputs](Laguerre/PolylogParameterArithmetic.lean) |
| Theorem 1.1: entire upper parameter range | `exists_arithmetic_of_logarithms_above_sixth` | [All `log s≥(log n)^6`, with no upper bound on `s`; only the two logarithmic estimates](Laguerre/HighParameterAlternating.lean) |
| Theorem 1.1 in odd degree | `odd_degree_uniform_from_prime` | [The prime estimate alone; the fixed-eight Galois estimate is proved](Laguerre/BakerWustholzConsequences.lean) |
| Uniform irreducibility | `uniform_irreducible_of_matveev` | [Matveev's prime-logarithm estimate is the sole remaining input](Laguerre/UniformIrreducibility.lean) |
| Corollary 1.2: reducible exceptions | `reducibleParameterRow`, `exists_exact_reducible_pairs_of_matveev` | [Executable fixed-degree search](Laguerre/ExceptionalPairsSearch.lean) and [exact finite global assembly conditional on Matveev](Laguerre/ReducibleExceptions.lean); no computed uniform cutoff |
| Corollary 1.2: full effective exception set | `Effective.exceptionalPairsBelow_spec` | [Finite-list assembly](Laguerre/Effective.lean) is proved; effective Runge theory and the Galois exception lists are unfinished |
| Theorem 1.3: root-modulus representation, mass, and derivative signs | `root_modulus_theorem` | [Proved for every continuous actual root branch and every `n≥2`](Laguerre/RootModulusMain.lean) |
| Exact root-modulus density, support, and mass bounds | `OrderedRootLogFamily.sharp_root_modulus_theorem` | [Explicit boundary density, exact support `[0,n−1−j]`, and both strict bounds for every ordered branch](Laguerre/RootModulusSharpMain.lean) |
| Corollary 1.4: exponential Padé table | `padeTable_uniform_from_prime_and_nonsquare` | [The same narrowed inputs, with both actual normalization shifts](Laguerre/BakerWustholzConsequences.lean) |
| Corollary 1.4: unconditional near-quadratic and upper regions | `padeTable_near_quadratic_parameter_arithmetic`, `padeTable_high_parameter_arithmetic` | [Both actual normalized polynomials, with `b+1` and `a+1` shifts](Laguerre/BakerWustholzConsequences.lean) |
| Corollary 1.4: unconditional fourth-root regions | `padeTable_quarter_parameter_arithmetic` | [Both normalized polynomials, with exact shifts and the enlarged logarithmic bounds](Laguerre/QuarterRootParameterArithmetic.lean) |
| Corollary 1.4: previous eighth-root regions | `padeTable_subexponential_parameter_arithmetic` | [Both normalized polynomials, with the exact shifts `b+1` and `a+1`](Laguerre/SubexponentialParameterArithmetic.lean) |
| Generic Galois group | `generic_splittingField_galois_image_eq_top` | [Full symmetric action over the rational function field, in every characteristic-zero base field and `n≥2`](Laguerre/GenericGalois.lean) |
| Small-degree irreducibility | `irreducible_H_three`, `irreducible_H_four` | [Every positive integral parameter, without an external arithmetic input](Laguerre/SmallDegree.lean) |

`ContainsAlternating` means containment in the image of the **actual Galois action on the complex roots**. `UniformFrom N` quantifies over every `n≥N` and every positive integral `s`.

## What the unrestricted arithmetic proof still uses

The strongest current unrestricted endpoint has type

```lean
(hPrime : MatveevPrimeEstimate) {K : ℝ}
(hSL : NonsquareEightIntegerLogarithmEstimate K) :
  ∃ N : ℕ, UniformFrom N
```

| Explicit input | Mathematical content and status |
| --- | --- |
| `MatveevPrimeEstimate` | [One form in a varying number of distinct prime logarithms](Laguerre/LogarithmicForms.lean), with exponential rank dependence and logarithmic dependence on unbounded integer coefficients. This supplies unrestricted irreducibility. [Matveev, Corollary 2.3](https://www.mathnet.ru/eng/im314). The required estimate is not yet proved here. |
| `NonsquareEightIntegerLogarithmEstimate K` | [Eight independent forms in 9–33 independent positive integer logarithms](Laguerre/SquareSimultaneousLogarithms.lean), with rational coefficients and the essential eighth-root height-product bound. One absolute coefficient suffices; the proof internally enlarges it if needed. [The universal source statement is Stewart, Lemma 1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf). The nonsquare lower bound is not yet proved here. |

The [full Baker–Wüstholz proof](BakerWustholz/README.md), including an independent contract for the complete number-field theorem, now proves

```lean
fixedEightRationalLogarithmEstimate_proved :
  FixedEightRationalLogarithmEstimate (2^128)
```

The fixed-eight Galois consequences therefore have no supplied transcendence premise. Write `Q(n)=n²/(128000·2^128·(log n)^7)`. The [seven-base pair argument](Laguerre/NearbyPairLogarithms.lean) and its [near-quadratic refinement](Laguerre/FixedLogarithmQuadraticWindow.lean) prove primitivity for irreducible members when `log s≤Q(n)`, and exclude real quadratic blocks. The simpler window `log s≤n√n` also remains available. The [actual remaining obstruction](Laguerre/BakerWustholzConsequences.lean) is a system of exactly two blocks with an imaginary quadratic block field and `Q(n)<log s<1000n⁶ log n`. The [square eight-form case](Laguerre/SquareSimultaneousLogarithms.lean) is proved independently with coefficient 100. The [actual coordinate basis has rank at least nine](Laguerre/NearbyFullSpanRank.lean), so only the nonsquare ranks remain. [Full proof note](verification/FIXED_RANK_LOGARITHM_PROOF.md)

The earlier `uniform_from_two_logarithmic_estimates` and classification-based interfaces remain available for compatibility. Their stronger inputs are unnecessary in the new endpoint.

The remaining estimates are theorem parameters. The axiom audit checks the proofs of these implications; it does not supply their hypotheses. The existential degree threshold has not been turned into the paper's complete effective numerical cutoff.

### Exact locations of possible counterexamples

One absolute degree threshold suffices for the following alternative, proved as `exists_arithmetic_counterexample_windows`:

| Possible failure | Necessary parameter interval and structure |
| --- | --- |
| Reducibility | `n^(1/4) log n / 16 < log s < 2n log n`. |
| Irreducibility with failure of alternating containment | An actual system of two blocks with imaginary quadratic block field, with `Q(n) < log s < 1000n⁶ log n`. |

In particular, both arithmetic conclusions are unconditional on the near-quadratic interval `2n log n≤log s≤Q(n)` and on the unbounded upper interval `1000n⁶ log n≤log s`, in addition to the fourth-root lower region. In odd degree the unconditional upper interval already starts at `2n log n`. These statements preserve uniformity in the positive integral parameter. They do not prove that the remaining windows contain no exceptions.

## New completed arguments

### Baker–Wüstholz and the exact factor constraints

The vendored proof includes the complete 992-file upstream proof closure, organized into reproducible module checkpoints, its Apache-2.0 notices, source hashes, and explicit compatibility changes. The full theorem is checked against a candidate-free copy of the expected proposition, and every imported proof declaration is audited. The project remains on Lean 4.33.1 and its existing Mathlib revision. [Provenance and reproduction](BakerWustholz/README.md)

The local factor analysis now includes the factorial correction at primes at or below the degree. For a high node and an actual factor of degree `d`, the new theorems produce an occupation `d−j≤κ≤d` with `(n−j)∣(v_p(s+j+1)+v_p(n!))*κ`, under the explicit local residue conditions. Their higher-digit version also proves `n≤2d*v_p(s+j+1)+2j`. A checked one-node example explains why the parameter cap and a radical bound alone cannot control all exceptional primes. [Exact hypotheses and proof](verification/HIGH_NODE_FACTOR_PROOF.md)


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
#check Laguerre.uniform_from_prime_and_nonsquare
#check Laguerre.exists_arithmetic_counterexample_windows
#print axioms Laguerre.fixedEightRationalLogarithmEstimate_proved
#print axioms Laguerre.root_modulus_theorem
#print axioms Laguerre.hermiteOddJetSurjectivity
```

[Verification details](verification/README.md) · [Manuscript coverage](verification/REVIEW.md) · [Latest arithmetic proof](verification/QUARTER_ROOT_PARAMETER_PROOF.md) · [Continuation record](verification/CONTINUATION_2026-11-28.md) · [Baker–Wüstholz provenance](BakerWustholz/README.md) · [PNT provenance](PrimeNumberTheoremAnd/PROVENANCE.md) · [Jordan provenance](PrimeCycleJordan/PROVENANCE.md) · [Finite-group source provenance](third_party/SocleProduct_PROVENANCE.md)
