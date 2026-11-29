# Reading the manuscript alongside the Lean proofs

Khai-Hoan Nguyen-Dang, *Uniform irreducibility and Galois groups of generalized Laguerre polynomials*, Hexagon 2611.00087. Numbering follows the [author's revised manuscript](../paper/Generalized_Laguerre_Revised.tex). The manuscript source is preserved; the status descriptions below distinguish its mathematical claims from the results currently checked in Lean.

## Theorem 1.1: complete effective statement

[TheoremOneOne](../Laguerre/TheoremOneOne.lean) gives a computable natural cutoff and proves the full uniform arithmetic conclusion:

```lean
def theoremOneOneCutoff : ℕ :=
  EffectiveCutoff.uniformArithmeticCutoff 2000000

theorem theorem_one_one_effective : UniformFrom theoremOneOneCutoff
```

`theorem_one_one_effective_explicit` writes out the actual rational irreducibility and alternating subgroup of the Galois permutation action on the complex roots. The same fixed cutoff works for every positive integral parameter, including arbitrary growth with the degree. The existing existential interfaces `theorem_one_one` and `theorem_one_one_explicit` use this specified cutoff as their witness.

The proof supplies the varying-rank scalar and simultaneous logarithm estimates, the explicit prime estimate, and every factor and group-theoretic bound internally. No logarithmic, classification, interpolation, cycle-existence, or prime-distribution proposition remains a parameter of the public theorem. The older conditional assembly lemmas retain their original types.

### The effective-computability clause

The cutoff is a closed definition using natural arithmetic, powers, factorials, maxima, and finite recursions. It contains no chosen eventual threshold or real ceiling. The [quantitative proof note](EFFECTIVE_CUTOFF_STATUS.md) gives every constituent formula. The final three-way maximum combines `uniformIrreducibilityCutoff 2000000`, `primitiveCutoff 2000000`, and `primitiveAlternatingCutoff 2000000`.

[ExplicitChebyshev](../Laguerre/ExplicitChebyshev.lean) proves the actual Chebyshev bound `|θ(x) - x| ≤ 5*x/(log x)^2` for `x ≥ exp 2000000`. Sixteen quantitative arithmetic modules propagate this certificate through shrinking prime intervals, prime counts, finite node allocations, semiprime widths, block exclusions, primitivity, and alternating containment. The specified small-parameter cutoff is `3^50000002`.

The cutoff is extremely coarse. The definition supplies a finite computational recipe and the theorem proves its uniform implication; the decimal value and the resulting enormous global reducibility search have not been evaluated. The logical proofs use the standard classical axioms listed in the verification guide.

### Completed ingredients and stronger unconditional ranges

The scalar coefficient `2^65 * 50000^4`, explicit prime-product and nearby-height constants, and natural multiform recurrence at rank 33 are used in the effective proof. [EffectivePrimitivity](../Laguerre/EffectivePrimitivity.lean) and [EffectivePrimitiveGalois](../Laguerre/EffectivePrimitiveGalois.lean) supply the complete structural cutoffs. The actual main proof follows these specified bounds, as detailed in the [cutoff proof](EFFECTIVE_CUTOFF_STATUS.md).

- [SlabScalarEstimate](../Laguerre/SlabScalarEstimate.lean) proves the varying-rank scalar bound with absolute constant `C` and logarithmic power 4. The pure torus construction retains the exact binomial equation count, uses multiquadratic separation at half-integers, and halves torus degrees until a nonzero constant would vanish. [Detailed proof](SCALAR_LOGARITHM_PROOF.md).
- [MultiformRankReduction](../Laguerre/MultiformRankReduction.lean) proves the positive-rational multiform estimate with height factor `Ω^(1/t)` and logarithmic exponent `4r`, for every `1≤t≤r`. The finite rank range 9–33 gives `WeakIntegralEightLogarithmEstimate C 132` for one absolute `C>0`. Its proof constructs a Siegel auxiliary polynomial, propagates mixed vanishing analytically, applies the generic algebraic zero estimate, and descends through a bounded character system. Square systems and unbalanced heights are handled explicitly.
- [WeakIntegralLogarithms](../Laguerre/WeakIntegralLogarithms.lean) applies that weaker logarithmic factor to the actual nearby-node data and excludes the entire surviving imaginary two-block window. The sharper literal Loxton/Stewart proposition remains an optional historical interface; its exact numerical form is not asserted by the new theorem.
- [SquareRootArithmetic](../Laguerre/SquareRootArithmetic.lean) proves both arithmetic conclusions for `log s≤sqrt n*log n/5000`, and at the sharper exact cutoff `4915200*(log(s+n)/log n)^2≤n`. The denominator-sensitive Farey argument improves the earlier fourth-root region.
- [MultiformGaloisConsequences](../Laguerre/MultiformGaloisConsequences.lean) combines the unconditional Galois implication with the elementary reducible-parameter cap. Both conclusions therefore hold when `2n log n≤log s`, in every sufficiently large degree of either parity. The retained counterexample-window theorem confines a hypothetical exception to reducibility in `sqrt n*log n/5000<log s<2n log n`; the completed scalar argument now excludes this last interval beyond one common threshold.
- [BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean) supplies the fixed-eight rational estimate with coefficient `2^128` from the complete checked Baker–Wüstholz proof. The prime-rank and quotient-independence results in [ArithmeticRankObstructions](../Laguerre/ArithmeticRankObstructions.lean) remain proved refinements; their former imaginary two-block alternative is now impossible above a common threshold.
- [HermiteOddJetRank](../Laguerre/HermiteOddJetRank.lean) proves the odd-jet rank and constructs bounded integral analytic jets. The actual imaginary block-height bound is `log s<1000n⁶ log n`. The manuscript's sharper fourth-power intermediate bound is not claimed, because the proved sixth-power bound already suffices.
- [PositiveDiscriminant](../Laguerre/PositiveDiscriminant.lean) proves negative discriminant in degrees `2` or `3 (mod 4)` for every positive rational parameter. Once alternating containment is known, the discriminant square class determines the exact alternating or symmetric image.
- [RootModulusMain](../Laguerre/RootModulusMain.lean) proves the full root-modulus measure theorem independently of the arithmetic inputs.

The retained classification interfaces and their family-specific exclusions are compatible alternatives. `InnerSoclePrimitiveClassification` and the sharper historical logarithmic propositions are not assumptions of the current all-parameter Galois result. The [group proof note](DOUBLE_TRANSITIVITY_ROUTE.md) and [logarithmic review](LOGARITHMIC_INPUT_REVIEW.md) explain the distinction.

## Corollary 1.2: finite and effective exceptions

The fixed-degree reducibility estimate is proved exactly:

$$
 n\ge2,\quad s>0,\quad H_{n,s}\text{ reducible}
 \quad\Longrightarrow\quad
 s<\left\lfloor n^2/4\right\rfloor^n.
$$

[ExceptionalPairsSearch](../Laguerre/ExceptionalPairsSearch.lean) gives a terminating Boolean search for proper integral factors and an exact finite set of reducible positive parameters in each fixed degree. [ReducibleExceptions](../Laguerre/ReducibleExceptions.lean) assembles those rows below a supplied uniform cutoff. [TheoremOneOne](../Laguerre/TheoremOneOne.lean) now supplies that cutoff as `theoremOneOneCutoff`: the computable finite set `effectiveReduciblePairs` contains exactly all reducible positive integral pairs, by `mem_effectiveReduciblePairs`. Thus the reducibility part has both a finite-set witness and a checked exact specification. The enormous search has not been executed.

The full corollary also includes irreducible specializations whose Galois group does not contain the alternating group. [Effective](../Laguerre/Effective.lean) proves the relevant finite-group orbit and decomposition criteria and the finite-list assembly. The passage from places at infinity to effectively bounded integral points requires arithmetic Runge theory, which is not formalized here. General computable fixed-degree Galois-exception rows and the full exact finite set have not yet been constructed.

### Small degrees and the remaining arithmetic Runge bridge

[LowDegreeArithmetic](../Laguerre/LowDegreeArithmetic.lean) excludes every positive integral exception in degrees one through four. The actual quadratic and cubic Galois images are symmetric. The quartic image is alternating exactly when `(s+1)^2 = 3*u^2+1` for some natural number `u`, and is symmetric otherwise.

[EffectiveRungeGroups](../Laguerre/EffectiveRungeGroups.lean) supplies the proved prime-cycle theorem to the historical orbit argument. Its `multiple_orbits_hermite_inertia_proved` has no external Jordan premise. It proves more than one orbit for any subgroup satisfying the displayed normalizer and Hermite-cycle hypotheses, in every degree at least five.

The remaining step is arithmetic. The actual formal Laurent roots and reflection must be identified with inertia and the decomposition group at parameter infinity; the resulting coset orbits must be related to closed points on each intermediate cover; specialization must produce the relevant rational points; and an effective integral-point bound must be proved. A sufficient concrete output for the arithmetic bounding step would be a computable `galoisExceptionBound n` bounding every positive integral irreducible specialization whose Galois image omits the alternating group. This has not yet been constructed. A bound supplies finitely many candidates; an exact executable Galois-exception row additionally needs a proved decision procedure for the Galois-group condition. The existing Boolean search decides reducibility, while `Effective.exceptionalPairsBelow_spec` assumes supplied exact rows.

The mathematical reference is [Levin, Theorem 1.2](https://www.numdam.org/article/JTNB_2008__20_2_385_0.pdf): the number of components of the pole support over the base field must exceed the number of allowed places. For integral parameters over the rationals, the condition is at least two components over the rationals; merely counting geometric branches is insufficient. The finite-group orbit theorem does not by itself establish this arithmetic correspondence or the effective bound.

## Theorem 1.3: complete root-modulus statement

[`root_modulus_theorem`](../Laguerre/RootModulusMain.lean) applies to any `n≥2` and any continuous map `α:(0,∞)→ℂ` satisfying the actual root equation. It proves existence and uniqueness of a finite positive measure `μ` on `[0,n−1]`, absolutely continuous with respect to interval Lebesgue measure, such that

$$
 |\alpha(s)|=s+\int_{[0,n-1]}\frac{s}{s+t}\,d\mu(t).
$$

The same statement exposes a purely imaginary Hermite root `w` and the actual matching limit

$$
 \frac{\alpha(s)+s}{\sqrt{s}}\longrightarrow w,
 \qquad
 \mu([0,n-1])=\frac{n-1}{3}+\frac{(\operatorname{Im}w)^2}{6}.
$$

The internal Hermite polynomial has generating series `exp(Tz+z²/2)`. The theorem explicitly proves that `|Im w|` is a zero of Mathlib's probabilists' Hermite polynomial and that `α(s)=-s+w√s+O(1)`. The branch matching, bounded remainder, and mass use the same root. The theorem also proves smoothness of the excess, strict increase, strict concavity, and

$$
 (-1)^r\frac{d^{r+1}}{ds^{r+1}}\bigl(|\alpha(s)|-s\bigr)>0
 \qquad(r\ge0,\ s>0).
$$

The measure is constructed, not assumed. The proof checks the filled Cayley compactification, disk Schwarz formula, positive weighted pushforward, boundary-support vanishing, Jacobian null-preimage property, and singular-weight integrability by Fatou and dominated convergence. Uniqueness follows from all moments and polynomial approximation. [Complete analytic proof note](ROOT_MEASURE_PROOF.md).

[RootModulusDensity](../Laguerre/RootModulusDensity.lean) identifies the constructed measure with the explicit boundary-density candidate from [RootBoundaryDensity](../Laguerre/RootBoundaryDensity.lean). The exported `actualRootModulus_candidate_spec` proves that candidate's transform and exact mass. Its density is `Im(q(-t+i0))/(π*t)` on the support interval, with the value at zero irrelevant to Lebesgue measure. [RootModulusExactSupport](../Laguerre/RootModulusExactSupport.lean) proves the exact support `[0,n−1−j]` for the smaller conjugate label. The density is positive on every intervening open unit interval and vanishes past that endpoint. [RootOriginLabels](../Laguerre/RootOriginLabels.lean) proves the manuscript's near-origin phase labeling. [RootModulusSharpMain](../Laguerre/RootModulusSharpMain.lean) combines these results with the actual Hermite mass and the strict inequalities `Θ*s/(s+L)<‖α(s)‖−s<Θ`, with no measure or asymptotic premise.

## Corollary 1.4: the exponential Padé table

[PadeTable](../Laguerre/PadeTable.lean) defines the actual normalized numerator and denominator, proves their values at zero, exact degrees, and Taylor contact. [GaloisTransport](../Laguerre/GaloisTransport.lean) transports the actual root permutation images through nonzero scalar multiplication and reflection `X↦−X`.

[`padeTable_uniform_effective`](../Laguerre/TheoremOneOne.lean) proves both conclusions for the actual normalized numerator and denominator, with the same computable cutoff `theoremOneOneCutoff` for the polynomial's own degree, uniformly in the other table index. The existing existential declaration `padeTable_uniform_proved` uses this witness. The retained prime-only and two-input corollaries keep their original hypotheses. Earlier fourth-root, subexponential, near-quadratic, and high-parameter specializations also remain valid, with their exact parameter shifts.

## Other proved results and remaining applications

The detailed declaration map is in [PROOF_MAP](PROOF_MAP.md). In particular:

| Part of the paper | Checked content |
| --- | --- |
| Root geometry and Appendix A | Polynomial identities, gamma integral, real-root counts, strict annulus, strict partial centered trace, actual root continuation, ramified crossings, boundary ordering and sign, ray separation, global Hermite asymptotics, and the root-modulus theorem. |
| Fixed-degree arithmetic | Exact parameter cap, four-fiber trace/radical restriction, generic Eisenstein argument, and both arithmetic conclusions for every positive integral parameter in degrees one through four. The actual quartic image is classified exactly by a Pell equation. |
| Padé and energy estimates | Exact Wronskian, nonzero factor resultant, tangent bound, prime-square obstruction, local packet occupations, actual factor/block projectors, global energy estimate, and quantitative Farey obstruction. |
| Local and finite-group arguments | Actual inertia root packets, prime-cycle Jordan theorem, coprime packet transitivity, pair-block exclusion, subpower block obstruction, many-block witness, real/imaginary quadratic block traces, and elementary two-orbit and small-support arguments. |
| Generic Galois group | Full symmetric action over the rational function field for every characteristic-zero base field and `n≥2`, and primitivity of the actual generic root extension. |
| Appendix B | Lean finite-field/resultant certificates and independent recomputation of all 28 printed residues modulo 479 and the two auxiliary resultant checks. |
| Two-scale Appell family | Actual coefficient and negative-fiber identities, finite exceptional scales, nonzero obstruction determinants, reciprocity and exact coefficient-degree bounds, and uniform rational four-fiber separation for all `2≤c≤n^(1/3472)` outside that set. The convolution strip and full irreducibility application remain unfinished. |
| Trimmed exponentials | The endpoint-valuation irreducibility theorem, exact node reduction, coefficient valuations, weighted Gauss endpoints, and factor-degree restrictions are proved. The actual polynomial is separable at a large-prime node, with discriminant valuation `e*(N-1)`. Actual prime-width inertia cycles give alternating containment and an arithmetic two-node criterion for full symmetric image under irreducibility. General composite-width cyclic inertia and the full uniform parameter-window application remain unfinished. |
| Composita and Jacobian applications | Subdirect-product and sign-vector reductions and the relation to discriminant square classes are proved. The full compositum theorem and the Hodge, Tate, and Jacobian applications are not claimed as complete formalizations. |

The energy constants use proved elementary prime estimates and can differ from the manuscript's sharper intermediate constants. They preserve the inequalities needed by the formal arithmetic deductions. The fixed-polynomial, lcm-budget, small-power, and full eighth-root parameter statements are separate exact theorems; none is described as unrestricted uniformity.

### Trimmed exponentials: exact local scope

Write `e = v_p(u+N)`, where `p` is prime, `p > n`, `1 ≤ N ≤ n`, and `p ∣ u+N`. The actual integer polynomial has the coefficient valuations and residual factorization proved in [TrimmedNodes](../Laguerre/TrimmedNodes.lean). [TrimmedNewton](../Laguerre/TrimmedNewton.lean) gives both weighted Gauss endpoint pairs and the factor occupation `N ∣ e*k`. [TrimmedSeparable](../Laguerre/TrimmedSeparable.lean) proves separability with no extra premise, and [TrimmedDiscriminant](../Laguerre/TrimmedDiscriminant.lean) gives

$$
v_p(\operatorname{Disc}E_{n,u})=e(N-1).
$$

[TrimmedInertia](../Laguerre/TrimmedInertia.lean) proves the packet has exactly `N` roots, inertia fixes every root outside it, and inertia is transitive on the packet if `gcd(N,e)=1`. For prime `N` not dividing `e`, it produces a single `N`-cycle in the actual inertia group, with support equal to the packet. The global cycle theorem chooses a prime ideal above `p` internally.

For rationally irreducible `E(n,u)`, the additional inequalities `n < 2*N` and `N+3 ≤ n` imply alternating containment. The theorem `symmetric_image_of_prime_and_even_nodes` obtains the actual full symmetric complex-root image by adding a second node `M` with `1 ≤ M ≤ n`, even `M`, a prime `q > n` dividing `u+M`, and odd `v_q(u+M)`. These are explicit sufficient arithmetic conditions. The existing endpoint-valuation theorem can supply irreducibility when its own finite-prime gcd condition holds.

The general cyclic tame-inertia generator and composite-width cycle type `(N/g)^g 1^(n-N)`, with `g=gcd(N,e)`, are not yet proved. The manuscript's uniform parameter-window theorem also requires uniform arithmetic witnesses and the global nonsquare-discriminant argument; the local criteria do not by themselves complete that application.

## Primary references and proof trust

- [Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*, Corollary 2.3](https://www.mathnet.ru/eng/im314): source of the unrestricted rational linear-form premise.
- [Stewart, *On heights of multiplicatively dependent algebraic numbers*, Lemma 1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf): source for the sharper historical simultaneous interface. The current application uses the independently proved weaker logarithmic exponent in `MultiformRankReduction`.
- [Hajir, *Algebraic properties of a family of generalized Laguerre polynomials*](https://arxiv.org/abs/math/0406307): fixed-parameter and small-degree context, distinct from uniformity in arbitrary growing parameters.
- [Burness–Guralnick](https://doi.org/10.1016/j.aim.2022.108778): reference for the retained classification-based route; not a premise of the strongest new endpoint.
- [Schomburg's account of Bochert's argument](https://arxiv.org/abs/2209.12049): source context for the elementary doubly transitive support proof; see [provenance](../third_party/DoubleTransitiveSupport_PROVENANCE.md).

The [verification guide](README.md) gives the pinned toolchain, full build, exact theorem contracts, transitive axiom audit, and independent finite calculations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. The mathematical premises of conditional theorems remain visible in their types.
