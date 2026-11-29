# Review of candidate logarithmic-form dependencies

Source review begun on **2026-11-27** and updated during the **2026-11-29** continuation. The complete Baker–Wüstholz development is imported and checked on the pinned Lean version. Its generic auxiliary-function and zero-estimate infrastructure also supports the new unconditional multiform proof. Other external candidates below are historical source and parameter reviews; they are not represented as imported or fully rebuilt here.

## Current formal boundary

The simultaneous-logarithm blocker has been removed. The theorem
`Multiform.exists_weak_integral_eight_logarithm_estimate` in
[MultiformRankReduction](../Laguerre/MultiformRankReduction.lean) proves

```lean
∃ C : ℝ, 0 < C ∧ WeakIntegralEightLogarithmEstimate C 132
```

It is an unconditional instance of the exact predicate used by the application, not a renaming of an assumed lower bound. The fixed-eight scalar Baker–Wüstholz estimate is also proved. Consequently [MultiformGaloisConsequences](../Laguerre/MultiformGaloisConsequences.lean) proves that every sufficiently large irreducible member with positive integral parameter contains the alternating group, uniformly in that parameter.

The varying-prime scalar estimate is now proved as well. The arithmetic interface is
[ExponentialPrimeLogarithmEstimate](../Laguerre/ExponentialPrimeLogarithms.lean): for absolute `C≥1` and fixed `k`,

$$
\log\left|\sum_i b_i\log p_i\right|
>-C^r\left(\prod_i\log p_i\right)
\left(1+\log B+\sum_i\log p_i\right)^k
$$

for distinct primes, bounded integral coefficients, and a nonzero form. [SlabScalarEstimate](../Laguerre/SlabScalarEstimate.lean) proves an instance with `k=4` and one absolute `C`, including the actual analytic cycle and terminal contradiction. [ExponentialPrimeConsequences](../Laguerre/ExponentialPrimeConsequences.lean) and [TheoremOneOne](../Laguerre/TheoremOneOne.lean) use it to prove unrestricted uniform irreducibility and alternating containment. The sharper numerical `MatveevPrimeEstimate` remains a retained interface; its exact constant is not asserted by this new proof. [Full scalar proof note](SCALAR_LOGARITHM_PROOF.md).

The original `uniform_from_prime_and_integral` and `uniform_from_prime_and_nonsquare` theorems retain their stronger inputs for compatibility. Their displayed hypotheses no longer describe the current simultaneous proof boundary. The bounded common denominator and transfers `K↦K+1` for actual forms and `K↦33K+33` for general rational matrices remain proved arithmetic lemmas.

The natural coefficients and all downstream degree thresholds have now been extracted. [TheoremOneOne](../Laguerre/TheoremOneOne.lean) proves `UniformFrom theoremOneOneCutoff`, with the actual [explicit Chebyshev estimate](../Laguerre/ExplicitChebyshev.lean) supplied internally. The [cutoff proof note](EFFECTIVE_CUTOFF_STATUS.md) records the complete natural expression; the historical source reviews below remain unchanged in scope.

## The completed multiform proof

For every `1≤t≤r`, [MultiformRankReduction](../Laguerre/MultiformRankReduction.lean) supplies `C>0` such that every `RationalLogSystem r t` has a form satisfying

$$
|\Lambda_i|>\exp\!\left(-C\,\Omega^{1/t}(\log(B\Omega))^{4r}\right).
$$

The system contains positive rational bases with independent real logarithms, independent integer coefficient rows, logarithmic height bounds `A_j≥2`, and an entry bound `B≥4`; `Ω=∏A_j`. The constant depends on the fixed ranks, not on the bases, coefficients, or height caps. A finite maximum yields one constant at `t=8`, `9≤r≤33`, with exponent 132.

The proof uses the following checked constructions.

1. [IntegerKernelProjection](../Laguerre/IntegerKernelProjection.lean) constructs bounded integer directions in the common kernel of the form rows and an exact nearby projection of the logarithm vector. [MultiformSiegel](../Laguerre/MultiformSiegel.lean) supplies primitive integer auxiliary coefficients with a quantitative height bound. The actual derivative equations and their row heights are assembled in [MultiformAuxiliary](../Laguerre/MultiformAuxiliary.lean) and [MultiformAuxiliaryRows](../Laguerre/MultiformAuxiliaryRows.lean).
2. The analytic modules prove coefficient-mass bounds, denominator-based discreteness on the rational orbit, perturbation estimates, mixed-derivative algebra, and Taylor bounds. [MultiformPropagation](../Laguerre/MultiformPropagation.lean) uses the generic checked contour interpolation theorem to propagate exact vanishing. No simultaneous estimate is assumed at this step.
3. [MultiformZeroEstimate](../Laguerre/MultiformZeroEstimate.lean) invokes the arbitrary-direction algebraic zero estimate from the vendored Baker–Wüstholz development. [MultiformProperRank](../Laguerre/MultiformProperRank.lean) and [MultiformConstruction](../Laguerre/MultiformConstruction.lean) rule out the full-rank alternative with the chosen numerical parameters and retain a primitive proper character system.
4. [MultiformQuotientForms](../Laguerre/MultiformQuotientForms.lean) reconstructs the reduced form rows with exact integer identities and bounds. [MultiformReducedSystem](../Laguerre/MultiformReducedSystem.lean), [MultiformQuotientBudgets](../Laguerre/MultiformQuotientBudgets.lean), and [MultiformBalancedReduction](../Laguerre/MultiformBalancedReduction.lean) control the rational monomial bases, height product, coefficients, and smallness. Unbalanced heights use a separate column elimination; square systems use the elementary determinant estimate. Strong induction on rank gives the exponent `4r`.
5. [WeakIntegralLogarithms](../Laguerre/WeakIntegralLogarithms.lean) removes the actual common denominator and proves that any fixed logarithmic power suffices on `n≤log s≤n⁷`. The exponent 132 instance therefore excludes the full actual imaginary two-block window, giving the unconditional Galois implication.

This is weaker than the precise Loxton/Stewart logarithmic factor quoted below, but it retains the essential `Ω^(1/t)` dependence. The exact historical constants and sharper logarithmic exponents have not been claimed as consequences. In particular, the new theorem does not silently identify `WeakIntegralEightLogarithmEstimate` with `IntegralNonsquareEightLogarithmEstimate` or the fully general algebraic-coefficient theorem.

The complete Baker–Wüstholz theorem also supplies the unconditional prime-rank restrictions in [BoundedPrimeIrreducibility](../Laguerre/BoundedPrimeIrreducibility.lean). Those restrictions exclude any prescribed fixed rank but do not by themselves provide the scalar varying-rank estimate above; that estimate is supplied by the separate dyadic torus construction. The [earlier refinement note](ARITHMETIC_REFINEMENTS_2026-11-29.md) preserves their constants and quantifier order.

## The original interface and the dependence needed by the argument

`Laguerre.MatveevRationalEstimate` quantifies over arbitrary finite families of
positive rational bases `a i / b i`, integer coefficients `c i`, and admissible
logarithmic height bounds `A i`. For a nonzero form `Lambda` it requires

```text
log |Lambda| > -2^(6*t+20) * (product_i A_i) * (1+log B),
t = number of terms, |c_i| <= B.
```

The dependence on the data matters in two distinct places.

* The reducible-fiber argument allows a varying number of prime logarithms.
  Its proof absorbs `product_p (64 log p)` into an arbitrary positive power
  of the radical. A constant with uncontrolled dependence on the prime family
  does not supply this step.
* The many-block argument uses at most eight rational bases. One height may
  have size `log(s)/P`, where the width prime `P` is comparable to the degree
  `n`; the other heights are bounded by powers of `log n`. A lower bound
  linear in that one large height permits absorption of `log(s)/n`. A bound
  involving a fixed power greater than one of the *sum* of all heights does
  not give that absorption.

Thus an ineffective constant for each fixed family, a qualitative
nonvanishing theorem, or an explicit estimate with unsuitable height
dependence cannot simply replace those quantitative interfaces.

The earlier `uniform_from_two_logarithmic_estimates` and
`uniform_from_prime_and_nonsquare` endpoints retain their original inputs.
The retained `uniform_from_prime` and `uniform_from_exponential_prime`
assembly lemmas need only a scalar prime estimate. `TheoremOneOne` now
supplies the proved flexible instance internally. The fixed-eight rational
estimate is a theorem with coefficient `2^128`, and the sufficient
simultaneous estimate is proved by the multiform construction above.
Classification is removed by the proved inertia and width-counting
arguments. No logarithmic estimate is declared as an axiom.

## Elementary logarithmic results proved in this repository

`RationalLogGap.lean` now proves, for every finite family of positive natural
numerators and denominators and arbitrary signed integral coefficients,

```text
Lambda = sum_i c_i (log a_i - log b_i) != 0,
log a_i <= A_i, log b_i <= A_i
  ==> log |Lambda| > -sum_i |c_i| A_i.
```

The theorem is `rational_log_form_elementary_lower_bound`. It permits
cancellation and unreduced rational bases. Its proof writes the exponential
of the form as a ratio of two positive integers, uses their integer
separation, and bounds both logarithmic heights. It does not invoke a
transcendence theorem.

The same module proves the exact requested Matveev inequality whenever this
elementary height sum fits within the Matveev budget, and supplies two concrete
sufficient conditions. The strongest bounded-coefficient endpoint is
`matveev_of_coefficient_bound_le_two_pow_twenty_six`: for arbitrary finite
rank, the original height floor `A_i >= 4/25`, and
`1 <= B <= 2^26`, the full inequality with the constant `2^(6*t+20)` holds,
including cancellation. This uses
`sum_i (64 A_i) <= product_i (64 A_i)` and the positive height floor.
The other sufficient condition, `matveev_of_coefficient_budget`, assumes
`A_i >= 1` and `B*t <= 2^(6*t+20)*(1+log B)`.

All four public endpoints compile on this project's pinned Lean **4.33.1**.
Their transitive axiom checks report only `propext`, `Classical.choice`, and
`Quot.sound`. The exact historical `MatveevRationalEstimate` is not
proved with its stated sharp constant and logarithmic factor. The elementary
bound in this section depends linearly on the coefficient sizes, whereas
that interface requires logarithmic dependence on their maximum. The
separate dyadic torus proof does prove the flexible varying-rank prime
bound used by `theorem_one_one`.

## Candidate sources and their exact limitations

### 1. van der Poorten--Loxton for rational primes

Repository: [`plby/lean-proofs`](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e),
commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`.

Read the following files under `src/latest/ErdosProblems/Erdos240/`:

* [`RationalPrimeBaker.lean`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos240/RationalPrimeBaker.lean): definition `HasUniformRationalPrimeLogBounds`.
* [`BakerSourceFinalAssemblyIndependent.lean`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos240/BakerSourceFinalAssemblyIndependent.lean): endpoint `uniform_rational_prime_log_lower_bound`.
* [`BakerParameters.lean`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos240/BakerParameters.lean): `kSeed`, `k`, `C`, and the actual prime-valued parameter record.
* [`BakerSourceOversizedConstantUniform.lean`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos240/BakerSourceOversizedConstantUniform.lean) and [`BakerSourceUniformConstantIndependent.lean`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos240/BakerSourceUniformConstantIndependent.lean): constant assembly.

The proved endpoint has the quantifier order

```text
for each fixed finite injective family of old primes a,
there exists K(a)>0,
for every fresh prime p, coefficient bound B, and admissible c,d,
  exp(-K(a)*log(p)*log(B)) <= |sum_i c_i log(a_i)+d log(p)|.
```

The final argument supplies its auxiliary-function obligations; the endpoint
does not take the logarithmic lower bound as an additional hypothesis.
Nevertheless, `K` depends on the whole old-prime family. Extracting the
displayed choices does not recover the estimate needed here: for source rank
`r`, `kSeed = (64*(r+1))^(6*(r+1))`, `k` is larger than this seed, and the
source constant already includes `C = k^2`, followed by further enlargements.
This rank loss is of order `exp(O(r log r))`, rather than the exponential
rank factor used by `prime_log_product_bound` in this repository.

The source is also genuinely restricted to primes. Its parameter record
requires `old_prime`, `new_prime`, distinctness, and freshness; its radical
descent uses independence of thirteenth-root prime monomials. The eight bases
in the many-block construction are arbitrary rational numbers and cannot be
passed to this interface. A suitable generalization would require additional
proved arithmetic, including a quantitatively controlled multiplicative-basis
reduction. No such generalization is asserted by the present review.

### 2. A Fel'dman bound uniform under a total-height cutoff

Repository: [`michael-haufschild-gib/hgt`](https://github.com/michael-haufschild-gib/hgt/tree/dcc9dd746087455f3280612cbce019b5823e7f5b),
commit `dcc9dd746087455f3280612cbce019b5823e7f5b`; declared Lean version **4.32.2**.

The relevant files are in `formal/GaloisForLFunctions/RHTower/Matveev/`:
[`EffectiveBaker.lean`](https://github.com/michael-haufschild-gib/hgt/blob/dcc9dd746087455f3280612cbce019b5823e7f5b/formal/GaloisForLFunctions/RHTower/Matveev/EffectiveBaker.lean),
[`FeldmanParameters.lean`](https://github.com/michael-haufschild-gib/hgt/blob/dcc9dd746087455f3280612cbce019b5823e7f5b/formal/GaloisForLFunctions/RHTower/Matveev/FeldmanParameters.lean), and
[`FeldmanStageGain.lean`](https://github.com/michael-haufschild-gib/hgt/blob/dcc9dd746087455f3280612cbce019b5823e7f5b/formal/GaloisForLFunctions/RHTower/Matveev/FeldmanStageGain.lean).

`exists_feldman_pivot_bound (m Wb)` proves an exponent `C0>0` uniform over
injective prime families `p : Fin (m+1) -> Nat` with `sum log(p_i) <= Wb`:

```text
exp(-C0*(log B+2)) <= |sum_i b_i log(p_i)|
```

when the distinguished coefficient is positive and bounds the others in
absolute value. The proof uses a Siegel auxiliary function, extrapolation,
and coefficient vanishing; the lower bound is not an endpoint hypothesis.

Its parameters still do not fit the present application. The construction
chooses `R` satisfying

```text
4*(1000*Wb)^((m+1)*(m+2))*(R+1)^((m+1)*(m+3)) <= 2^R,
q = (1000*Wb*(R+1))^(m+1)*(R+1),
M = 1000*Wb*q,  c = 16*(m+1)*(R+1)*q.
```

`feldmanLambdaExponent` contains the positive term `10*M^2*2^R*c`.
Consequently the displayed construction has large powers of the common
height cutoff. It supplies neither the required varying-rank radical bound
nor a bound linear in the distinguished large rational height.

### 3. The HOL Light Baker core port

Repository: [`mccorvie/riemann-masullo`](https://github.com/mccorvie/riemann-masullo/tree/6dfe34ef2ef48f1f2c2cfd2274b73663a0eac07c),
commit `6dfe34ef2ef48f1f2c2cfd2274b73663a0eac07c`; declared Lean version **4.36.0**.

Read [`Baker/Explicit.lean`](https://github.com/mccorvie/riemann-masullo/blob/6dfe34ef2ef48f1f2c2cfd2274b73663a0eac07c/RiemannMasullo/ForMathlib/NumberTheory/Transcendental/Baker/Explicit.lean)
and [`Baker/Param.lean`](https://github.com/mccorvie/riemann-masullo/blob/6dfe34ef2ef48f1f2c2cfd2274b73663a0eac07c/RiemannMasullo/ForMathlib/NumberTheory/Transcendental/Baker/Param.lean).

`baker_core_explicit` has an actual proof and explicit `bakerQreq` and
`bakerCexp`. It takes algebraic equations for the exponentials of the
logarithms, bounded-relation independence, and explicit numeric parameter
inequalities. These are substantially stronger source material than a
qualitative nonvanishing theorem.

For rational bases the degree parameter can be one. Even then,
`bakerQreq` includes a term proportional to `(8*M+75)*(6*M)^(t+3)`, and
`bakerCexp` includes `q^(bakerE1(t,1)+1)`. The common height budget `M`
therefore enters with a large power. The same distinguished-height mismatch
persists. The existential wrapper `baker_core_exists` does not improve that
dependence.

### 4. An ineffective measure for each rational family

Primary source: [arXiv:2611.30820v1](https://arxiv.org/abs/2611.30820v1),
*Linear forms in logarithms of rational numbers: an ineffective measure with
the best possible exponent*. Its ancillary
[`N_LOGS.md`](https://arxiv.org/src/2611.30820v1/anc/docs/N_LOGS.md) and
[`NLOG_LEAN_INDEX.md`](https://arxiv.org/src/2611.30820v1/anc/docs/NLOG_LEAN_INDEX.md)
identify `QuadraticPi.NLogTarget.measure_all` and
`nLog_linearForm_lowerBound`.

The documented quantifier order fixes the positive multiplicatively
independent rational tuple `a` and `epsilon>0` before choosing `C>0`, then
bounds all nonzero integral coefficient vectors by
`C*height(h)^(-t-epsilon)`. It does not bound `C` in terms of the varying
rational heights. That quantifier order cannot discharge either uniform
estimate above. This review did not rebuild the ancillary development.

### 5. Statements and partial infrastructure

The pinned [LeanEval manifest](https://github.com/leanprover/lean-eval/blob/f03b744959aac50ab1dd8ee2d4dd4397df5d4e6f/manifests/problems/bakerWustholz_linearForms_logs.toml)
identifies `bakerWustholz_linearForms_logs` as a benchmark hole. That manifest is the challenge, not the separate candidate proof now imported below.
The [atlas wanted module](https://github.com/facebookresearch/atlas-lean/blob/fc8113501acd464d53750e6eb1bed470e4b95873/WantedExt/NumberTheory/BakerWustholzWanted.lean)
is a wanted statement, not a reusable proof.
TauCeti's [Waldschmidt interpolation directory](https://github.com/TauCetiProject/TauCeti/tree/557dcf0fc5cc930bb3dd80a7f1aff6d8f2288647/TauCeti/NumberTheory/Transcendental/Waldschmidt/Interpolation)
provides actual matrix, rank, denominator, and entry-size lemmas, but the
inspected directory does not supply the complete numerical lower-bound
endpoint. Its [unit-equation exponent theorem](https://github.com/TauCetiProject/TauCeti/blob/557dcf0fc5cc930bb3dd80a7f1aff6d8f2288647/TauCeti/NumberTheory/UnitEquation/ExponentBound.lean)
explicitly takes the logarithmic lower bound as `hLB`.

## Reproduction and scope

To reproduce the central checks, inspect the pinned files and compare the
full types of the named endpoints, then follow the definitions of their
constants. In this repository, inspect `MatveevRationalEstimate`,
`MatveevPrimeEstimate`, `prime_log_product_bound`, and the height budgets in
`BlockHeightLogForm.lean`. A future import also needs a compatible build,
transitive axiom audit, license attribution, and comparison of actual
definitions; theorem names and a reported standard-axiom list alone do not
establish the required statement.

The searches also covered the primary `openai/math` and `LeanPool/lean-pool`
repositories. No compatible endpoint was found in this bounded review.
This is not a claim that no such formalization exists elsewhere.

## Historical sharper interface: the Loxton/Stewart bound

The checked primary sources are C. L. Stewart, *On heights of multiplicatively
dependent algebraic numbers*, Acta Arithmetica **133** (2008), 97–108
([author-hosted PDF](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf),
the setup on p. 102 and Lemma 1 on p. 103), and J. H. Loxton,
*Some problems involving powers of integers*, Acta Arithmetica **46** (1986),
113–123 ([original scanned PDF](https://matwbn.icm.edu.pl/ksiazki/aa/aa46/aa4622.pdf)).
Loxton's original Theorem 4 and its setup on printed pp. 114–115 were
retrieved and visually inspected. They give the same simultaneous bound
with constant $(16nd)^{200n}$, allowing an additional algebraic constant
term in each form; the homogeneous specialization is the estimate used
here. Section 3 outlines a multivariable auxiliary-function argument.
Retrieving the source does not formalize its exact statement. The current application is instead discharged by the weaker, independently proved multiform estimate above.

Stewart assumes $r\ge2$ multiplicatively independent nonzero algebraic
bases, $t\ge1$ forms, and an algebraic coefficient matrix of rank $t$.
The logarithms are principal. If the polynomial heights satisfy
$H_0(\alpha_j)\le A_j$, $H_0(b_{ij})\le B$, with $A_j,B\ge4$, then
$$
 \max_i|\Lambda_i|>
 \exp\!\left(-(16rd)^{200r}(\Omega\log\Omega)^{1/t}\log(B\Omega)\right),
 \qquad \Omega=\prod_{j=1}^{r}\log A_j.
$$
Here $d$ is the degree of the field generated by all bases and
coefficients. In our intended specialization all are rational, so $d=1$;
for a reduced rational $a/b$, $H_0(a/b)=\max(|a|,|b|)$.
Thus a bound on coefficient magnitudes alone does not suffice: their
denominators must also be controlled. Stewart explains the historical
rank-loss problem in the perfect-power application on p. 101.

### Check of the specialized arithmetic and constants

The following records the derivation for the **sharper historical interface**. Its arithmetic and numerical reduction is checked in Lean, conditional on the literal Loxton/Stewart input. It is distinct from the now-completed weaker multiform proof.
Put $L=\log s$, $u=\log n$, $U=\max(1,L/n)$, and $T=\log(nL)$.
The hypothesis has $n\ge3$, $2u\le L$, and $2\le H\le L$, hence
$L>2$ and $T>1$. Its eight forms use at most 33 original integer bases:
one reference node, eight extracted roots, eight cofactors, and at most
sixteen exceptional primes. Omit 1 and repetitions, then select a maximal
independent **subfamily of that original list**, of size $8\le r\le33$.

Every original base has logarithmic height at most $2L$; its prime
valuations are consequently at most $4L$. Selecting $r$ prime
coordinates with a nonsingular valuation matrix $V$, the Leibniz
determinant estimate and Cramer's rule give
$$
 D_0=r!(4L)^r,\qquad
 |\det V|\le D_0,\qquad |\text{coordinate numerator}|\le D_0.
$$
The same denominator $\det V$ must be retained for all coordinates.
Each form has at most five original terms with integer coefficients of
magnitude at most $n$, giving transformed rational heights at most
$$
 B_0=5nD_0.
$$
Relations on the selected coordinates extend to every prime because
the original valuation vectors lie in the full span and restriction to
the selected coordinates is injective on that span. This justification is now proved in the quantitative coordinate formalization.

The admissible logarithmic height caps for cofactors, extracted roots,
exceptional primes, and the reference node are respectively
$H,4U,2u,2L$. All exceed $\log4>1$, so deleting repeated or dependent
bases decreases the padded height product. Therefore
$$
 \Omega\le2L(16HUu^2)^8,\qquad
 \log\Omega\le66T,\qquad \log(B_0\Omega)\le2000T.
$$
These deliberately loose bounds are uniform on the displayed domain.
Combining the simultaneous lower bound with
$0<\max_i|\Lambda_i|\le n/s$, and raising to the eighth power, gives
$$
 L^7\le C H^8u^{16}U^8T^9.
$$
For example, the checked bookkeeping permits the universal choice
$C=132\cdot64000^8\cdot528^{52800}$. This numerical expression is now kernel checked in
`NearbyLoxtonReduction.lean`; the only remaining premise of that reduction is
`SimultaneousRationalLogarithmLowerBound`.

### Exact retained conditional interface

`NearbyBlockWitness.lean` proves the actual nine-node arithmetic witness.
`NearbyLogForms.lean` proves the independent log ratios, their exact expansions,
and their elementary upper bounds. The new `BoundedCoordinates`,
`NearbyLogCoordinates`, `NearbyLogBasis`, `NearbyLogHeights`, and
`NearbySimultaneousData` modules construct the basis, shared denominator,
reduced coefficient heights, independent rows, and weighted height product.
`NearbyLoxtonBounds` and `NearbyLoxtonReduction` prove the complete numerical
reduction, including the displayed universal constant.

The exact endpoint is

```lean
weightedNearbyPowerEstimate_of_simultaneous_logarithms
  (hSL : SimultaneousRationalLogarithmLowerBound) : WeightedNearbyPowerEstimate
```

The precise sharper `SimultaneousRationalLogarithmLowerBound` proposition
is still an optional input to this retained route. It is not a remaining
premise of the current Laguerre conclusion: the new `WeakIntegralLogarithms`
route applies the proved exponent 132 bound throughout the enlarged
`log s≤n⁷` window. No estimate is declared as an axiom.


## Complete Baker–Wüstholz proof and compatible integration

The imported source is
[`SkidanovAlex/leaneval-deepseek`](https://github.com/SkidanovAlex/leaneval-deepseek/tree/896822d055dbaee35de1ca04cf46c2bf203000c9/bakerWustholz_linearForms_logs),
pinned to `896822d055dbaee35de1ca04cf46c2bf203000c9`. Its internal endpoint is
`Work.BW.bw_holds`, and the full submitted endpoint is
`Submission.bakerWustholz_linearForms_logs`. The recorded closure contains
991 candidate source files and one benchmark fixture. The expected
mathematical statement comes from the pinned
[`ChallengeDeps.lean`](https://github.com/leanprover/lean-eval/blob/f03b744959aac50ab1dd8ee2d4dd4397df5d4e6f/generated/bakerWustholz_linearForms_logs/ChallengeDeps.lean).

The complete closure first passed on its original Lean **4.35.0-rc3**, with
Mathlib `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`. The independent theorem
contract, rational specialization, and transitive audit also passed; that
audit checked 4,872 exported declarations across 30 modules. This supersedes
the earlier partial-prefix report recorded in this file.

The final namespaced backport has now passed on the project's unchanged
**Lean 4.33.1** and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The sources, license, notices,
original source hashes, compatibility changes, and verification records are
included under [BakerWustholz](../BakerWustholz/README.md).

Two separate checks are important:

1. [BenchmarkStatement](../BakerWustholz/BenchmarkStatement.lean) defines the
   complete expected proposition without importing the candidate proof.
   [BenchmarkContract](../BakerWustholz/BenchmarkContract.lean) then supplies
   a direct proof term for that proposition, with exactly the original
   mathematical hypotheses and independently copied constant and height
   definitions.
2. [ClosureAudit](../BakerWustholz/ClosureAudit.lean) traverses the proof
   declarations and all their transitive axiom dependencies. Only
   `propext`, `Classical.choice`, and `Quot.sound` are allowed. The main
   repository audit also includes this vendor namespace.

The compatibility changes include the missing symmetric-polynomial
evaluation API, Hasse derivatives, older finite-place norm APIs, and a
direct proof of the common-integral-denominator lemma. An older
`Module.Free` requirement is supplied at the relevant rings-of-integers
applications; no such extra premise appears in the independently checked
public theorem. Private-name and module-visibility transformations are
recorded. No proof hole, additional mathematical axiom, or weakened kernel
setting is used.

[RationalEight](../BakerWustholz/RationalEight.lean) proves the exact positive
rational consequence used by the Laguerre group arguments:

```text
t ≤ 8, A_i ≥ 1, log a_i ≤ A_i, log b_i ≤ A_i,
B ≥ 1, |c_i| ≤ B, Lambda = sum c_i(log a_i-log b_i) ≠ 0
  ==> log |Lambda| > -2^128 * (product A_i) * (1+log B).
```

The proof handles arbitrary numerator/denominator representations, signed
coefficients, cancellation, and a real coefficient cutoff. It proves the
rational height conversion, rounds the cutoff to a natural number, and
checks the finite constant comparison. The positive slack converts the
upstream non-strict inequality to the strict bound above.

In sufficiently large degree, uniformly in the positive parameter, this
proves alternating containment for primitive irreducible members and for
all irreducible odd-degree members, without a supplied logarithmic premise.
It also excludes real quadratic block fields of irreducible members and
proves the near-quadratic and unbounded upper arithmetic ranges.
See [BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean)
and the [fixed-rank proof note](FIXED_RANK_LOGARITHM_PROOF.md).

The rank-dependent upstream constant still contains
`18*(t+1)!*t^(t+1)*(32*d)^(t+2)*log(2*t*d)`. Its rank loss has order
`exp(O(t log t))`. This does not supply the exponential rank dependence
used to absorb the varying-prime product into an arbitrarily small power
of the radical. The sharper numerical `MatveevPrimeEstimate` is therefore
not obtained from this scalar Baker–Wüstholz endpoint. It is no longer
required by the application: the separate dyadic torus proof supplies
`ExponentialPrimeLogarithmEstimate C 4`.

### Why the scalar Baker–Wüstholz rank factor was insufficient

[FourFiberTheorem](../Laguerre/FourFiberTheorem.lean) supplies nearby integers
`x=s+i`, `y=s+j`, with `0≤i<j≤3` and `R=rad(x*y)<n^6`, from an actual reducible
specialization. [LogarithmicForms](../Laguerre/LogarithmicForms.lean) writes
`log(y/x)` using all primes dividing `x*y`. The rank `r=omega(x*y)` is not
bounded by an absolute constant. Its proved `prime_log_product_bound`
absorbs the Matveev product into `C_eta*R^eta` for every `eta>0`, uniformly
in that rank.

The retained [Matveev-based irreducibility assembly](../Laguerre/UniformIrreducibility.lean)
uses the resulting height bound with exponent `epsilon=1/8`. The intermediate
choice is `eta=epsilon/24=1/192`, leading to `R^(2*eta)≤n^(1/16)`. A bound
with only an unspecified fixed positive power of `R` is insufficient for
that step. The BW rank factor has logarithm `2*r*log r+O(r)`; even the
radical-implied estimate `r=O(log n/log log n)` only makes this loss polynomial
in `n`, without the arbitrary-small-power control the proof uses.

This explains why the direct scalar Baker–Wüstholz application did not close
the argument. The completed dyadic torus construction avoids that rank loss
and supplies the needed absolute exponential dependence. The [local factor
constraints](HIGH_NODE_FACTOR_PROOF.md) remain separate necessary valuation
relations under explicit residue gaps; they are not used as a replacement
for the new scalar theorem.

## Historical rank restriction and what the new proof adds

The earlier sharp interface was narrowed to eight independent rational-coefficient
forms in independent logarithms of positive integers, with `9≤r≤33`.
One fixed coefficient `K` suffices for that retained interface. With logarithmic height caps `A_j≥2`,
coefficient height cutoff `B≥4`, and `Omega=product A_j`, the requested
conclusion is

```text
exists i,
  exp(-K*(Omega*log Omega)^(1/8)*log(B*Omega)) < |Lambda_i|.
```

[NearbyFullSpanRank](../Laguerre/NearbyFullSpanRank.lean) proves that the
actual chosen basis spans all nine independent node logarithms, not only
the eight form rows. [SquareSimultaneousLogarithms](../Laguerre/SquareSimultaneousLogarithms.lean)
also proves the square rank-eight case unconditionally, with coefficient
100, by clearing row denominators and using the integer determinant and
adjugate. These elementary results alone did not prove the nonsquare estimate. The subsequent multiform construction now proves the sufficient weaker bound in all of these ranks.

The ordinary Baker–Wüstholz endpoint bounds one form using the full product
of its heights. Applying it row by row does not produce the eighth root
of the joint height product. The new proof therefore uses the generic
Siegel, contour-interpolation, and arbitrary-direction zero-estimate
infrastructure, together with separately proved multiform projection,
analytic propagation, character reconstruction, and rank induction.
These additional arguments are essential; the simultaneous conclusion is
not a constant adjustment of the scalar theorem.

## Additional bounded source search on 2026-11-28

A further indexed GitHub search checked the names Matveev, Loxton, Gaudron,
Philippon, Waldschmidt, and linear forms in logarithms. Candidate statements
were inspected for their actual quantifier order, dependence on rank and
height, and whether a lower bound was supplied as a hypothesis. This was a
bounded source search, not a proof that no other formalization exists.

- [`openai/math`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6)
  contained no matching Lean logarithmic lower-bound endpoint in the inspected
  results; its Matveev matches were bibliographic or geometric.
- [`LeanPool/lean-pool`](https://github.com/LeanPool/lean-pool/tree/3bdb4e06989cb5ab9fed6d9c49f4553296cccd9d)
  included linear-form height upper bounds, elementary prime-product estimates,
  and unrelated local-lemma results. These did not supply the required
  transcendence lower bound.
- The additional Waldschmidt/interpolation candidates provided analytic size
  estimates, residual estimates, or one-form Liouville bounds. The inspected
  unit-equation exponent statement still took its logarithmic lower bound
  as an explicit parameter.
- [`carlok/diaz-modulus-lean`](https://github.com/carlok/diaz-modulus-lean/tree/c369262ca67aebd1b5bf5ba6a5157ee0f29fd591)
  provided a qualitative nonvanishing statement in its Baker mirror, rather
  than the quantitative nonsquare eight-form inequality above.

The useful complete external proof found in this review is the pinned
Baker–Wüstholz development actually incorporated and checked here. The
subsequent multiform and scalar dyadic constructions remove both logarithmic
obligations from the application. The unrestricted arithmetic existence
statement and its computable cutoff are proved in `TheoremOneOne`.
The exact reducibility search is specified; the separate fixed-degree
Runge argument for the full Galois-exception enumeration remains unfinished.
