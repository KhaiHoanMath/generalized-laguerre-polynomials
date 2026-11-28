# Review of candidate logarithmic-form dependencies

Reviewed on **2026-11-27**, updated on **2026-11-28**. None of the external developments below has been
imported into this repository. This is a source and parameter review, not a
claim that all of their transitive dependencies have been rebuilt with this
project's Lean version.

## The estimate the current argument actually needs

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
dependence cannot simply replace the current hypothesis.

The current uniform endpoint is
`MainLogarithmic.uniform_from_two_logarithmic_estimates`. Its only external
mathematical premises are `MatveevRationalEstimate` and
`SimultaneousRationalLogarithmLowerBound`. The classification premise from
the earlier endpoint has been removed using the proved coprime-inertia and
width-counting arguments. Neither logarithmic premise is an axiom declaration.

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
`Quot.sound`. The unrestricted Matveev proposition remains open: the
elementary bound depends linearly on the coefficient sizes, whereas the
required uniform bound depends logarithmically on their maximum.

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
still identifies `bakerWustholz_linearForms_logs` as a hole.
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

## Simultaneous forms: the precise remaining Loxton input

The checked primary source is C. L. Stewart, *On heights of multiplicatively
dependent algebraic numbers*, Acta Arithmetica **133** (2008), 97–108:
[author-hosted PDF](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf),
the setup on p. 102 and Lemma 1 on p. 103. Stewart attributes the estimate
to Loxton. The original Loxton PDF endpoints returned HTTP 403 during this
review; the original theorem was not independently retrieved.

Stewart assumes \(r\ge2\) multiplicatively independent nonzero algebraic
bases, \(t\ge1\) forms, and an algebraic coefficient matrix of rank \(t\).
The logarithms are principal. If the polynomial heights satisfy
\(H_0(\alpha_j)\le A_j\), \(H_0(b_{ij})\le B\), with \(A_j,B\ge4\), then
\[
 \max_i|\Lambda_i|>
 \exp\!\left(-(16rd)^{200r}(\Omega\log\Omega)^{1/t}\log(B\Omega)\right),
 \qquad \Omega=\prod_{j=1}^{r}\log A_j.
\]
Here \(d\) is the degree of the field generated by all bases and
coefficients. In our intended specialization all are rational, so \(d=1\);
for a reduced rational \(a/b\), \(H_0(a/b)=\max(|a|,|b|)\).
Thus a bound on coefficient magnitudes alone does not suffice: their
denominators must also be controlled. Stewart explains the historical
rank-loss problem in the perfect-power application on p. 101.

### Check of the specialized arithmetic and constants

The following is a **mathematical derivation checked against that source,
not a Lean proof** of `WeightedNearbyPowerEstimate`.
Put \(L=\log s\), \(u=\log n\), \(U=\max(1,L/n)\), and \(T=\log(nL)\).
The hypothesis has \(n\ge3\), \(2u\le L\), and \(2\le H\le L\), hence
\(L>2\) and \(T>1\). Its eight forms use at most 33 original integer bases:
one reference node, eight extracted roots, eight cofactors, and at most
sixteen exceptional primes. Omit 1 and repetitions, then select a maximal
independent **subfamily of that original list**, of size \(8\le r\le33\).

Every original base has logarithmic height at most \(2L\); its prime
valuations are consequently at most \(4L\). Selecting \(r\) prime
coordinates with a nonsingular valuation matrix \(V\), the Leibniz
determinant estimate and Cramer's rule give
\[
 D_0=r!(4L)^r,\qquad
 |\det V|\le D_0,\qquad |\text{coordinate numerator}|\le D_0.
\]
The same denominator \(\det V\) must be retained for all coordinates.
Each form has at most five original terms with integer coefficients of
magnitude at most \(n\), giving transformed rational heights at most
\[
 B_0=5nD_0.
\]
Relations on the selected coordinates extend to every prime because
the original valuation vectors lie in the full span and restriction to
the selected coordinates is injective on that span. This justification is now proved in the quantitative coordinate formalization.

The admissible logarithmic height caps for cofactors, extracted roots,
exceptional primes, and the reference node are respectively
\(H,4U,2u,2L\). All exceed \(\log4>1\), so deleting repeated or dependent
bases decreases the padded height product. Therefore
\[
 \Omega\le2L(16HUu^2)^8,\qquad
 \log\Omega\le66T,\qquad \log(B_0\Omega)\le2000T.
\]
These deliberately loose bounds are uniform on the displayed domain.
Combining the simultaneous lower bound with
\(0<\max_i|\Lambda_i|\le n/s\), and raising to the eighth power, gives
\[
 L^7\le C H^8u^{16}U^8T^9.
\]
For example, the checked bookkeeping permits the universal choice
\(C=132\cdot64000^8\cdot528^{52800}\). This numerical expression is now kernel checked in
`NearbyLoxtonReduction.lean`; the only remaining premise of that reduction is
`SimultaneousRationalLogarithmLowerBound`.

### Exact formal boundary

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

The simultaneous lower bound itself remains unproved. The newer block
exclusion works up to `log s≤n⁷`; both the previous and enlarged windows use
only this literal lower-bound input after all arithmetic data are constructed.
No estimate is declared as an axiom.


## Additional Baker–Wüstholz source and compatibility review

A further candidate was inspected at
[`SkidanovAlex/leaneval-deepseek`](https://github.com/SkidanovAlex/leaneval-deepseek/tree/896822d055dbaee35de1ca04cf46c2bf203000c9/bakerWustholz_linearForms_logs),
pinned to commit `896822d055dbaee35de1ca04cf46c2bf203000c9`.
Its internal endpoint is `Work.BW.bw_holds`, and its submitted endpoint is
`Submission.bakerWustholz_linearForms_logs`. The complete recorded closure
contains **991 candidate modules and one statement fixture**. The fixture is
the unchanged mathematical statement from
[`ChallengeDeps.lean`](https://github.com/leanprover/lean-eval/blob/f03b744959aac50ab1dd8ee2d4dd4397df5d4e6f/generated/bakerWustholz_linearForms_logs/ChallengeDeps.lean),
with only a trailing newline added. Candidate files were compared with the
pinned Git blobs; the upstream Apache-2.0 license and notice were preserved
in the separate experiment. A lexical source audit found no explicit proof holes,
added axioms, unsafe declarations, or evaluation-based proof bypasses.
This source audit is not a kernel verification of the final theorem.

The source targets Lean **4.35.0-rc3**, with Mathlib pinned in the experiment to
`5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`. The experiment is separate from this
repository and does not change its Lean **4.33.1** or Mathlib pins. Deterministic
amalgamation records the source hashes, injective private-name replacements,
nineteen duplicate public-helper renamings, eight qualified `Finset` opens,
and four explicit closures of original end-of-file scopes. None of these
transformations changes a mathematical statement or supplies a proof hole.

The newer resource-bounded checking route uses selective Mathlib imports and
Lean's module visibility. At the final checkpoint, `BWPublic000` through
`BWPublic010`, including the partition of chunk 007, have completed
successfully on 4.35.0-rc3, covering the first **493 of 992 source modules**
in the recorded dependency order. Checking stopped cleanly before chunk
011. Original source hashes and the partition/visibility transformations
were rechecked. Later chunks are not certified by this prefix. Earlier
non-module checkpoints and interrupted runs also do not establish the
endpoint. In particular, there is **no successful kernel check or transitive
axiom audit of the final Baker–Wüstholz theorem** to report from this
experiment.

The isolated backport check also identified a missing later-Mathlib symmetric
polynomial evaluation module and older API differences, including
`Multiset.esymm_of_card_lt` and `Polynomial.scaleRoots_aeval_smul`. That one
evaluation module, with three elementary compatibility lemmas, and a selective
import prelude have now compiled separately on 4.33.1. The isolated
4.33.1 prefix through chunk 003 also checks the first **240 source modules**;
the next chunk stopped at a missing dependency cache object. This is not a
compatible build of the complete Baker–Wüstholz proof: a successful check on 4.35 would still
require the complete port and a new endpoint audit on the project's pins.
The candidate, transformed source, and
research build artifacts are not imported, vendored, or counted in this
repository's proof audit.

The candidate's rank-dependent constant has different growth from the exact
uniform `MatveevRationalEstimate` budget. Specifically its factor
`18*(t+1)!*t^(t+1)*(32*d)^(t+2)*log(2*t*d)` has order
`exp(O(t log t))` in the rank, rather than the exponential rank factor needed
by the varying-prime argument. Therefore even a completely checked port
would not immediately prove that proposition. An at-most-eight-term rational
application could use the absolute constant `2^128` with height caps at least
one. The rational specialization and finite constant comparison were checked
as conditional lemmas in the separate experiment, but no unconditional
many-block bound or uniform theorem is claimed from the incomplete endpoint
verification. A single-form Baker–Wüstholz bound also does not supply the
simultaneous estimate above: the nearby-node argument uses the eighth root
of a product of several large heights, which cannot be recovered by simply
applying a single-form bound to each row.
