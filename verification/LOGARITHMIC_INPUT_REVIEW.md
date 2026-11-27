# Review of candidate logarithmic-form dependencies

Reviewed on **2026-11-27**. None of the external developments below has been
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
