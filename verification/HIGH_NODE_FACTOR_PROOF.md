# Corrected high-node Newton constraints on rational factors

**Status:** proved local factor restrictions, checked with Lean 4.33.1. These results do not complete uniform irreducibility or Theorem 1.1.

Throughout this note the polynomial is `H n (s+1)`, with `s` a natural number. Thus the positive parameter is `s+1`, and node `j` is `s+j+1`. Write `v_p` for the usual prime valuation and let `d` be the degree of an actual monic rational factor.

## Why the factorial correction matters

The existing large-prime packet argument applies when `p>n`. Extending its formula unchanged to `p≤n` would omit contributions from the other nodes and binomial coefficients. The new modules calculate these contributions explicitly.

In the two-digit case, assume

\[
 p\text{ prime},\qquad n<p^2,\qquad p^2\mid s+j+1,
 \qquad j<b:=n\bmod p.
\]

Set

\[
 e=v_p(s+j+1),\quad c=b-j,\quad w=n-j,\quad
 E=e+\lfloor n/p\rfloor.
\]

[SingleHighNodeValuation](../Laguerre/SingleHighNodeValuation.lean) and [TwoDigitHighNodeGeometry](../Laguerre/TwoDigitHighNodeGeometry.lean) prove the exact coefficient formula

\[
 v_p([X^k]H_{n,s+1})=
 \begin{cases}
 e+\left\lfloor\dfrac{w-k-1}{p}\right\rfloor
   +\mathbf1_{\,b<k\bmod p},&k<w,\\
 0,&w\le k\le n.
 \end{cases}
\]

The constant intercept is therefore `E`, and the unit tail begins at `w`. If `Ec≤w`, the line of slope `−1/c` supports all coefficient points. If `w≤Ec`, the chord joining `(0,E)` and `(w,0)` supports them.

For an actual factor with `j<d<c`, the first possibility is impossible. The factor has too few coefficients to acquire a nonunit constant coefficient from slopes of magnitude at most `1/c`, yet the unit tail has degree only `j`. Consequently `Ec>w` and the nonunit face has merged.

## Occupation divisibility without a splitting-field assumption

[LowSlopeFactorCriterion](../Laguerre/LowSlopeFactorCriterion.lean) proves the relevant general results directly from extreme indices of weighted Gauss norms on integral polynomials. Extreme indices add under multiplication. Integral coefficient norms are discrete: a norm strictly larger than `p⁻¹` is one.

For a face of width `w` and integral height `E`, endpoint additivity produces an integer occupation `κ` in every factor, and equality of its endpoint weights gives

\[
 w\mid E\kappa.
\]

[HighNodeFactorObstruction](../Laguerre/HighNodeFactorObstruction.lean) proves, under the two-digit hypotheses and `j<d<n%p−j`,

\[
 \exists\kappa\in\mathbb N,\qquad
 d-j\le\kappa\le d,\qquad
 n-j\mid\bigl(e+\lfloor n/p\rfloor\bigr)\kappa.
\]

The public endpoint is `factor_high_node_corrected_occupation`. Since `κ>0` and `κ≤d`, its factorial corollary is

\[
 n-j\mid\bigl(e+\lfloor n/p\rfloor\bigr)d!.
\]

## Arbitrarily many base-p digits

[HighPowerNodeValuation](../Laguerre/HighPowerNodeValuation.lean) removes the restriction `n<p²`. Assume `a>0`, `n<p^a`, and `p^a∣s+j+1`. For `j<p`, all other node valuations equal the valuations of their distances from the distinguished node. The exact formula is

\[
 v_p([X^k]H_{n,s+1})=
 v_p\binom nk+
 \begin{cases}
 e+v_p((n-k-j-1)!),&j<n-k,\\
 0,&j\ge n-k.
 \end{cases}
\]

When `j<n%p`, the constant intercept is `E=e+v_p(n!)`, and the unit tail still begins at `n-j`.

[HighPowerNodeGeometry](../Laguerre/HighPowerNodeGeometry.lean) proves a sufficient residue gap for the same factor argument. The resulting direct endpoint in [HighPowerNodeFactorObstruction](../Laguerre/HighPowerNodeFactorObstruction.lean) is

```lean
factor_high_power_node_occupation_of_degree_gap
```

Its hypotheses include an actual monic factor, `j<d`, `n<p^a`, `p^a∣s+j+1`, and the full explicit condition

\[
 \boxed{\;2(d+1)(j+1)a\le n\bmod p-j\;}.
\]

It concludes

\[
 \exists\kappa,\quad d-j\le\kappa\le d,\quad
 n-j\mid\bigl(e+v_p(n!)\bigr)\kappa.
\]

The same hypotheses give the quantitative consequence

\[
 \boxed{\;n\le 2d\,v_p(s+j+1)+2j\;},
\]

proved as `factor_high_power_node_valuation_lower`. The proof bounds the factorial contribution using Legendre's inequality and the residue gap. The two-digit theorem remains useful because its sharper condition `d<n%p−j` does not require this larger general-purpose gap.

## Exact remaining obstruction

These results control prime valuations only when their explicit local hypotheses hold. They do not prove that two suitable nearby nodes have a bounded number of exceptional primes or sufficiently small exceptional cofactors. Small primes and primes with an unfavorable residue `n%p` can fail the residue gap. Their contribution to node height has not been bounded strongly enough for the proposed fixed-rank logarithm argument. For factors of degree at most three, the four-fiber labels also need not both satisfy `j<d`.

The unconditional parameter cap in [ParameterCap](../Laguerre/ParameterCap.lean) gives

\[
 \text{reducible}(H_{n,s+1})\Longrightarrow \log(s+1)<2n\log n.
\]

This limits the unresolved parameter window, but it does not remove those exceptional prime contributions. The varying-rank step in [LogarithmicForms](../Laguerre/LogarithmicForms.lean) still uses the exponential rank dependence of Matveev's estimate. A bound with rank factor `exp(O(r log r))` has not been shown to supply its arbitrary-small-power radical estimate.

## Verification and primary references

The ten audited higher-digit endpoints, and the eight principal two-digit/general endpoint results, report only `propext`, `Classical.choice`, and `Quot.sound`. No logarithmic-form premise is used in these local theorems. Their mathematical hypotheses are the explicitly displayed factor and integer conditions.

* [Revised manuscript](../paper/Generalized_Laguerre_Revised.tex): the family's normalization and the broader arithmetic argument.
* [C. Fuchs and T. N. Shorey, *Divisibility properties of generalized Laguerre polynomials*, Section 2, Lemma 1](https://math.sbg.ac.at/fuchsc/publ/fusho11.pdf): a primary discussion of the small-slope Newton criterion for excluding factor degrees. The endpoint formulation here is proved directly in Lean; no theorem from that PDF is assumed.
* [E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*, Izvestiya: Mathematics 64 (2000), 1217–1269](https://www.mathnet.ru/eng/im314): the varying-rank logarithmic input still used by the existing unrestricted irreducibility reduction.

## Why the one-node radical and cap cannot finish the argument

[HighNodeResidueObstruction](../Laguerre/HighNodeResidueObstruction.lean) proves a precise limitation of a proposed shortcut. For any `m≥2`, put

\[
 n=m+1,\qquad S=m^n.
\]

Then

\[
 \operatorname{rad}(S)<n,\qquad
 \log S<n\log n.
\]

Nevertheless every prime `p∣m` satisfies `n<p^n`, `p^n∣S`, and `n%p=1`. At node zero the residue-gap inequality fails for every prospective factor degree and every positive modulus exponent. The theorem `exists_one_node_bad_residues` allows any prescribed finite prime set to be included by taking `m=2∏p`. Thus these two numerical bounds alone cannot bound the number of exceptional primes, and all of the node's height may be supported on them.

**No factor or reducibility of `H n S` is asserted.** This construction only refutes an inference from a one-node radical bound and the parameter cap. It does not refute a theorem using two nearby nodes, the full factor-energy constraints, or Theorem 1.1. Both public declarations have the standard three axioms only.
