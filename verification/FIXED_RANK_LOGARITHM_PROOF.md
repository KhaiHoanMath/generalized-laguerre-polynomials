# Fixed-rank logarithms: proved reductions and the remaining input

This note records which logarithmic estimates the formalization needs, the
new consequences proved from the fixed-eight estimate, and the precise
simultaneous estimate still required for the imaginary quadratic branch.
All polynomial and Galois conclusions below concern the actual polynomial
`H n (s : ℚ)` and the Galois action on its complex roots. Unless a statement says otherwise,
the degree is sufficiently large, with a threshold independent of the
positive integral parameter `s`.

**Verified BW integration.** The complete external Baker–Wüstholz proof,
its independently defined whole-statement contract, and the fixed-eight
rational specialization have now been checked on the project's pinned
Lean 4.33.1 and Mathlib revision. The imported proof supplies
`FixedEightRationalLogarithmEstimate (2^128)` unconditionally. The general
reductions below retain a variable coefficient `C`; their unconditional
instances are in [BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean).
The square simultaneous case is independently unconditional. See
[vendor provenance](../BakerWustholz/README.md) for the exact source and checks.

## 1. Fixed rank and varying rank are different obligations

The [fixed-eight interface](../Laguerre/FixedRationalLogarithms.lean)
requires one absolute positive integer coefficient `C`. For at most
eight positive rational bases represented as `aᵢ / bᵢ`, it states

\[
 \log|\Lambda|>
 -C\left(\prod_i A_i\right)(1+\log B),\qquad
 \Lambda=\sum_i c_i(\log a_i-\log b_i)\ne0,
\]

where the coefficients are integers, `|cᵢ| ≤ B`, `B ≥ 1`, and
`Aᵢ ≥ max(1, log aᵢ, log bᵢ)`. Independence of the bases is unnecessary.
The coefficient may be enlarged without changing any downstream
argument. The original Matveev specialization supplies `C = 2^68`;
the proved BW specialization uses the larger fixed coefficient
`2^128`.

Uniform irreducibility uses the separate
[`MatveevPrimeEstimate`](../Laguerre/LogarithmicForms.lean). Its prime
set is arbitrary, and its coefficient has the particular dependence

\[
 2^{20}\prod_{p\in P}(64\log p).
\]

The proved `prime_log_product_bound` absorbs this product into
`Cη · radical(k)^η` for **every** positive `η`, uniformly in the number
of primes. That is the input used by
[the four-fiber height argument](../Laguerre/LogarithmicFormsFibers.lean).
An arbitrary fixed-rank bound does not cover these unbounded prime sets.
Nor does the available BW coefficient, with its factorial and
rank-power factors, directly provide this Matveev-shaped estimate.
The [source review](LOGARITHMIC_INPUT_REVIEW.md) records that distinction.

The [uniform assembly](../Laguerre/FixedLogarithmUniform.lean) therefore
keeps the varying-rank prime estimate, the fixed-eight estimate, and the
simultaneous estimate as separate mathematical inputs.

## 2. Seven bases after cancelling the reference node

Write `L = log s`, `u = log n`, and `U = max(1, L/n)`. Starting from an
actual nontrivial block in the range `u⁶ ≤ L`, the proved
[nearby-node construction](../Laguerre/NearbyBlockWitness.lean) gives
nine multiplicatively independent integers in `[s, s+n]`. Eight of
them have decompositions

\[
 y_i=d_i x_i^{w_i}\prod_{p\in P_i}p^{e_{i,p}},
 \qquad n/2\le w_i\le n,\quad |P_i|\le2,
\]

with `log dᵢ ≤ H`, `log xᵢ ≤ 4U`, `p ≤ n`, and `eᵢ,ₚ ≤ n`.
The numerical argument uses `n ≥ 3`, `2u ≤ L`, and `H ≥ 1`.
For two distinct decomposed nodes, subtracting their logarithmic forms
cancels the common reference node. The resulting expression uses:

- One cofactor ratio, with height cap `H`.
- Two extracted roots, each with height cap `4U`.
- At most four exceptional prime bases, each with height cap `u`.

Repeated primes are allowed in this list. Thus at most seven bases are
needed. Independence proves nonvanishing, while the interval bound gives

\[
 0<|\Lambda|\le n/s,\qquad \log|\Lambda|\le u-L.
\]

[`NearbyPairLogarithms`](../Laguerre/NearbyPairLogarithms.lean) applies
the fixed-eight estimate with coefficient cutoff `B = n`. Since `u ≥ 1`,
the height product is at most `16 H U² u⁴`, and `1+u ≤ 2u`. If `2u ≤ L`,
this yields the exact formal inequality

\[
 \boxed{L<64CHu^5U^2.}
\]

For actual block data, `H = 1000u²`, giving

\[
 L<64000C\,u^7\max(1,L/n)^2.
\]

## 3. Primitivity, the real branch, and arithmetic windows

Set `Dₙ = 64000C u⁷`. Eventually `Dₙ < √n`. The preceding inequality is
incompatible with `√n < L ≤ n√n`:

- If `L ≤ n`, it gives `L < Dₙ < √n`.
- If `n < L`, multiplication by `n²` and cancellation of positive `L`
  give `n² < DₙL ≤ Dₙn√n < n²`.

An irreducible specialization with `L ≤ √n` is already primitive by
[an unconditional theorem](../Laguerre/SubexponentialArithmetic.lean).
Consequently [the fixed-eight argument](../Laguerre/FixedLogarithmRealBlocks.lean)
proves primitivity for every irreducible specialization with
`L ≤ n√n`. With the same fixed-eight input, the proved primitive-action
reduction gives alternating containment in the same range.

An actual real quadratic block has the unconditional bound
`L < 2n log n`, proved in
[`QuadraticHeight`](../Laguerre/QuadraticHeight.lean). Eventually
`2 log n < √n`, so this entire branch lies in the newly excluded window.
Thus `exists_no_real_quadratic_block_of_eight` needs no simultaneous
logarithmic theorem.

The [elementary parameter cap](../Laguerre/ParameterCap.lean) gives
irreducibility whenever `2n log n ≤ L`. Combining these results gives
the following complete arithmetic ranges, with only the fixed-eight
input remaining in their statements:

| Range | Conclusion |
| --- | --- |
| `2n log n ≤ L ≤ n√n` | Irreducibility and alternating containment |
| `1000n⁶ log n ≤ L` | Irreducibility and alternating containment |
| Odd degree and `2n log n ≤ L` | Irreducibility and alternating containment |

The exact endpoints and uniform quantifiers are in
[`FixedLogarithmArithmetic`](../Laguerre/FixedLogarithmArithmetic.lean).
They do not assert arithmetic for the intervening parameter ranges.

## 4. The actual remaining obstruction and ranks 9–33

[`FixedLogarithmImaginaryReduction`](../Laguerre/FixedLogarithmImaginaryReduction.lean)
proves, under the same fixed-eight input, that every remaining nontrivial
root block of an irreducible specialization satisfies

\[
 \boxed{B.\mathrm{count}=2,\quad
 \neg B.\mathrm{HasRealEmbedding},\quad
 n\sqrt n<L<1000n^6\log n.}
\]

Section 7 sharpens the displayed lower bound to `Q(n)<L` after the
Baker–Wüstholz coefficient is supplied. The public bridge exports that
stronger statement. Here `B.count=2` means exactly two translated blocks,
not a block containing two roots.

The upper bound uses the proved sixth-power integral Hermite
interpolation construction. There is no unproved interpolation premise
and no cubic-range hypothesis in this endpoint.

The logarithmic coordinate construction selects an independent
subfamily from at most 33 original positive integer bases. The selected
logarithms span **all** original logarithms, including the reference-node
logarithm. Hence they span the logarithms of all nine independent nodes.
[`exists_simultaneousData_rank_nine`](../Laguerre/NearbyFullSpanRank.lean)
retains their coordinates and proves that the selected rank satisfies
`9 ≤ r ≤ 33`. The lower bound 9 follows from the nine node logarithms,
not merely from the eight form rows.

The remaining interface
[`NonsquareEightIntegerLogarithmEstimate K`](../Laguerre/SquareSimultaneousLogarithms.lean)
therefore requires only positive integer bases, eight independent
rational coefficient rows, ranks 9–33, and one fixed real coefficient `K`.
The assembly replaces it by `max 100 K`, so a separate positivity
hypothesis is unnecessary.
For logarithmic height caps `Aⱼ ≥ 2`, coefficient-height bound `B ≥ 4`,
and `Ω = ∏ⱼ Aⱼ`, its requested conclusion is

\[
 \max_{1\le i\le8}|\Lambda_i|>
 \exp\!\left(-K(\Omega\log\Omega)^{1/8}\log(B\Omega)\right).
\]

The rational coefficient height is exactly the maximum of the absolute
reduced numerator and the positive denominator. For actual nearby-node
data, all base heights, coefficient heights, rank conditions, and
representations needed to apply this interface are proved.

`weightedNearbyPowerEstimate_of_nonsquare` derives the weighted-powers
estimate directly from this restricted input. It retains the original
`K` and obtains the explicit coefficient
`132 · 64000⁸ · K⁸`. The broader
[bounded-rank interface](../Laguerre/BoundedRankSimultaneousLogarithms.lean)
also has a proved specialization from the literal Loxton statement,
using the fixed coefficient `528^6600`.

## 5. The square eight-form case is already proved

[`square_eight_integer_logarithm_estimate`](../Laguerre/SquareSimultaneousLogarithms.lean)
proves the same shape of bound for `r = 8`, with **`K = 100`**, without
any logarithmic-form lower-bound hypothesis.

For an invertible 8-by-8 rational coefficient matrix whose entries have
height at most `B`, clear each row with the product of its denominators.
Each row denominator is at most `B⁸`, and the resulting integer entries
have absolute value at most `B⁹`. The determinant is a nonzero integer, so its absolute
value is at least 1. The proved adjugate bound is `8! · B⁷²`.
If every form had magnitude at most `B⁻¹⁰⁰`, the adjugate identity would
give

\[
 |\log a_0|\le
 8\cdot8!\,B^{80}B^{-100}
 =\frac{322560}{B^{20}}<\frac12.
\]

Independence and positivity force the integer base `a₀` to be at least 2,
so `log a₀ ≥ log 2 > 1/2`, a contradiction. Finally `Ω ≥ 2⁸` and
`B ≥ 4` show that the requested exponential bound with `K = 100` is
at most `B⁻¹⁰⁰`.

`boundedRankEight_of_nonsquare` combines this unconditional square case
with the ranks 9–33 input, at coefficient `max(100,K)`. The actual
nearby-node application does not need that fallback: its selected basis
already has rank at least 9.

## 6. What ordinary BW does not provide

The available BW analytic core is a theorem about one coefficient
vector, one distinguished coordinate, and one scalar logarithmic form.
Its algebraic multiplicity and zero-estimate components allow more
general derivative matrices, but that alone does not construct the
analytic estimate for eight simultaneously small forms.

The essential missing dependence is `(Ω log Ω)^(1/8)`. Applying eight
ordinary single-form bounds separately does not produce this eighth
root. The seven-base pair argument illustrates the limitation precisely:
it retains the square `max(1,L/n)²` and proves the primitive window above,
but does not exclude the full imaginary interval up to
`1000n⁶ log n`.

Thus neither a larger absolute constant nor the fixed-eight BW endpoint
discharges `NonsquareEightIntegerLogarithmEstimate`. A proof still needs
the simultaneous analytic construction and its quantitative parameter
balance. The reductions here narrow that obligation; they do not claim
an unconditional full Theorem 1.1.

The key new declarations have been checked with Lean 4.33.1 and audited
to use only `propext`, `Classical.choice`, and `Quot.sound`. Such an axiom
audit does **not** remove explicit hypotheses from a theorem's type;
the interfaces and source statements linked above preserve those
hypotheses visibly.

## 7. The sharper near-quadratic window

The same pair inequality gives more than the simpler `L ≤ n√n` range
of Section 3. Write `Dₙ = 64000C (log n)⁷` again. In the branch `n < L`,
it gives the strict inequality `n² < DₙL`. Hence the elementary budget
`DₙL ≤ n²` already gives a contradiction. In the other branch,
`L < Dₙ < √n` contradicts the lower bound on the parameter.

[`FixedLogarithmQuadraticWindow`](../Laguerre/FixedLogarithmQuadraticWindow.lean)
formalizes this argument and proves both primitivity and alternating
containment, assuming irreducibility and the same fixed-eight estimate,
throughout the closed range

\[
 \boxed{\log s\le Q_C(n):=
 \frac{n^2}{128000\,C(\log n)^7}.}
\]

The factor 2 in the denominator gives `DₙL ≤ n²/2`; equality at the
displayed cutoff is therefore included. The threshold depends on the
fixed coefficient `C`, and is independent of `s`. The small-parameter
branch still uses the unconditional theorem for `L ≤ √n`.

Combining this conclusion with the elementary parameter cap gives
irreducibility and alternating containment on
`2n log n ≤ L ≤ Q_C(n)`. An actual nontrivial block of an irreducible
specialization must consequently satisfy the sharper lower bound
`Q_C(n) < L`. The existing `n√n` results remain convenient simpler
corollaries for sufficiently large degree; the simultaneous estimate
is still needed to exclude the entire imaginary window below
`1000n⁶ log n`.
