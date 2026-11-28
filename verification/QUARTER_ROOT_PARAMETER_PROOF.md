# An unconditional fourth-root parameter range

## Exact statement

The new theorem is
[`exists_quarter_root_height_arithmetic`](../Laguerre/QuarterRootParameterArithmetic.lean):

```lean
∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
  Real.log ((s : ℝ)+n)/Real.log n ≤ ((n : ℝ)/4800)^(1/4 : ℝ) →
  Irreducible (H n (s : ℚ)) ∧ ContainsAlternating (H n (s : ℚ))
```

The threshold is chosen before both `n` and `s`. The theorem has no
logarithmic-form, interpolation, root-gap, or group-classification premise.
It concerns the actual polynomial and its actual Galois action.

A simpler sufficient condition is

\[
\log s\le \frac{n^{1/4}\log n}{16}.
\]

This is `exists_quarter_parameter_arithmetic`. The elementary implication
from this condition to the exact quotient cutoff holds already for
`n≥32^4`. These are restricted parameter theorems. Theorem 1.1 for arbitrary
positive integral `s` still requires the two logarithmic estimates recorded
in the main README.

## Irreducibility at the full Farey cutoff

Put `A=log(s+n)/log n`. In the large-parameter range `s≥n^(5/2)`, the
proved Farey-energy dichotomy says that any small proper factor has degree
`d<4800`, or `(n/4800)^(1/4)<A`. The height hypothesis excludes the second
alternative, including its boundary. The Padé tangent theorem gives

\[
d>\frac{n}{16A}.
\]

At `log n≥10000`, the new elementary comparison proves
`4800<n/(16A)` throughout the allowed height range. This excludes the
first alternative. The already proved small-parameter theorem handles
`s<n^(5/2)`. The construction is in
[QuarterRootIrreducibility](../Laguerre/QuarterRootIrreducibility.lean).

## Widths with a genuine deletion surplus

The counting argument uses all prime widths above `n^(1/4)` and at most
`n/2`, together with distinct semiprime widths `pq` with

\[
n^{1/4}<q\le n^{1/3},\qquad
\frac{n}{4q}<p\le\frac{n}{2q}.
\]

The existing quantitative prime number theorem supplies the partner-prime
counts. A reciprocal-prime sum over the displayed `q` interval gives a
positive absolute surplus. The two families are disjoint, and semiprime
factor ordering makes the representation injective. Every prime factor of
every selected width exceeds `n^(1/4)`.

The precise endpoint
`exists_quarter_prime_semiprime_widths_density` supplies widths `W` with

\[
|W|\ge\pi(n)+\frac{n}{2000\log n},
\]

for all sufficiently large `n`, and every width is coprime to every
positive integer `e≤n^(1/4)`. See
[SemiprimeQuarterWidths](../Laguerre/SemiprimeQuarterWidths.lean) and
[PrimeSemiprimeQuarterWidths](../Laguerre/PrimeSemiprimeQuarterWidths.lean).

The parameter-specific exponent is the actual natural ceiling
`ceil(log(s+n)/log n)`. The constant `4800` leaves enough room to prove
that this ceiling is at most `n^(1/4)` for `n≥16`; no rounding error is
suppressed. The same height range satisfies `log s≤sqrt n` eventually,
so the existing unconditional primitivity theorem applies. Both bridges
are proved in [QuarterRootWidthBounds](../Laguerre/QuarterRootWidthBounds.lean).

The maximal-valuation deletion budget is exactly `π(n)`. The surplus
leaves enough node mass for an actual coprime inertia packet after
handling the already completed smaller parameter region. The existing
packet theorem gives double transitivity; the proved small-support
argument then gives alternating containment. No finite simple group
classification result is used.

## Padé table

`padeTable_quarter_parameter_arithmetic` proves the two corresponding
statements for the actual normalized numerator and denominator. The
numerator condition is `log(b+1)≤a^(1/4)*log a/16`; the denominator condition
is `log(a+1)≤b^(1/4)*log b/16`. Scalar factors and the denominator's
`X↦−X` substitution are handled by the proved transfer lemmas.

## Separate reduction of the fixed-rank logarithmic obligation

[FixedRationalLogarithms](../Laguerre/FixedRationalLogarithms.lean) records
`FixedEightRationalLogarithmEstimate C`, with `C` an arbitrary fixed positive
natural coefficient. The original Matveev input proves this interface
with `C=2^68`. The block-height calculation is now parameterized by `C` and
gives the coefficient `24000*C`; its previous public API is preserved.

[FixedLogarithmGalois](../Laguerre/FixedLogarithmGalois.lean) proves the
primitive alternating-containment and two-block conclusions from this
smaller input. These statements remain conditional. They prepare the
arguments for a compatible fixed-rank logarithmic theorem without
requiring the varying-rank estimate needed by the irreducibility proof.

### Pairwise forms remove the real quadratic branch

[NearbyPairLogarithms](../Laguerre/NearbyPairLogarithms.lean) subtracts two
nearby-node forms, cancelling their common reference logarithm. The result
has at most seven rational bases: one cofactor ratio, two extracted roots,
and at most four exceptional primes. Writing `L=log s`, `u=log n`, and
`U=max(1,L/n)`, the fixed-eight estimate gives the exact inequality

\[
L<64 C H u^5 U^2.
\]

The actual cofactor bound is `H=1000u²`. If `sqrt n<L≤n sqrt n`, the
coefficient `64000 C u^7` is eventually less than `sqrt n`. For `L≤n` this
contradicts the lower height directly. For `L>n`, cancellation of `L`
would require `n²<64000 C u^7 L`, while the upper height gives the reverse
strict inequality.

[FixedLogarithmRealBlocks](../Laguerre/FixedLogarithmRealBlocks.lean) thus
proves primitivity and alternating containment in `log s≤n sqrt n`, under
irreducibility and the fixed-eight estimate alone. The proved real quadratic
block cap is `log s<2n log n`; this lies in that window eventually. Hence
real quadratic two-blocks are excluded without the simultaneous estimate.
The fixed-eight hypothesis is still explicit in these theorems.

## Additional exact factor restrictions

[FactorInitialNodePowers](../Laguerre/FactorInitialNodePowers.lean) proves
that a monic degree-`d` rational factor has at least `d−j` roots in the
nonunit packet at `s+j`, whenever `p>n`, `p∣s+j`, and `j<d`. Its occupation
is therefore positive. Combining this with the already proved integral
occupation identity gives

\[
n-j\mid v_p(s+j)\,d!.
\]

If `gcd(n−j,d!)=1`, the theorem cancels `d!` and obtains
`n−j∣v_p(s+j)`. These are actual valuation statements for actual factors;
they do not assume a logarithmic estimate. They do not extend the local
packet theorem to primes `p≤n`, nor do they prove the unrestricted height
bound by themselves.

[SingleHighNodeValuation](../Laguerre/SingleHighNodeValuation.lean) also
proves an exact extension of the coefficient-valuation formula in the
range `p²>n`: one square-divisible node contributes its excess valuation
precisely to the coefficients whose rising factorial contains that node.
The uniqueness of such a node follows from the interval length. This
records the factorial background explicitly for further local arguments;
it does not assume a single Newton slope below `p=n`.

## Reproduction

Run `bash verification/check.sh` with the pinned dependency cache. The
umbrella imports all new modules. `verification/Statements.lean` checks the
full parameter quantifiers and actual arithmetic conclusions independently
of the axiom audit. The audit traverses all imported project declarations
and allows only `propext`, `Classical.choice`, and `Quot.sound`.

At this checkpoint, the build, public statement contracts, and Appell
certificate checks passed. The full transitive audit checked **7,108
declarations in 426 Laguerre modules**, **1,096 declarations in 14 PNT
modules**, and **39 declarations in two Jordan modules**, allowing only
the three standard axioms. Conditional theorem parameters are separately
visible in the contracts above.
