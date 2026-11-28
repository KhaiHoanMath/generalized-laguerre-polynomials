# Unconditional alternating containment for `log s < n^(1/8)`

The theorem
`Laguerre.exists_subexponential_parameter_arithmetic` in
[`SubexponentialParameterArithmetic.lean`](../Laguerre/SubexponentialParameterArithmetic.lean)
proves:

```lean
∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
  Real.log (s : ℝ) < (n : ℝ)^(1/8 : ℝ) →
  Irreducible (H n (s : ℚ)) ∧
    ContainsAlternating (H n (s : ℚ))
```

The degree threshold is independent of the positive integral parameter.
The actual normalized Padé numerator and denominator satisfy the
corresponding bounds with the parameter shifts `b+1` and `a+1`, in
`padeTable_subexponential_parameter_arithmetic`.

No Matveev estimate, simultaneous logarithmic-form estimate,
finite-group classification, or Hermite interpolation statement is an
input. The parameter bound is explicit in the theorem; an unrestricted
parameter conclusion is not asserted here.

## What was already available

`SubexponentialArithmetic.lean` proves irreducibility and actual Galois
primitivity for `log s < n^(1/8)`. The new argument supplies alternating
containment throughout that same range by constructing transitive
inertia packets. This removes the former classification hypothesis
from the regional arithmetic conclusion.

The intermediate theorem `exists_small_power_parameter_arithmetic`
already gives unconditional arithmetic for `log s ≤ n^ε`, for some
fixed `ε>0`. Its proof, including the primorial and semiprime counting
arguments, is recorded in
[`SMALL_POWER_PARAMETER_PROOF.md`](SMALL_POWER_PARAMETER_PROOF.md).

## A surplus of widths beyond the deletion budget

The exact finite criterion in `CoprimeWidthCriterion.lean` is:

```text
n log n < (|W| - π(n)) log s.
```

Here `W` is a set of widths `2≤w<n`, each coprime to every possible
positive valuation at a prime greater than `n` of a node `s+j`.
Maximal-valuation deletion then forces a prime `p>n` dividing a selected
node `s+(n-w)`. Coprimality makes its actual inertia packet transitive.
Primitivity and the proved packet criterion yield double transitivity;
the elementary small-support theorem then yields alternating
containment.

Counting semiprime widths alone gives a small positive multiple of
`n/log n` when both factors must exceed `n^(1/8)`. That is insufficient
to absorb the full `π(n)` deletion budget. The proved construction in
`PrimeSemiprimeWidths.lean` combines two disjoint families:

- all prime widths strictly above `n^(1/8)` and strictly below `n`;
- the semiprime widths with a prime factor in
  `(n^(1/8), n^(1/4)]` and the complementary larger prime factor in the
  interval used by `semiprimePartnerPrimes`.

Every width in either family is coprime to every positive integer
`e≤n^(1/8)`. Prime and semiprime widths are disjoint. The prime widths
have cardinality at least `π(n)-n^(1/8)-2`. The fixed-window semiprime
count in `SemiprimeEighthWidths.lean` supplies an additional positive
multiple of `n/log n`. Since `n^(1/8)+2=o(n/log n)`, the union gives the
checked theorem `exists_prime_semiprime_widths_density`:

```lean
∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ W : Finset ℕ,
  (∀ w ∈ W, 2 ≤ w ∧ w < n) ∧
  c*(n : ℝ)/Real.log n ≤ (W.card : ℝ)-n.primeCounting ∧
  (∀ w ∈ W, ∀ e : ℕ, 0 < e →
    (e : ℝ) ≤ (n : ℝ)^(1/8 : ℝ) → Nat.Coprime w e)
```

The proof supplies `c=1/2000`.

## Uniform valuation control

Put `E = ceil(log(s+n)/log n)`. The existing exponent bound controls
every positive large-prime node valuation by `E`. For `s≥n`,

```text
E ≤ log s/log n + 2.
```

Once `log n≥2` and `n^(1/8)≥4`, the hypothesis
`log s<n^(1/8)` therefore implies `E≤n^(1/8)`.
`heightExponent_le_power_of_log_bound` in
`SubexponentialWidthComparison.lean` proves this finite estimate. Thus
all widths in the union avoid every possible valuation.

## Completing the mass comparison

The already proved small-power theorem handles `log s≤n^ε`. In the
complementary range,

```text
log s > n^ε,
(log n)^2 ≤ c n^ε                       eventually in n,
```

so `(log n)^2<c log s`. The width surplus consequently gives

```text
(|W|-π(n)) log s
  ≥ (c n/log n) log s
  > n log n.
```

The finite comparison is `coprime_width_surplus_mass`; the uniform
assembly is
`exists_subexponential_parameter_arithmetic_of_width_surplus` in
`SubexponentialWidthArithmetic.lean`. The final public theorem supplies
the proved prime-semiprime width construction to this assembly lemma.

## Verification and scope

All displayed endpoint proofs compile under the pinned Lean and
Mathlib versions. They introduce no axioms or proof placeholders. The
auxiliary width-surplus statement is proved, then explicitly supplied
to the final theorem; it is not an unproved premise of the public
arithmetic result.

The proof is existential in the degree threshold. It makes no claim
to a computed numerical cutoff. The broader all-parameter theorem and
its remaining logarithmic-form inputs are documented separately.
