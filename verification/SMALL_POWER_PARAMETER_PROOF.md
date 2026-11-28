# An unconditional subexponential arithmetic range

[`SmallPowerParameterArithmetic.lean`](../Laguerre/SmallPowerParameterArithmetic.lean)
proves the following theorem without a logarithmic-form or finite-group
classification hypothesis:

```lean
theorem exists_small_power_parameter_arithmetic :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n s : ℕ, N ≤ n → 0 < s →
      Real.log (s : ℝ) ≤ (n : ℝ)^ε →
      Irreducible (H n (s : ℚ)) ∧
        ContainsAlternating (H n (s : ℚ))
```

Both `ε` and `N` are chosen before the degree and parameter. Thus one
threshold controls all integral parameters in `s ≤ exp(n^ε)`. The theorem
is stronger than every fixed polynomial or fixed logarithmic-power
parameter range. It does not assert the arbitrary-parameter conclusion
of Theorem 1.1, nor give an explicit numerical degree threshold.

## The finite arithmetic criterion

Let

```text
u = log n,
v = log s,
E = ceil(log(s+n)/log n).
```

`ParameterHeightExponent.lean` proves that `s ≤ n^E` and that, when
`s ≥ n`,

```text
E ≤ v/u + 2,
(E-2)u ≤ v.
```

Every positive valuation at a prime `p>n` of a node `s+j`, `j<n`, is
bounded by `E`. Suppose a finite set `W` of widths satisfies

```text
2 ≤ w < n                                             (w ∈ W),
gcd(w,e) = 1                                          (w ∈ W, 0<e≤E),
n log n < (|W| - π(n)) log s.
```

`CoprimeWidthCriterion.lean` applies maximal-valuation deletion to the
nodes `s+(n-w)`. The last inequality exceeds the entire smooth-part
budget and forces a node divisible by a prime greater than `n`.
The actual inertia packet at that node has a valuation coprime to its
width, so the packet is transitive. For the already proved primitive
Galois action this gives double transitivity. The elementary
double-transitivity support bound then gives alternating containment.

This conclusion concerns the actual root permutation representation.
It is not a statement about an abstract group supplied separately.

## The sixth logarithmic-power range

[`PolylogParameterArithmetic.lean`](../Laguerre/PolylogParameterArithmetic.lean)
first proves one uniform threshold for

```text
log s ≤ (log n)^6.
```

Irreducibility and primitivity follow from the existing unconditional
range `log s < n^(1/8)`, since every fixed power of `log n` is eventually
smaller than `n^(1/8)`. The width construction has three cases.

1. **Bounded exponent.** If `E ≤ 100000000`, then
   `s ≤ n^100000000`, and the fixed-polynomial arithmetic theorem applies.

2. **Primorial widths.** If
   `100000000 < E ≤ log n/100`, let `Q` be the product of the primes at
   most `E`. `PrimorialTotient.lean` proves
   `Q ≤ 2 sqrt(E) φ(Q)`. `CoprimeWidthDensity.lean` counts complete residue
   periods coprime to `Q` and constructs proper widths with

   ```text
   n ≤ 32 sqrt(E) |W|.
   ```

   Every selected width is coprime to every positive integer at most
   `E`. The primorial-size error fits inside the degree because
   `E ≤ log n/100`. Together with `π(n) ≤ 2n/log n` and
   `(E-2)log n ≤ log s`, the numerical lemma
   `primorial_coprime_width_mass` gives the required strict mass
   inequality.

3. **Semiprime widths.** If `E > log n/100`,
   `SemiprimeWidthCounting.lean` supplies at least `1000n/log n` proper
   widths, each coprime to every exponent up to `(log n)^6`. The common
   valuation bound lies below this logarithmic power.
   The prime-deletion budget costs at most `2n/log n` widths, and
   `semiprime_coprime_width_mass` proves the strict mass inequality.

All thresholds in this argument are independent of `s`. The resulting
theorem is `exists_polylog_parameter_arithmetic`; the same file proves
the corresponding statements for the normalized Padé numerator and
denominator.

## Passing to a fixed positive power of the degree

The semiprime construction supplies more than the logarithmic version
uses. For every fixed positive constant `C`, it proves that there is
`a>0` such that, eventually in `n`, the proper widths whose two prime
factors exceed `n^a` have cardinality at least `Cn/log n`.
Consequently these widths are coprime to every positive exponent at
most `n^a`.

Take the proved density with `C=1000`, and choose

```text
ε = min(a/2, 1/16) > 0.
```

For `log s ≤ n^ε`, irreducibility and primitivity follow immediately
from `ε < 1/8` once `n>1`. The integral exponent satisfies, eventually,

```text
E ≤ log s/log n + 2
  ≤ n^ε + 2
  ≤ n^(a/2) + 2
  ≤ n^a.
```

The final inequality follows once `n^(a/2) ≥ 4`; the finite lemma
`heightExponent_le_power_of_parameter_bound` formalizes this chain.
If `log s ≤ (log n)^6`, the preceding uniform theorem applies.
Otherwise the exponent is already above `log n/100`, so the same
semiprime mass argument proves double transitivity and alternating
containment. This yields `exists_small_power_parameter_arithmetic`.

## Logical dependencies and scope

The proof uses the repository's proved prime-counting estimates, actual
Newton-slope inertia construction, transitive-packet criterion,
irreducibility and primitivity in `log s<n^(1/8)`, and the elementary
double-transitivity support theorem. The new components are the
primorial width density, the semiprime width density, the uniform
integral valuation bound, and the numerical mass comparisons.

The endpoint has no hypothesis for a Matveev estimate, a simultaneous
logarithmic-form estimate, finite-group classification, or Hermite
interpolation. It is a regional arithmetic theorem: the displayed
parameter inequality remains explicit. This region can subsequently
absorb exceptional parameter-height bounds proved under other
hypotheses, but those further hypotheses are not used in this theorem.
