# Logarithmic estimates and their sources

The effective proof of Theorem 1.1 uses three proved logarithmic estimates.
They have different domains and quantitative dependence. This note records
those distinctions and relates the Lean statements to the sharper estimates
quoted in the manuscript. The [proof map](PROOF_MAP.md) gives the arithmetic
route; the [verification guide](README.md) describes the compiler and axiom
checks.

## Estimates used in the current proof

| Estimate | Proved endpoint | Role |
| --- | --- | --- |
| Arbitrarily many prime logarithms | `Slab.exponential_prime_logarithm_estimate_nat` in [ScalarNaturalCoefficient](../Laguerre/ScalarNaturalCoefficient.lean) | Supplies the height bound used for uniform irreducibility. |
| At most eight rational logarithms | `fixedEightRationalLogarithmEstimate_proved` in [BakerWustholzConsequences](../Laguerre/BakerWustholzConsequences.lean) | Supplies the fixed-rank block and primitive-action bounds. |
| Eight independent forms at ranks 9–33 | `Multiform.Explicit.weak_integral_eight_explicit` in [ExplicitMultiformCoefficient](../Laguerre/ExplicitMultiformCoefficient.lean) | Excludes the surviving imaginary quadratic block window. |

All names are in namespace `Laguerre`. These endpoints supply their
logarithmic estimates internally. The older assembly theorems that accept
stronger estimates as hypotheses remain available as separate interfaces.

### Scalar estimate with varying prime rank

For distinct primes `p₁,…,pᵣ`, integral coefficients `bᵢ`, and
`B ≥ max(1, |b₁|,…,|bᵣ|)`, put

$$
\Lambda=\sum_i b_i\log p_i,\qquad
\Omega=\prod_i\log p_i,\qquad
H=1+\log B+\sum_i\log p_i.
$$

The theorem proves

$$
\Lambda\ne0\quad\Longrightarrow\quad
\log|\Lambda|>-C^r\Omega H^4,
\qquad C=2^{65}\,50000^4.
$$

The constant is independent of the rank, primes, and coefficients. The
[scalar proof note](SCALAR_LOGARITHM_PROOF.md) explains the auxiliary
polynomial, integer and half-integer extrapolation, multiquadratic
separation, and Kummer parity descent.

Exponential dependence on `r` is essential for the subsequent argument:
[ExponentialPrimeLogarithms](../Laguerre/ExponentialPrimeLogarithms.lean)
absorbs the prime-height product and its fixed logarithmic power into an
arbitrarily small positive power of the radical. A theorem with an
uncontrolled constant for each prime family would not justify that step.

### Fixed-eight rational estimate

For at most eight positive rational bases `aᵢ/bᵢ`, with positive integral
numerators and denominators and integral coefficients `cᵢ`, assume
`Aᵢ ≥ max(1, log aᵢ, log bᵢ)` and `B ≥ max(1, |c₁|,…,|cᵣ|)`.
The proved specialization of Baker–Wüstholz gives

$$
\Lambda=\sum_i c_i(\log a_i-\log b_i)\ne0
\quad\Longrightarrow\quad
\log|\Lambda|>-2^{128}\Bigl(\prod_i A_i\Bigr)(1+\log B).
$$

The rational bases need not be independent or reduced. The
[Baker–Wüstholz directory](../BakerWustholz/README.md) records the pinned
proof source, independent whole-statement contract, compatibility changes,
and licenses. Its general auxiliary-function and zero-estimate results
also support the multiform proof below. The fixed-eight specialization
alone does not supply the varying-rank scalar estimate above.

### Simultaneous estimate

Let `1 ≤ t ≤ r`, let `α₁,…,αᵣ` be positive rationals with logarithms
linearly independent over `ℚ`, and let the integer rows `(bᵢⱼ)` be linearly
independent over `ℚ`. Write `Λᵢ = Σⱼ bᵢⱼ log αⱼ`. For logarithmic
height caps `Aⱼ ≥ max(2, h(αⱼ))`, a bound `B ≥ 4` with `|bᵢⱼ| ≤ B`, and
`Ω = ∏ⱼ Aⱼ`, the general theorem gives

$$
\max_i|\Lambda_i|>
\exp\!\left(-C_r\,\Omega^{1/t}(\log(B\Omega))^{4r}\right).
$$

Here `h(a/b)=log max(a,b)` for reduced positive rationals, and the natural
recursion `multiformCoefficientNat r` supplies `Cᵣ`. The same recursion at
rank 33 and exponent 132 covers all eight-form systems at ranks 9–33.
Its positive-integer-base specialization is `WeakIntegralEightLogarithmEstimate
(weakEightCoefficient : ℝ) 132`.

The proof handles square systems by a determinant estimate, eliminates
an oversized height when necessary, and otherwise constructs an auxiliary
polynomial and a proper rational character system. Rank descent controls
both the height product and coefficient growth. The
[multiform proof note](MULTIFORM_LOGARITHM_PROOF.md) gives these steps.
[WeakIntegralLogarithms](../Laguerre/WeakIntegralLogarithms.lean) clears the
actual common denominator and proves that this logarithmic exponent
suffices throughout the required block window.

## Relation to the manuscript's cited estimates

**Matveev.** Corollary 2.3, p. 1219, of
[E. M. Matveev, *An explicit lower bound for a homogeneous rational linear
form in the logarithms of algebraic numbers. II*, Izvestiya: Mathematics
64 (2000), 1217–1269](https://www.mathnet.ru/eng/im314)
gives, for a nonzero form `Λ = Σⱼ bⱼ log αⱼ` with positive rational bases `αⱼ`,
integral coefficients `bⱼ`,
`Aⱼ ≥ max(h(αⱼ), |log αⱼ|, 0.16)`, and `B ≥ max(1, |b₁|,…,|bᵣ|)`,

$$
\log|\Lambda|>
-C_r^{\mathrm M}\Bigl(\prod_j A_j\Bigr)(1+\log B),\qquad
C_r^{\mathrm M}=\min\!\left\{\frac e2\,30^{r+3}r^{9/2},\ 2^{6r+20}\right\}.
$$

Ordering the largest height last bounds Matveev's weighted coefficient
parameter by `B`. The corollary permits dependent logarithms and zero
coefficients. Its nonzero-logarithm convention extends to unit bases by
omitting and reinstating those terms: `Aⱼ ≥ 0.16` and
$C_{r+1}^{\mathrm M}\ge30C_r^{\mathrm M}$ ensure that the displayed bound only becomes weaker.
The retained
[MatveevRationalEstimate](../Laguerre/MatveevRational.lean) uses the second
constant and allows unreduced positive numerators and denominators.
That exact estimate is not proved here for arbitrary ranks. The
current arithmetic proof uses the sufficient scalar and fixed-eight
estimates stated above, with their own coefficients and hypotheses.

**Loxton–Stewart.**
[J. H. Loxton, *Some problems involving powers of integers*, Acta Arithmetica
46 (1986), 113–123, Theorem 4](https://matwbn.icm.edu.pl/ksiazki/aa/aa46/aa4622.pdf)
is quoted in
[C. L. Stewart, *On heights of multiplicatively dependent algebraic
numbers*, Acta Arithmetica 133 (2008), 97–108, Lemma 1, p. 103](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/aa133-2-01.pdf).
For positive rational bases with independent logarithms and a rational
coefficient matrix of full row rank, its bound has exponent
`(16r)^(200r) (Ω log Ω)^(1/t) log(BΩ)`, where `Ω` is the product of
logarithmic base-height caps and `B` bounds the polynomial heights of the
coefficients. Such a bound controls reduced denominators as well as
numerators; a bound on absolute values alone is insufficient.

The corresponding
[SimultaneousRationalLogarithmLowerBound](../Laguerre/SimultaneousLogarithmInput.lean)
remains an explicit hypothesis of the older reduction in
[NearbyLoxtonReduction](../Laguerre/NearbyLoxtonReduction.lean).
The current proof uses the independently proved integer-coefficient
multiform estimate, retaining the required `Ω^(1/t)` dependence with a
larger logarithmic power. It does not identify these two propositions.

Theorem 1.1 supplies all three proved estimates and the numerical prime
distribution bound before assembling its computable degree cutoff. Its
public declaration in [TheoremOneOne](../Laguerre/TheoremOneOne.lean)
therefore has no remaining logarithmic-form hypothesis. The exact cutoff
and its computational scope are documented in
[EFFECTIVE_CUTOFF_STATUS](EFFECTIVE_CUTOFF_STATUS.md).
