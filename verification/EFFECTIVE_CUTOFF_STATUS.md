# Effective absolute cutoff for Theorem 1.1

[`TheoremOneOne`](../Laguerre/TheoremOneOne.lean) supplies a closed computable
natural degree cutoff and proves the full uniform arithmetic conclusion:

```lean
def theoremOneOneCutoff : ℕ :=
  EffectiveCutoff.uniformArithmeticCutoff 2000000

theorem theorem_one_one_effective : UniformFrom theoremOneOneCutoff
```

The conclusion is rational irreducibility of the actual generalized
Laguerre polynomial and containment of the alternating group in its
actual Galois permutation image, for every `n ≥ theoremOneOneCutoff`
and every positive integral parameter `s`. No further analytic,
logarithmic-form, factor, interpolation, or group-theoretic premise remains.

The common analytic input is
[`ThetaLogSquareBound T`](../Laguerre/EffectivePrimeIntervals.lean):

$$
\forall x\ge e^T,\qquad
|\vartheta(x)-x|\le\frac{5x}{(\log x)^2}.
$$

[`ExplicitPNT.theta_error`](../Laguerre/ExplicitChebyshev.lean) proves this
literal bound for Mathlib's Chebyshev function at $T=2000000$. The
generic assembly [`uniformFrom_explicit_of_theta`](../Laguerre/EffectiveTheoremOneOne.lean)
then gives the specified absolute threshold

$$
\boxed{N=\texttt{uniformArithmeticCutoff}\;2000000.}
$$

The existential theorem uses this natural expression as its witness.
The [verification guide](README.md) gives the complete build, statement,
and axiom checks for the current sources. This note records the constituent
formulas; the decimal cutoff and its enormous global reducibility search
have not been evaluated.

## The complete downstream route

The following sixteen modules assemble the effective threshold.
Their reusable analytic premise is the same numerical theta
certificate above, which the public theorem supplies internally.

| Modules | Quantitative task |
| --- | --- |
| [`EffectivePrimeIntervals`](../Laguerre/EffectivePrimeIntervals.lean), [`EffectiveSmallParameter`](../Laguerre/EffectiveSmallParameter.lean), [`EffectiveIrreducibilityFromTheta`](../Laguerre/EffectiveIrreducibilityFromTheta.lean) | Shrinking prime intervals, the small-parameter proof with the actual root gap, and all-parameter irreducibility. |
| [`EffectiveCubeProgressions`](../Laguerre/EffectiveCubeProgressions.lean), [`EffectiveCubicGalois`](../Laguerre/EffectiveCubicGalois.lean) | Unconditional rough-prime noncube progressions and the cubic-range prime-cycle argument. |
| [`EffectivePrimeCounting`](../Laguerre/EffectivePrimeCounting.lean), [`EffectiveSemiprimeWidths`](../Laguerre/EffectiveSemiprimeWidths.lean) | The $1.01n/\log n$ prime-counting bound, finite node allocations, and explicit semiprime coprimality budgets. |
| [`EffectiveSubpowerBlocks`](../Laguerre/EffectiveSubpowerBlocks.lean), [`EffectiveBlockReduction`](../Laguerre/EffectiveBlockReduction.lean), [`EffectiveImaginaryWindow`](../Laguerre/EffectiveImaginaryWindow.lean) | Exclusion of subpower and pair blocks, reduction to imaginary quadratic blocks, and their explicit height window. |
| [`EffectiveSmallSupport`](../Laguerre/EffectiveSmallSupport.lean), [`EffectivePolynomialOddNodes`](../Laguerre/EffectivePolynomialOddNodes.lean), [`EffectivePrimitivePolylog`](../Laguerre/EffectivePrimitivePolylog.lean), [`EffectivePrimitiveGalois`](../Laguerre/EffectivePrimitiveGalois.lean) | Small support, coprime odd inertia packets, the polynomial/polylogarithmic regimes, and alternating containment for every primitive action. |
| [`EffectivePrimitivity`](../Laguerre/EffectivePrimitivity.lean), [`EffectiveTheoremOneOne`](../Laguerre/EffectiveTheoremOneOne.lean) | Elimination of the remaining root block and assembly of the full natural cutoff. |

Their literal contracts concern the actual polynomial $H_n^{(s)}$, its
rational irreducibility, and the alternating subgroup of its Galois action
on its complex roots. The proofs use the already checked scalar and
multiform estimates; those estimates are not additional assumptions.

## Fixed numerical coefficients

Write

$$
\mathcal L(K,m,d)=3^{K(m+1)!\,d^{m+1}+1}.
$$

This is exactly
[`logPowerThreshold K m d`](../Laguerre/EffectiveLogThresholds.lean).
For natural $K,m$, positive natural $d$, and $n\ge\mathcal L(K,m,d)$,
the proved comparison is

$$
K(\log n)^m<n^{1/d}.
$$

The scalar coefficient is the natural number

$$
C_s=2^{65}50000^4,
$$

defined by [`Slab.scalarNaturalCoefficient`](../Laguerre/ScalarNaturalCoefficient.lean).
The actual theorem `exponential_prime_logarithm_estimate_nat` supplies the
prime-logarithm estimate with coefficient $C_s$ and logarithmic exponent
$4$. The fixed-eight rational coefficient used in the group-height
arguments is $C_8=2^{128}$, supplied by
[`fixedEightRationalLogarithmEstimate_proved`](../Laguerre/BakerWustholzConsequences.lean).

For the simultaneous estimate, put
$C_{33}=\texttt{Multiform.Explicit.weakEightCoefficient}$.
This is [`multiformCoefficientNat 33`](../Laguerre/ExplicitMultiformCoefficient.lean).
If $K_r=\texttt{rankReductionUniformNat}\;r$ and $Q_r=r\,r!+r+2$, the
literal natural recurrence is

$$
C_0=1,\qquad
C_{r+1}=C_r+Q_{r+1}+C_rK_{r+1}^{\,4(r+1)+1}+K_{r+1}+1.
$$

The finite sums defining $K_r$, the short-basis majorants, and the natural
construction constants are specified in that module and its imported
[parameter](../Laguerre/MultiformParameterChoice.lean) and
[balanced-construction](../Laguerre/MultiformBalancedConstruction.lean)
modules. `weak_integral_eight_explicit` supplies the actual eight-form
estimate with coefficient $C_{33}$ and exponent $132$.

## Irreducibility: a specified small and large cutoff

The [prime-height adapters](../Laguerre/EffectivePrimeHeights.lean) define

$$
M(C,d)=(2dC)^{2d},\qquad
A(C,d)=(CM(C,d))^{M(C,d)},
$$
$$
B(C,k,d)=A(C,2d)(1+2kd)^k,\qquad
D(C,k,d)=8\bigl[B(C,k,d)(1+2k)^k\bigr]^2.
$$

These are respectively `primeLogCutoff`, `primeLogProductConstant`,
`primeLogBudgetConstant`, and `nearbyHeightConstant`. Put

$$
D_*=D(C_s,4,192),\qquad N_L=\max\{2,(11+D_*)^{16}\}.
$$

[`EffectiveLargeParameter`](../Laguerre/EffectiveLargeParameter.lean) proves
that a reducible member past $N_L$ would satisfy
$\log s<n^{1/8}$. The actual nearby-height exponent is $1/96$.

The shrinking-interval cutoff is

$$
\texttt{primeIntervalCutoff}(T,C)=3^{\max\{T+1,125C+2\}}.
$$

The factor-support proof uses $C=400000$. Its other elementary gates
are dominated by the same bound, and the actual `quarter_root_gap_nat`
supplies the geometric input. Thus

$$
N_s(T)=\texttt{smallParameterCutoff}(T)
      =3^{\max\{T+1,50000002\}}.
$$

In particular,

$$
\boxed{N_s(2000000)=3^{50000002}.}
$$

[`uniformIrreducibilityCutoff`](../Laguerre/EffectiveIrreducibilityFromTheta.lean)
is exactly

$$
N_i(T)=\max\{N_L,N_s(T)\}.
$$

The proof uses `irreducible_from_two_estimates`: the small-parameter
argument handles $s<n^{5/2}$, while the reducible-height bound, Farey
dichotomy, and tangent lower bound rule out reducibility in the remaining
range. It is not merely a union of the two inequalities
$s<n^{5/2}$ and $\log s\ge n^{1/8}$. The small cutoff also supplies
$n\ge3^{10000}$, so no additional eventual comparison remains.

## Prime counts and finite allocations

The following formulas are the literal definitions in
[`EffectivePrimeCounting`](../Laguerre/EffectivePrimeCounting.lean):

$$
R(T)=3^{\max\{T,100\}},
\qquad
\Pi(T)=\max\{R(T),\mathcal L(1000,1,201)\},
$$
$$
W(T)=\max\{1000,3R(T),\Pi(T)\},
\qquad
N_w(T)=\max\{W(T),\mathcal L(20(5^8+1),1,1)\}.
$$

Their Lean names are `thetaRelativeCutoff`, `primeCountingCutoff`,
`widthPrimeCutoff`, and `nearbyWitnessCutoff`. The resulting finite
budgets supply the primitive-height witness, block-height witness, and
actual nine-node nearby witness.

For the semiprime width theorem, define

$$
d(C)=4\cdot3^{32C+10},
$$
$$
N_{\mathrm{semi}}(T,C,k)=
\max\!\left\{
3^{d(C)(\max\{T,100\}+1)},
[4(R(T)+101)]^4,
\mathcal L(1,k,d(C))
\right\}.
$$

These are
[`semiprimeExponentDenominator` and `semiprimeWidthCutoff`](../Laguerre/EffectiveSemiprimeWidths.lean).
The theorem `many_semiprime_coprime_widths_explicit` provides at least
$Cn/\log n$ proper widths, all coprime to every possible positive
valuation up to the prescribed logarithmic power. The primitive-action
application uses $C=1000$, $k=10$; its exponent $1/d(C)$ is specified,
rather than chosen from an eventual statement.

## Primitivity through the earlier $n\sqrt n$ window

The structural proof deliberately uses the already sufficient earlier
window. It does not require extracting the sharper near-quadratic
boundary.

For a hypothetical nontrivial root block, the explicit pair and subpower
exclusions, followed by the fixed-eight height argument, give exactly
two translates. The real quadratic height estimate rules out a real
embedding. The checked endpoint
[`imaginary_two_block_obstruction_explicit`](../Laguerre/EffectiveImaginaryWindow.lean)
therefore gives

$$
B.\mathrm{count}=2,\qquad \neg B.\mathrm{HasRealEmbedding},\qquad
n\sqrt n<\log s<1000n^6\log n.
$$

The nearby witness and the actual simultaneous estimate exclude that
remaining interval. In particular, the finite comparisons
$(\log n)^6\le n$ and $1000n^6\log n\le n^7$ place the witness
inside the interval required by `no_weighted_nearby_of_weak_nat`.

For exact component formulas, let
$G(A)=3^{10000000000(A+1)}$, namely
[`galoisComparisonThreshold A`](../Laguerre/Alternating.lean), and let

$$
N_c(T)=3^{\max\{T+1,2001\}}.
$$

The named structural definitions are:

| Lean definition | Exact formula |
| --- | --- |
| `highPrimeReciprocalCutoff T` | $3^{2(T+1000)}$ |
| `subpowerBlockCutoff T` | $\max\{3^{2(T+1000)},\Pi(T),3^{20001},\mathcal L(10,1,1000),\mathcal L(2000,0,100)\}$ |
| `pairBlockCutoff` | $\max\{144,12\,\texttt{roughCubeCutoff}(6,13),\mathcal L(60,1,2)\}$ |
| `manyBlocksHeightCutoff T C` | $\max\{W(T),\mathcal L(24000C,9,1)\}$ |
| `twoBlockCutoff T C` | The maximum of `manyBlocksHeightCutoff T C`, `pairBlockCutoff`, `subpowerBlockCutoff T`, and $G(24000C)$. |
| `sqrtPrimitiveCutoff T` | $\max\{N_c(T),\texttt{subpowerBlockCutoff}(T),G(0)\}$ |
| `degreeSqrtPrimitiveCutoff T C` | The maximum of `sqrtPrimitiveCutoff T`, $N_w(T)$, $\mathcal L(64000C,7,2)$, and $\mathcal L(1,6,2)$. |
| `realQuadraticBlockCutoff T C` | $\max\{\texttt{degreeSqrtPrimitiveCutoff}(T,C),\mathcal L(2,1,2)\}$ |
| `imaginaryBlockCutoff T C` | The maximum of `twoBlockCutoff T C`, `realQuadraticBlockCutoff T C`, `degreeSqrtPrimitiveCutoff T C`, and $N_c(T)$. |

The first five definitions are in
[`EffectiveSubpowerBlocks`](../Laguerre/EffectiveSubpowerBlocks.lean) and
[`EffectiveBlockReduction`](../Laguerre/EffectiveBlockReduction.lean);
the remaining definitions are in
[`EffectiveImaginaryWindow`](../Laguerre/EffectiveImaginaryWindow.lean).

For the weak eight-form comparison, put

$$
m=8(E+1),\quad
J=512(C+1)^8\,16^8\,2000^m,\quad
K=J\,1000^8\,8^m.
$$

Then [`EffectiveNearbyWindow`](../Laguerre/EffectiveNearbyWindow.lean) defines

$$
N_e(C,E)=\texttt{weakNearbyWindowThreshold}(C,E)
=\max\{3^{11},\mathcal L(1,6,1),\mathcal L(K,32+m,1)\},
$$
$$
N_h=\texttt{bakerWustholzWindowThreshold}
=\max\{3,\mathcal L(128000\cdot2^{128},7,1)\}.
$$

Consequently [`primitiveCutoff T`](../Laguerre/EffectivePrimitivity.lean) is

$$
N_p(T)=
\max\{\texttt{imaginaryBlockCutoff}(T,C_8),\,N_w(T),\,N_h,\,N_e(C_{33},132)\}.
$$

`galois_primitive_explicit` proves actual primitivity past this bound,
assuming only the theta certificate and the actual irreducibility of
the specialization.

## From a primitive action to the alternating group

The [primitive height theorem](../Laguerre/EffectivePrimitiveGalois.lean)
shows that a primitive action without alternating containment would have

$$
\log s\le24000C_8(\log n)^9.
$$

The cutoff $n\ge3^{24000C_8}$ makes this at most $(\log n)^{10}$.
The new [primitive polylogarithmic proof](../Laguerre/EffectivePrimitivePolylog.lean)
retains the actual irreducibility and primitivity hypotheses throughout.
It divides the common node-valuation bound $E$ into three cases:

- $E\le10^8$: the explicit fixed-polynomial theorem uses a factorial-step
  progression to obtain a coprime odd inertia packet.
- $E>10^8$ and $E\le\log n/100$: the already pointwise primorial width
  theorem supplies the required mass.
- $E>\log n/100$: the specified semiprime width budget applies, because
  $E\le(\log n)^{10}$.

The packet criteria give double transitivity; the actual small-support
theorem then gives alternating containment. This route avoids the old
unspecified small positive exponent and does not invoke an eventual
primitivity theorem.

For completeness, the finite progression and support cutoffs are the
following exact natural expressions:

$$
\mathcal R(D,C)=\texttt{roughCubeCutoff}(D,C)
=\max\{64001^5,\,(65536D^3+1)^2,\,3^{5000C+1000}\},
$$
$$
S(c)=\texttt{smallSupportCutoff}(c)
=\max\{3^{481},\,3c[1+\max\{\mathcal R(3,3c+1),3c\}]\},
$$
$$
S_{\rm all}(T,c)=\max\{S(c),N_c(T),3c\},
\quad D_2(T)=\max\{S(10),N_c(T)\},
$$
$$
Q(T)=\max\{S_{\rm all}(T,100),D_2(T),10\}.
$$

The last three are `allSmallSupportCutoff`,
`twoTransitiveAlternatingCutoff`, and `oneOrTwoPrimeNodeCutoff` in
[`EffectiveSmallSupport`](../Laguerre/EffectiveSmallSupport.lean).
The noncube progression bound itself is unconditional.

With $\delta=6a!$ and $m=\delta c$, set

$$
O(a,c)=\texttt{polynomialOddNodeCutoff}(a,c)
=\max\{3^{481},\,m[1+\max\{\mathcal R(\delta,m+1),m\}]\}.
$$

[`EffectivePolynomialOddNodes`](../Laguerre/EffectivePolynomialOddNodes.lean)
proves the required odd width, small relative support, positive valuation
strictly less than $a$, and coprimality. The remaining definitions are

$$
P(T,A)=\texttt{primitivePolynomialCutoff}(T,A)
=\max\{2,O(A+2,2),D_2(T)\},
$$
$$
P_{\log}(T)=\texttt{primitivePolylogCutoff}(T)
=\max\{3^{1000},P(T,10^8),\Pi(T),N_{\mathrm{semi}}(T,1000,10)\},
$$
$$
H_p(T,C)=\texttt{primitiveHeightCutoff}(T,C)
=\max\{Q(T),W(T),G(24000C),3\},
$$
$$
N_g(T,C)=\texttt{primitiveGaloisCutoff}(T,C)
=\max\{H_p(T,C),P_{\log}(T),3^{24000C}\}.
$$

The actual fixed-eight specialization is

$$
N_a(T)=\texttt{primitiveAlternatingCutoff}(T)=N_g(T,2^{128}).
$$

## The final expression and its computational content

The top-level definition in
[`EffectiveTheoremOneOne`](../Laguerre/EffectiveTheoremOneOne.lean) is exactly

```lean
def uniformArithmeticCutoff (T : ℕ) : ℕ :=
  max (uniformIrreducibilityCutoff T)
    (max (primitiveCutoff T) (primitiveAlternatingCutoff T))
```

Thus $N(T)=\max\{N_i(T),N_p(T),N_a(T)\}$. The earlier formulas give every
structural threshold explicitly; $C_{33}$ is supplied by a specified
finite natural recursion. No threshold in this data expression is selected
with `Classical.choose`, no real ceiling occurs, and no unspecified
eventual witness is an input. The temporary ceiling `heightExponent n s`
appears only inside a proof, not in the data defining $N$.

This assertion concerns the computational data, not the absence of
classical reasoning in the proofs. A transitive `#print axioms` probe can
also traverse erased proof arguments and typeclass laws. The observed
axioms remain the standard three: `propext`, `Classical.choice`, and
`Quot.sound`. That is distinct from defining the numerical threshold by
choosing a witness from an existential theorem.

The natural expression is deliberately extremely coarse. Its meaning is a
specified finite recipe with a checked uniform implication, rather than
a practically useful decimal bound.

## Numerical prime estimate

The actual analytic endpoint is

```lean
theorem ExplicitPNT.theta_error {x : ℝ}
    (hx : Real.exp 2000000 ≤ x) :
    |Chebyshev.theta x - x| ≤ 5*x/(Real.log x)^2
```

The selected upstream dependency contains exactly **635** source modules
from [`dbsanfte/RiemannGaussian`](https://github.com/dbsanfte/RiemannGaussian/tree/bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6)
at `bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6`, totaling **8,915,382 pristine
source bytes**. The [provenance record](../third_party/ExplicitPNT/PROVENANCE.md)
contains its exact source selection, pinned Git blobs, compatibility patches,
licenses, and completed isolated replay. The separate normal repository gate
checks the packaged sources and every consuming proof.

Nine separately named project adapters in
[`Laguerre/CoarsePNT`](../Laguerre/CoarsePNT) prove the sufficient full-zero
mass bound

$$
\sum_\rho\frac{m_\rho}{|\rho|^2}
\le\frac43\left(2+\gamma-2\log2-\log\pi\right)<\frac1{16}.
$$

The proof retains the exact Poisson identity, all actual nontrivial zeros,
analytic multiplicities, and both signs of the imaginary part. Its low-height
input is the proved elementary inequality
$(\operatorname{Im}\rho)^2>3$. The rational comparison has positive slack

$$
\frac1{16}-\frac43\frac{2311}{50000}=\frac{131}{150000}.
$$

The Laplace-transform argument identifies the spectral expression with the
original literal finite von Mangoldt primitive. The full high-zero tail is
retained. The separate half-logarithm strip, derived using the classical
three-frequency square, has width

$$
\frac{1}{24\log(|\operatorname{Im}\rho|+22)}.
$$

This proof graph needs no finite Hardy or height-fourteen/fifty-four
completeness certificate, LeanCert module, or high-frequency ExactDivision
certificate. The contact-root certificate remains an upstream dependency
and is kernel-checked normally. The sharper excluded upstream theorem
statements are unchanged. The analytic endpoint assumes neither RH nor
simple zeros.

The numerical lemma
[`CoarsePNTDecay.exponential_budget`](../Laguerre/CoarsePNTDecay.lean)
proves, for $r\ge1000$,

$$
\frac1{16}e^{-r/10}
+\left(8+\frac34r\right)e^{-3r/8}
+e^{-r^2}\le r^{-12}.
$$

At $H=e^{3r/8}$, one has $H\ge22$ and
$24\log(H+22)\le9r+24\le10r$. Thus the proved strip supplies the
first decay rate $1/(10r)$ with exactly this tail cutoff. Setting
$r=\sqrt t$ gives smoothed error $e^t/t^6$ for $t\ge1000000$.

The desmoothing proof pays both moving endpoints $t\pm t^{-2}$ and the
linear term involving $\log(2\pi)$, giving $4e^t/t^2$ for $\psi$.
The actual proper-prime-power bound supplies one further unit, giving
$5e^t/t^2$ for $\vartheta$ at $t\ge2000000$. Substituting $t=\log x$
gives the stated literal theta certificate. Its independent contract and
the main theorem's contract allow only `propext`, `Classical.choice`, and
`Quot.sound` as transitive axioms.

## Consequences and the remaining fixed-degree task

The main theorem supplies `UniformFrom theoremOneOneCutoff` and therefore
both normalized Padé-table statements and the symmetric image in degrees
two or three modulo four at that same cutoff.

The computable finite set `effectiveReduciblePairs` also has the exact
membership theorem

```lean
(n, s) ∈ effectiveReduciblePairs ↔
  0 < n ∧ 0 < s ∧ ¬Irreducible (H n (s : ℚ))
```

This completes the reducibility part of Corollary 1.2 with a specified
finite-set witness. Its huge enumeration has not been executed. The
separate fixed-degree arithmetic Runge argument now proves qualitative
finiteness of the Galois exceptions; the exact executable Galois test and
bounded rows are also proved. Constructing a computable global Runge
parameter cutoff remains unfinished, so the entire Galois-exception set
does not yet have a completed executable enumeration. This is distinct
from the completed uniform degree threshold. See
[GALOIS_EXCEPTION_PROOF.md](GALOIS_EXCEPTION_PROOF.md).
