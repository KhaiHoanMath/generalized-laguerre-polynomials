# Proof of the full odd Hermite jet rank

The theorem `Laguerre.hermiteOddJetSurjectivity` in
[HermiteOddJetRank.lean](../Laguerre/HermiteOddJetRank.lean) proves the
concrete rational matrix assertion `HermiteOddJetSurjectivity` for every
even degree `n=2b≥4`. It has no interpolation, rank, residue, or generic
monodromy theorem as an unproved premise. The common coefficient
representatives appearing in its statement are the actual Hermite Taylor
representatives specified in
[HermiteJetSurjectivity.lean](../Laguerre/HermiteJetSurjectivity.lean).

This note explains the alternative finite-algebra proof used in Lean.
It replaces the previously missing global duality construction by two
explicit triangular matrices and a symmetric polynomial product. No
Riemann–Roch theorem is assumed. The general representing-measure
construction for root moduli is independent of this proof and is now
completed in [RootModulusMain.lean](../Laguerre/RootModulusMain.lean);
see the [measure proof](ROOT_MEASURE_PROOF.md).

## 1. Actual formal roots and the finite matrix

Put `D=2n²`. The regular scaled polynomial is monic in `T` and satisfies

\[
F_0=1,\qquad F_1=T,\qquad
F_{m+2}=(T+(m+1)v)F_{m+1}+(m+1)(1-vT)F_m.
\]

Its special fiber is the project's Hermite polynomial `h_n(T)`. Every
monomial `T^j v^k` in `F_n` satisfies `j+k≤n`. These statements are proved
directly from the recurrence in
[HermiteFormalPolynomial.lean](../Laguerre/HermiteFormalPolynomial.lean).
For `v≠0`, the exact coordinate change is

\[
F_n(T,v)=v^n H_n(v^{-2})(T/v-v^{-2}).
\]

The arbitrary-field identity and its derivative are proved in
[HermiteScalingField.lean](../Laguerre/HermiteScalingField.lean).

Let `ζ_1,…,ζ_n` be any complete injectively indexed Hermite root family,
and let `t_i(v)` be the formal Taylor series of the corresponding actual
analytic branches. Thus

\[
F_n(t_i(v),v)=0,\qquad t_i(0)=\zeta_i.
\]

Write `δ_i(v)=∂_T F_n(t_i(v),v)` and `u_i(v)=δ_i(v)⁻¹`.
The derivative's constant coefficient is `h_n'(ζ_i)≠0`, so this is a
genuine inverse in `ℂ⟦v⟧`. These root equations and units are derived
from the analytic branches; they are not new assumptions about formal
series. See [HermiteFormalTaylor.lean](../Laguerre/HermiteFormalTaylor.lean)
and [HermiteFormalPolynomial.lean](../Laguerre/HermiteFormalPolynomial.lean).

The original columns correspond to monomials `Z^a S^j` with
`0≤a<n` and `a+2j≤D`. After `S=v⁻²`, `Z=t_i(v)/v`, and multiplication
by `v^D`, a column becomes

\[
v^{D-a-2j}t_i(v)^a.
\]

The rows record odd Taylor orders `1,3,…,D+1` and odd powers in the
Hermite quotient basis. The number of rows is `(n²+1)b`.
The integral representatives have common denominator

\[
q=(n!)^{4n^2+2}.
\]

Normalizing by `q` gives the unique polynomial representative of degree
below `n` for each actual power-series coefficient. Its parity is the
parity of the root power plus the Taylor order.
[ActualHermiteJetCoordinates.lean](../Laguerre/ActualHermiteJetCoordinates.lean)
proves these facts and identifies every selected matrix entry with the
original rational matrix, including the division by `q`.

## 2. Complete rows and complementary monomials

Adjoin the even Taylor rows. A full row is a pair `r=(ℓ,k)`, where
`0≤ℓ≤D+1` and `0≤k<b`; its Hermite basis exponent is

\[
a_r=2k+(\ell\bmod 2).
\]

A row is **good** when `ℓ+a_r≤D`. Since `ℓ+a_r` and `D` are even,
it indexes the admissible monomial with parameter exponent

\[
j_r=\frac{D-\ell-a_r}{2}.
\]

The corresponding cleared column is `v^ℓ t_i(v)^{a_r}`. Its leading
coefficient is exactly `ζ_i^{a_r}`. Therefore the full coefficient
matrix, restricted to good rows and these columns, is unit triangular
in Taylor order; ties give an identity block in the Hermite basis.
This is proved in
[FullJetCoordinates.lean](../Laguerre/FullJetCoordinates.lean).

A complementary, **bad**, row has `ℓ+a_r>D`. Define

\[
e_r=D+1-\ell,\qquad c_r=n-1-a_r.
\]

Then `e_r,c_r≥0`, `e_r+c_r≤n−2`, and `e_r+c_r` is even. Consequently

\[
d_r=\frac{n-2-e_r-c_r}{2}
\]

is a natural number, and

\[
c_r+2d_r+e_r=n-2.
\]

All support, parity, and subtraction conditions are proved in
[HermiteJetRowGeometry.lean](../Laguerre/HermiteJetRowGeometry.lean).
Distinct bad rows have distinct pairs `(c_r,e_r)`. The displayed weight
identity also makes the pairs `(c_r,d_r)` distinct. Thus coefficients
indexed by bad rows define distinct genuine polynomial monomials; no
identification modulo the Hermite polynomial is used at this step.

## 3. Euler interpolation and bounded moments

For each bad row form the explicit dual family

\[
G_{r,i}(v)=v^{e_r}t_i(v)^{c_r}u_i(v).
\]

The full-row pairing of a series family `G` is

\[
\mathcal L_G(\ell,k)=
\sum_i\zeta_i^{a_r}[v^{D+1-\ell}]G_i(v).
\]

The complementary matrix has columns `𝓛_{G_r}`. At equal Taylor
orders its entries are Euler interpolation sums

\[
\sum_i\frac{\zeta_i^{a_s+c_r}}{h_n'(\zeta_i)}.
\]

Lagrange interpolation gives zero below exponent `n−1`, and one at
exponent `n−1`. Hence the bad-row block is unit triangular when Taylor
order is reversed and basis exponent increases. The proof is in
[JetTraceDuality.lean](../Laguerre/JetTraceDuality.lean) and
[FullJetTracePairing.lean](../Laguerre/FullJetTracePairing.lean).

Orthogonality to all primal columns uses the moments

\[
M_m(v)=\sum_i t_i(v)^m u_i(v).
\]

Euler interpolation gives `M_m=0` for `m<n−1` and `M_{n−1}=1`.
The monic root equation gives, for `m≥n`,

\[
M_m=-\sum_{j<n}(F_n)_j M_{m-n+j}.
\]

The support bound `deg_v (F_n)_j≤n−j` and induction imply

\[
[v^k]M_m=0\quad\text{if }m+1<n+k.
\]

This is a formal coefficient proof in
[FormalRootMoments.lean](../Laguerre/FormalRootMoments.lean). A temporary
fraction-field embedding proves the Euler identity over the power-series
domain, and its injectivity transports the identity back. No convergence,
residue, trace-pole estimate, or global curve theorem is required.

For a good row `s` and a bad row `r`, the relevant coefficient order
strictly exceeds `a_s+c_r−n+1`, precisely because
`ℓ_s+a_s≤D<ℓ_r+a_r`. Thus the primal matrix `A` and the dual matrix `B`
satisfy `AᵀB=0`. The full coefficient-pairing identity verifies this
against the actual Taylor expansions, not merely against formal matrix
dimensions.

## 4. Reconstruction of a nonzero numerator

The two triangular blocks give a simple complementary-coordinate
argument. If `Aᵀλ=0`, choose `y` so that `By` agrees with `λ` on the bad
rows. The difference vanishes on bad rows and is annihilated by `Aᵀ`;
invertibility of the good block then makes the difference zero. Therefore
`By=λ`, and `λ≠0` implies `y≠0`.

The reconstructed centered polynomial is

\[
W(Z,S)=\sum_{r\text{ bad}}y_r Z^{c_r}S^{d_r}.
\]

Its root-coordinate degree is below `n`, and its weighted degree, with
weights `1` for `Z` and `2` for `S`, is at most `n−2`. Extraction of
the coefficient of `Z^{c_r}S^{d_r}` recovers `y_r`, so `y≠0` gives
`W≠0`. This injectivity is proved explicitly in
[FullJetNumerator.lean](../Laguerre/FullJetNumerator.lean).

The cleared numerator and the associated series family are

\[
W_i^\flat(v)=\sum_r y_r v^{e_r}t_i(v)^{c_r},\qquad
G_i(v)=W_i^\flat(v)u_i(v).
\]

[FullJetReconstruction.lean](../Laguerre/FullJetReconstruction.lean)
assembles this construction from the complete formal root equations,
coefficient support, and actual polynomial coordinates. The reconstruction
does not assume that an annihilator already comes from a rational function.

## 5. The extra parity orders: why the result is `D+3`

Let `i↦i*` exchange `ζ_i` and `−ζ_i`. The complete node family makes
this an actual permutation. It has no fixed point: the even Hermite
polynomial is nonzero at zero, as proved by
`Hermite.hermiteValue_zero_even_ne`.

Actual opposite branches satisfy

\[
t_{i^*}(v)=-t_i(-v),\qquad
u_{i^*}(v)=-u_i(-v).
\]

These are proved in
[HermiteFormalReflection.lean](../Laguerre/HermiteFormalReflection.lean),
including the inverse identity using the actual derivative unit.
Since every `e_r+c_r` is even,

\[
G_{i^*}(v)=-G_i(-v).
\]

A left annihilator of the original odd matrix extends by zero on the
even full rows. Thus `𝓛_G(ℓ,k)=0` for every even `ℓ`.
For odd `j≤D+1`, the coefficients `[v^j]G_i` are equal on opposite
roots. The even full rows therefore kill all their even moments in the
nodes `ζ_i`; negation kills all their odd moments. Invertibility of the
full Vandermonde matrix forces `[v^j]G_i=0` for every `i`.

It follows that

\[
v^{D+3}\mid G_i+G_{i^*}.
\]

Indeed, the even coefficients of the sum vanish by reflection, its odd
coefficients through `D+1` vanish by the preceding argument, and `D+2`
is even. Multiplying by the derivative units gives

\[
v^{D+3}\mid
W_i^\flat\delta_{i^*}+W_{i^*}^\flat\delta_i.
\]

[FullJetParityCancellation.lean](../Laguerre/FullJetParityCancellation.lean)
proves the Vandermonde and parity argument, and
[FullJetNumerator.lean](../Laguerre/FullJetNumerator.lean) applies it to
the reconstructed numerator.

## 6. The symmetric product obstruction

Translate to the original coordinate by
`W₀(X,S)=W(X+S,S)`. Translation preserves nonzero status and root
degree. In a generic splitting field of `H_n(S)(X)`, write
`δ_i=H_n'(S)(x_i)` and form the ordered product

\[
N(S)=\prod_{i\ne j}\bigl(W_0(x_i,S)\delta_j+
W_0(x_j,S)\delta_i\bigr).
\]

This is a polynomial in `S`. The universal symmetric-polynomial
construction in [SymmetricPairProduct.lean](../Laguerre/SymmetricPairProduct.lean)
and Vieta's identities prove an exact specialization identity over
arbitrary commutative coefficient rings, including nonseparable
specializations.

The generic full symmetric Galois action is already proved in
[GenericGalois.lean](../Laguerre/GenericGalois.lean). Its double transitivity
makes `N` nonzero. If one factor vanished, the relation
`W₀(x_i)/δ_i+W₀(x_j)/δ_j=0` would hold for every distinct pair. Three
distinct indices force all these quotients to be zero in characteristic
zero. A nonzero polynomial of root degree below `n` cannot vanish at all
`n` distinct generic roots. This argument is formalized in
[GenericPairNonvanishing.lean](../Laguerre/GenericPairNonvanishing.lean).
It uses the generic Galois group, not an assertion about every specialized
Galois group.

Under `S=v⁻²`, each numerator value has clearing exponent `n−2` and
each derivative has exponent `n−1`. Therefore the product has exact
clearing exponent

\[
M=(2n-3)n(n-1).
\]

The `n` opposite **ordered** pairs give divisibility by
`v^{n(D+3)}`. Counting both orientations is intentional: the product is
over ordered pairs. The exact surplus is

\[
n(D+3)-M=5n^2>0.
\]

Consequently a clearing of `N(v⁻²)` would be divisible by `v^{M+1}`.
A nonzero polynomial in `v⁻²` has a nonzero coefficient at a
nonpositive even Laurent degree, so this is impossible. The formal
Laurent coefficient proof is in
[PolynomialAtInfinity.lean](../Laguerre/PolynomialAtInfinity.lean).
The actual root factorization, derivative scaling, numerator scaling,
and final contradiction are in
[HermiteLaurentRoots.lean](../Laguerre/HermiteLaurentRoots.lean),
[FullJetNumeratorScaling.lean](../Laguerre/FullJetNumeratorScaling.lean),
[PairProductInfinity.lean](../Laguerre/PairProductInfinity.lean), and
[FullJetNonvanishing.lean](../Laguerre/FullJetNonvanishing.lean).

## 7. Return to the exact rational matrix and quantitative scope

[FiniteMatrixAnnihilator.lean](../Laguerre/FiniteMatrixAnnihilator.lean)
proves the rectangular left-annihilator criterion, preservation of
surjectivity after restoring columns, and descent from a field extension.
[HermiteOddJetRank.lean](../Laguerre/HermiteOddJetRank.lean) applies these
to the exact odd-row equivalence and supported weighted columns.
Thus the conclusion is full row rank of the original rational matrix,
not of a replacement matrix with additional polynomial coefficients.

The already proved integral lifting and analytic estimates now give
`coarseIntegralHermiteJetInterpolation` unconditionally, with coefficient
budget `exp(80 n⁶ log n)`. The actual imaginary quadratic block estimate
is consequently

\[
\log s<1000n^6\log n.
\]

The manuscript's sharper fourth-power budget is **not** asserted by
this proof. The sixth-power result is sufficient for the existing
nearby-node exclusion window `log s≤n⁷`, once the degree is large.
[MainProvedJets.lean](../Laguerre/MainProvedJets.lean) retains the earlier
three-input interface for compatibility. The current endpoint in
[IntegralLogarithmConsequences.lean](../Laguerre/IntegralLogarithmConsequences.lean)
uses only `MatveevPrimeEstimate` and
`IntegralNonsquareEightLogarithmEstimate K`. Finite-group classification
is no longer an input: the subsequent inertia and double-transitivity
arguments supplied its required consequence.

The unrestricted Theorem 1.1 and an effective numerical uniform threshold
are therefore not claimed as completed. The finite rank and imaginary
height construction are no longer among their missing inputs.

## Reproduction

Run the repository's full build and axiom audit, then inspect:

```lean
import Laguerre

#check Laguerre.hermiteOddJetSurjectivity
#print axioms Laguerre.hermiteOddJetSurjectivity
#check Laguerre.coarseIntegralHermiteJetInterpolation
#print axioms Laguerre.coarseIntegralHermiteJetInterpolation
#check Laguerre.RootBlock.imaginary_block_height_sixth
#print axioms Laguerre.RootBlock.imaginary_block_height_sixth
#check Laguerre.uniform_from_matveev_inner_socle_and_simultaneous
```

The independent finite rank script remains useful as a small-degree
cross-check. Its ranks `34` for `n=4` and `111` for `n=6` are examples;
they are not the justification of the universal theorem. The `n=2`
matrix has a rank defect and is explicitly outside the proved statement.
