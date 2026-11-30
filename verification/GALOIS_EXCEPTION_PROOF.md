# Galois exceptions in Corollary 1.2

This development distinguishes three conclusions:

1. The positive integral pairs whose actual Galois action does not contain
   the alternating group form a finite set.
2. Membership in that set is decided by a terminating executable test;
   every explicitly bounded row has an exact executable enumeration.
3. An executable construction of a global Runge parameter cutoff, and
   hence a stopping rule for enumerating the entire set, remains unfinished.

Qualitative finiteness and decidable membership do not by themselves
establish the third conclusion. No global exceptional-pair enumeration
has been run, and no emptiness claim is made.

## The actual arithmetic specialization

The generic field is the canonical splitting field of the Laguerre
polynomial over `ℚ(T)`. At every positive rational parameter `s`, the
formalization constructs a prime above `(T-s)`, proves that its inertia
group is trivial, identifies its residue field with the specialized
splitting field, and identifies its decomposition group with the actual
specialized Galois group.

[RungeLaguerreSpecialization](../Laguerre/RungeLaguerreSpecialization.lean)
therefore supplies an injective specialization homomorphism into the
generic Galois group, with a proved compatibility of the actual root
actions. The fixed-field prime criterion becomes an equivalence between
subgroup containment and a rational algebra specialization of the actual
integral closure.

[RungeLaguerreSpecializationPoints](../Laguerre/RungeLaguerreSpecializationPoints.lean)
proves that an element integral over the natural `ℤ[T]` coefficient ring
has an integer value under such a rational specialization at an integer
parameter. This supplies actual integral points on the primitive cover
equation. [RungeLaguerreSpecializationImage](../Laguerre/RungeLaguerreSpecializationImage.lean)
proves that an irreducible specialization missing the alternating group
gives a transitive generic subgroup missing the alternating group.

## The actual arithmetic places at infinity

The analytic Hermite branches supply all roots after the substitution
`T=v⁻²`, and hence an embedding of the canonical generic splitting field
into complex Laurent series. Reflection `v ↦ -v` induces an actual
generic Galois automorphism with cycle type `2^(floor(n/2))` and `n mod 2`
fixed roots. The arithmetic decomposition group preserves the opposite
Hermite-root pairing and normalizes this inertia permutation.

The inverse-parameter chart is the actual subring `ℚ[T⁻¹]` of `ℚ(T)`.
[RungeLaguerreInfinityPrime](../Laguerre/RungeLaguerreInfinityPrime.lean)
constructs its infinity prime and identifies localization there with the
pulled-back Laurent valuation ring. The ideal stabilizer is proved equal
to the valuation-ring stabilizer.

Combining this identification with the proved finite-group orbit
criterion and the actual prime/orbit correspondence gives
[RungeLaguerreInfinityOrbits](../Laguerre/RungeLaguerreInfinityOrbits.lean):
for `n ≥ 5`, every transitive fixed-field cover missing the alternating
group has more than one arithmetic prime above infinity. At each such
prime,

\[
ef<[L^U:\mathbb Q(T)].
\]

Here `e` and `f` are the actual ramification index and residue degree.
The rational base residue field and the local ideal identity
`(T⁻¹)=m^e` are proved in
[RungeLaguerreInfinityLocal](../Laguerre/RungeLaguerreInfinityLocal.lean).
The localization/valuation comparison is also proved after every generic
Galois conjugation, so the argument applies to every branch.

## Constructing the Runge auxiliary

[RungeEffectiveCover](../Laguerre/RungeEffectiveCover.lean) constructs an
element of the actual integral closure that is integral over `ℤ[T]` and
generates the fixed field. Its monic equation
`F(T,Y) ∈ ℤ[T,Y]` is irreducible over `ℚ(T)` and has degree
`d=[L^U:ℚ(T)]` in `Y`.

The jet conditions are imposed in the actual local discrete valuation
ring `O`, rather than in an assumed coefficient field. The proof establishes

\[
\dim_{\mathbb Q} O/\mathfrak m^k=kf.
\]

After clearing the pole of the generator, a rectangle of monomials
`T^j Y^i`, with `i<d`, has more unknown coefficients than local jet
conditions because `ef<d`. Rational linear algebra and denominator
clearing produce nonzero integer coefficients.

[RungeEffectiveLocalJets](../Laguerre/RungeEffectiveLocalJets.lean) proves
that the resulting polynomial `Q` satisfies

\[
Q\ne0,\qquad \deg_Y Q<d,\qquad
Q(T,a)=T^{-1}w\quad(w\in O).
\]

The local-ring construction is instantiated at every actual fixed-field
infinity prime in
[RungeEffectiveFixedField](../Laguerre/RungeEffectiveFixedField.lean).
No auxiliary polynomial or jet-vanishing condition is supplied as an
unproved input to that endpoint.

## Convergence, coverage, and finiteness

[RungeAnalyticLaurent](../Laguerre/RungeAnalyticLaurent.lean) constructs the
subfield of convergent Laurent germs from actual analytic Taylor series.
Every generic field element lies in it, because the generating roots are
the actual analytic Hermite branches. A convergent series with valuation
at most one is an actual analytic Taylor series; strict inequality makes
the corresponding function vanish at zero.

[RungeLaguerreSpecializationBranchesLaurent](../Laguerre/RungeLaguerreSpecializationBranchesLaurent.lean)
constructs the full factorization of the primitive equation, indexed by
generic Galois cosets. The factors are distinct and their number is
exactly the cover degree.
[RungeLaguerreGerms](../Laguerre/RungeLaguerreGerms.lean) carries that formal
factorization to an identity of actual analytic germs on a common
punctured neighborhood. Thus all specialized roots are covered.

The substitution `v=1/sqrt(t)` tends to the punctured neighborhood and
satisfies `v⁻²=t` exactly. Each auxiliary therefore tends to zero on its
selected branch. At an integral point its value is an integer, so it is
eventually zero. Since the cover equation is irreducible and the auxiliary
has smaller `Y`-degree, their resultant is nonzero. At a common zero,
the parameter is a root of this integer resultant, with absolute value at
most the absolute value of its trailing nonzero coefficient.

The finite union over branches, generic subgroups, and degrees below the
proved uniform cutoff gives the global Galois-exception finiteness
statement. Reducible pairs are included using their previously proved
exact finite set. Degrees one through four have no exceptions to the two
arithmetic conclusions.

## An executable exact Galois test

[GaloisExceptionSearch](../Laguerre/GaloisExceptionSearch.lean) provides
`galoisExceptionTest`, `galoisExceptionRowUpTo`, and
`arithmeticExceptionRowUpTo`. Their correctness concerns the actual
complex-root action of `H n (s : ℚ)`.

For a separable polynomial of degree `n ≥ 2`, the criterion is

\[
A_n\le G\quad\Longleftrightarrow\quad
n!\le2[\operatorname{Spl}(p):\mathbb Q].
\]

This is the subgroup-index criterion for the faithful permutation action;
it does not require irreducibility of the input polynomial.

The exact splitting-field degree is computed by searching finite
certificates. A certificate contains a monic irreducible integer modulus,
rational polynomial representatives for every root, quotient witnesses
for all coefficients of the full factorization, and an identity expressing
the quotient-field generator in those roots. Both inclusions in the
splitting-field characterization are therefore checked.

Every monic separable integer polynomial is proved to have such a
certificate. A natural weighted sum of its roots supplies an integral
primitive element. The executable search uses the encoding of the finite
certificate type and a Boolean verifier. Classical choices occur in the
erased existence proof, not in the runtime search. This is a total
correctness construction, not a practical replacement for computational
Galois software.

## The remaining effective step

The local auxiliary and analytic realization arguments above prove
existence. The complete path does not yet construct their data and a
global parameter cutoff through executable representations.

[RungeEffectiveCauchy](../Laguerre/RungeEffectiveCauchy.lean) already proves
an explicit integer cutoff from supplied disk, norm, and zero-jet data.
What remains is a terminating, verified construction of suitable Runge
data and quantitative analytic certificates for every actual fixed-field
cover, followed by assembly of their computable parameter cutoffs.

Accordingly the current exact row function requires a supplied bound `B`.
The qualitative finiteness proof must not be presented as a completed
effective enumeration of the full exception set.
