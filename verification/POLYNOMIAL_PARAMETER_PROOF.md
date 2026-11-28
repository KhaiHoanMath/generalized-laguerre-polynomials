# Unconditional arithmetic in every fixed polynomial range

## Statement and quantifiers

The new endpoint is
`Laguerre.exists_polynomial_parameter_arithmetic` in
[`PolynomialParameterArithmetic.lean`](../Laguerre/PolynomialParameterArithmetic.lean):

\[
\forall A\in\mathbf N\;\exists N_A\in\mathbf N\;\forall n,s\in\mathbf N,
\quad n\ge N_A,\quad 0<s\le n^A
\Longrightarrow
H_n(s;X)\text{ is irreducible and its Galois image contains }A_n.
\]

The exponent is fixed before the degree threshold is chosen. The theorem
does not supply one threshold uniform in all exponents, and does not
claim the arbitrary-parameter conclusion of Theorem 1.1. Its thresholds
are existential; no numerical or computable cutoff is asserted.

The proof uses no Matveev estimate, simultaneous logarithm estimate,
primitive-group classification, or Hermite interpolation hypothesis.
The new Hermite rank theorem is logically independent of this parameter
range improvement.

## 1. Irreducibility and primitivity

The existing
[`SubexponentialArithmetic.lean`](../Laguerre/SubexponentialArithmetic.lean)
proves both conclusions whenever
\(\log s<n^{1/8}\), uniformly in sufficiently large degree. For fixed
\(A\), the elementary estimate
\(A\log n<n^{1/8}\) eventually holds. Consequently every positive
\(s\le n^A\) satisfies that range condition.

This comparison, including \(A=0\), is proved in
[`PolynomialParameterComparison.lean`](../Laguerre/PolynomialParameterComparison.lean).
Its second elementary lemma gives
\(s+n\le n^{A+2}\) for \(n\ge2\) and \(s\le n^A\).
The latter bound lets the arithmetic progression argument use one
fixed exponent \(a=A+2>0\), without changing the parameter range in the
final theorem.

## 2. A coprime odd Newton packet

The range \(s\le n^3/(10\log n)\) already has alternating containment by
the proved cubic prime-cycle argument. Above this boundary,
[`PolynomialOddNodes.lean`](../Laguerre/PolynomialOddNodes.lean) constructs
a prime \(p>n\) and a node \(0\le j<n\) such that

\[
p\mid s+j,\qquad N=n-j\ge3,\qquad 2N\le n,
\qquad \gcd\bigl(N,v_p(s+j)\bigr)=1.
\]

Here is the reason for using a factorial step. Set
\(\delta=6a!\) and choose widths
\(N=3+\delta t\). The proved rough-prime noncube progression theorem
supplies a prime for which
\(e=v_p(s+j)>0\) and \(3\nmid e\). Since
\(s+j\le s+n\le n^a<p^a\), one has \(e<a\), hence
\(e\mid a!\mid\delta\). It follows that
\[
\gcd(N,e)=\gcd(3+\delta t,e)=\gcd(3,e)=1.
\]
The normalization by the greatest common divisor of the progression
start and its step is included in the checked arithmetic proof. The
threshold depends on \(a\), which is permitted because \(A\) is fixed.

## 3. Actual inertia is transitive on the packet

[`CoprimeInertiaPackets.lean`](../Laguerre/CoprimeInertiaPackets.lean)
constructs an actual prime ideal of the number-field splitting field
above \(p\). The associated packet consists of the roots reducing to
zero and has exactly \(N\) elements. Ideal inertia preserves the packet
and fixes every root outside it.

For any packet root \(x\), the proved orbit-denominator theorem gives
\[
N\mid e\,|I\cdot x|.
\]
Coprimality cancels \(e\), so \(N\mid|I\cdot x|\). The orbit is nonempty
and contained in the packet of size \(N\); therefore it equals the whole
packet. This proves transitivity directly. Neither cyclic inertia nor
an assumed cycle of length \(N\) occurs in the argument.

The packet and its actual action are transported to the complex roots
through the canonical root-set equivalence. The ambient action is
primitive by Step 1. Its pointwise stabilizer of the packet complement
contains inertia and is therefore transitive on the packet. The packet
has at least two elements and a nonempty complement. Mathlib's proved
`MulAction.IsPreprimitive.is_two_pretransitive` then gives double
transitivity. The similarly named `proof_wanted` declarations in
Mathlib's Jordan file are not used by this proof.

The assembled fixed-polynomial result appears in
[`PolynomialParameterPrimitivity.lean`](../Laguerre/PolynomialParameterPrimitivity.lean).

## 4. Double transitivity and small support imply alternating containment

The existing arithmetic progression and inertia argument supplies a
nonidentity actual root permutation moving at most \(n/10\) roots,
uniformly above the cubic boundary. The new elementary group argument
is in
[`PrimitiveDoubleTransitive.lean`](../Laguerre/PrimitiveDoubleTransitive.lean)
and its actual-family application in
[`PrimitiveDoubleTransitiveLaguerre.lean`](../Laguerre/PrimitiveDoubleTransitiveLaguerre.lean).

For a doubly transitive permutation group, let \(m\) be the smallest
support of a nonidentity element. If \(m\ge4\), averaging a commutator
intersection over a point stabilizer proves
\[
m(n-m)\le3\bigl((n-m)+(m-2)(m-1)\bigr),
\qquad n\le6m.
\]
But the available element gives \(m\le n/10\), a contradiction.
If \(m=2\), the group contains a transposition, and primitivity gives
the full symmetric group. If \(m=3\), it contains a three-cycle, and
the proved primitive three-cycle theorem gives alternating containment.
This proof uses elementary permutation-group arguments and contains no
finite-simple-group classification input.

The counting argument follows the proof of Theorem 3.1 in
Bernd Schomburg, *Bochert's results on the minimal degree of multiply
transitive permutation groups*,
[arXiv:2209.12049v1, pages 4–5](https://arxiv.org/pdf/2209.12049v1).
The formal theorem retains the coarser bound `n≤6m`, which suffices here.
The source and license of the adapted elementary counting and commutator
lemmas are recorded in
[DoubleTransitiveSupport_PROVENANCE.md](../third_party/DoubleTransitiveSupport_PROVENANCE.md).

## 5. Padé normalization

`padeTable_polynomial_parameter_arithmetic A` gives the same conclusion
for the actual normalized numerator when \(b+1\le a^A\), and for the
actual normalized denominator when \(a+1\le b^A\), once their respective
degrees are sufficiently large.

The numerator uses degree \(a\), parameter \(b+1\), and a nonzero rational
scalar. The denominator uses degree \(b\), parameter \(a+1\), composition
with \(-X\), and a nonzero rational scalar. The proof transports both
irreducibility and alternating containment through those exact changes.
The quartic corollary is the specialization \(A=4\).

## Verification commands

```lean
import Laguerre.PolynomialParameterArithmetic
#check Laguerre.exists_polynomial_parameter_arithmetic
#check Laguerre.exists_quartic_parameter_arithmetic
#check Laguerre.padeTable_polynomial_parameter_arithmetic
#print axioms Laguerre.exists_polynomial_parameter_arithmetic
#print axioms Laguerre.padeTable_polynomial_parameter_arithmetic
```

The repository-wide verification gate checks these declarations together
with the other project endpoints. The separate transitive axiom checks
are important here because importing a source file does not mean every
unrelated declaration in that file belongs to the proof dependency graph.
