# Quantitative prime number theorem dependency

This directory contains the dependency closure of `MediumPNT`, the theorem

\[
\exists c>0:\quad \psi(x)-x=O\bigl(x\exp(-c(\log x)^{1/10})\bigr),
\]

from the **PrimeNumberTheoremAnd** development, using the Lean 4.33 port in
the **Goldbach** project. These are third-party proofs, not new proofs authored
for the Laguerre formalization.

## Pinned source and license

- Port source: [subfish-zhou/goldbach-lean](https://github.com/subfish-zhou/goldbach-lean),
  commit `9d4c3a4010d42aedd9e7231bf94386019cfffccc`.
- Original project: [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd).
- License: Apache License 2.0; the complete license is included in [LICENSE](LICENSE).
- Existing author and copyright notices in the source files are retained.

Only the fourteen modules needed by `PrimeNumberTheoremAnd.MediumPNT` are
included. In particular, the unrelated `Wiener` and `Consequences` modules
are not part of this dependency closure.

## Adaptation

The source port uses Lean 4.33.0-rc1. This copy is checked against the Laguerre
project's pinned Lean 4.33.1 and mathlib revision. Blueprint documentation
attributes and the corresponding `Architect` imports are removed; their
mathematical proof terms are unaffected. Documentation-only `blueprint_comment`
commands are converted to ordinary comments. The transformation removes 95
blueprint attributes across the fourteen files. Every copied file is marked as
adapted. A byte comparison against the pinned Git blobs confirms that these
documentation changes are the only source changes; no mathematical proof body
was edited.

The complete upstream license wording is retained. Its extra trailing blank
line is normalized.

The repository's verification script builds this library and checks the
transitive axiom dependencies of the results used by the Laguerre theorems.
The checked declarations use only `propext`, `Classical.choice`, and
`Quot.sound`; no external prime-number-theorem axiom is introduced.

## Scope of the quantitative conclusion

`MediumPNT` proves the existence of a positive constant and an asymptotic
error bound. The Laguerre consequences prove existential degree thresholds,
uniform in all later choices of the polynomial parameter, factor, block, and
interval width. This development does not extract a numerical cutoff or a
computable threshold from the analytic proof.
