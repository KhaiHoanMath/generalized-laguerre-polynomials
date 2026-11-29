# Coarse analytic adapters for the effective Laguerre theorem

These nine modules are installed in
[`Laguerre/CoarsePNT`](../../../Laguerre/CoarsePNT), under the distinct
declaration namespace `RiemannGaussian.CoarsePNT`. They adapt David
Sanftenberg's Apache-2.0 proofs at RiemannGaussian commit
`bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6`. The original author notices and
[license](LICENSE) are retained. The excluded sharper upstream theorem
files remain unchanged.

The complete consuming proof is
[`Laguerre/ExplicitChebyshev.lean`](../../../Laguerre/ExplicitChebyshev.lean).
Its conclusion concerns Mathlib's actual Chebyshev theta function, with
the sole premise `Real.exp 2000000 ≤ x`. The
[normal verification report](../../../verification/AUDIT_2026-11-29_EFFECTIVE_THEOREM_ONE_ONE.md)
records the integrated source build, literal contracts, and full transitive
axiom audit. The [source manifest](../../../verification/EFFECTIVE_THEOREM_ONE_ONE_SOURCES.sha256)
includes every adapter after module relocation.

| Module | Role |
| --- | --- |
| `ZeroGap` | Extracts the centered-Euler proof that every actual nontrivial zero has squared imaginary part greater than three. |
| `ZeroMass` | Uses the exact reflected Poisson mass to prove the sufficient full reciprocal-square bound `1/16`, with actual multiplicities and both ordinate signs. |
| `ZeroPrimitive` | Retains the complete logarithmically smoothed zero series, its summability, and its Laplace transform. |
| `TrivialPrimitive` | Retains the full trivial-zero contribution and its explicit bound. |
| `ExplicitFormula` | Proves equality with the actual finite von Mangoldt primitive by the original Laplace-uniqueness argument. |
| `ZeroTail` | Retains the complete high-zero tail estimate. |
| `SmoothedError` | Combines the exact formula, coarse mass, and high-zero tail at any explicitly supplied zero edge. |
| `HalfLogStrip` | Extracts the classical three-frequency family and the proved strip of width `1/(24*log(abs t+22))`. |
| `HalfLogError` | Supplies that strip for every actual nontrivial zero and proves the explicit cutoff rate `1/(10*r)` for `r ≥ 1000`. |

## Exact source records

- [source-provenance.json](source-provenance.json) records each original
  pinned Git blob and SHA-256, the adapter source hash, actual successful
  compile evidence, and compiled-artifact hash.
- [upstream-to-coarse.patch](upstream-to-coarse.patch) records the complete
  baseline-to-adapter changes. `HalfLogStrip` separately identifies all
  three source files from which its proof is extracted. `HalfLogError` is
  identified as a new wrapper around the proved analytic interfaces.
- [module-relocation.json](module-relocation.json) and
  [adapter-to-project.patch](adapter-to-project.patch) record the exact
  import relocation from `CoarsePNT.*` to `Laguerre.CoarsePNT.*`. The
  declaration namespaces and proof bodies are preserved.
- [selected-source-trust-scan.json](selected-source-trust-scan.json)
  records the preliminary static scan of the 635 packaged upstream files
  and nine isolated adapters. The integrated scan is recorded alongside
  the full repository verification.
- [isolated-replay-README.md](isolated-replay-README.md) preserves the
  earlier build and contract record. Its separate checks supplement the
  final normal repository gate.

The [upstream provenance](../PROVENANCE.md) records the exact 635-module
dependency closure and its separate completed replay. No finite low-zero
completeness certificate, LeanCert module, or high-frequency ExactDivision
certificate is part of this selected chain. The retained contact-root
certificate is compiled and audited normally.

The permitted transitive axioms are `propext`, `Classical.choice`, and
`Quot.sound`. The public theta estimate and effective Theorem 1.1 have
no unproved mathematical input.
