# Separate coarse prime-error chain

**Status: all nine adapters have compiled against the completed 635-module
upstream replay under Lean 4.33.1.** The first seven modules and `HalfLogStrip`
also passed four literal contracts and 32 transitive axiom probes, each using
only `propext`, `Classical.choice`, and `Quot.sound`. The consuming project's
relocated-source build, complete declaration audit, and final theta contract
remain separate verification steps.

The nine modules in `CoarsePNT/` use the distinct namespace
`RiemannGaussian.CoarsePNT`. They adapt the corresponding Apache-2.0 proofs
from `dbsanfte/RiemannGaussian` at commit
`bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6`; the original copyright notices
and license are retained. Exact source provenance and patches are recorded
alongside these sources. These are separately named project adaptations;
the excluded sharp upstream theorem files remain unchanged.

The new quantitative step is

$$
\sum_\rho \frac{m_\rho}{|\rho|^2}
\le \sum_\rho \frac{m_\rho}{(\operatorname{Im}\rho)^2}
\le \frac43\left(2+\gamma-2\log 2-\log\pi\right)
< \frac1{16}.
$$

The reflected Poisson sum is exact. The comparison uses the already proved
`3 < (Im ρ)²`, keeping the full set of actual nontrivial zeros, analytic
multiplicities, and both ordinate signs. The rational margin is

$$
\frac1{16}-\frac43\frac{2311}{50000}=\frac{131}{150000}>0.
$$

`ZeroPrimitive`, `TrivialPrimitive`, and `ExplicitFormula` retain the original
functions and Laplace identities in the new namespace. Their arithmetic side
is the original literal von-Mangoldt primitive. `ZeroTail` retains the full
high-zero bound. `SmoothedError` exposes its exact pointwise zero-edge premise;
`HalfLogStrip` and `HalfLogError` discharge it using the separately extracted
half-logarithm margin `1/(24*log(abs t+22))`. `ZeroGap` supplies the elementary
low-height exclusion without importing a stronger zero-free region.

The exact upstream root list is `vendor-roots.json`. Its closure,
`vendor-closure.json`, contains **635 RiemannGaussian modules**, totaling
**8,915,382 pristine bytes**, and no LeanCert source. The sharp upstream mass,
primitive, explicit-formula, tail and smoothed-error modules are not imported.
Neither the finite Hardy sign checks nor the height-fourteen/fifty-four
completeness certificates occur in this graph. The already checked contact-root certificate remains a dependency; the
resource-heavy ExactDivision and PhaseDivisionData modules are excluded.

`CoarseCoreAudit.lean` checks the actual reciprocal-zero mass and actual
smoothed prime primitive, with 18 transitive axiom probes. `HalfLogStripAudit.lean`
checks the actual strip and multiplicity inequality, with 14 further probes.
`source-provenance.json` records all nine source hashes, exact pinned upstream
origins, compilation evidence, and the later module-relocation obligation.
`upstream-to-coarse.patch` records complete baseline-to-adapter changes;
the multiple extraction origins of `HalfLogStrip` are individually pinned.
`selected-source-trust-scan.json` covers exactly the 635 staged upstream sources
and these nine adapters. That source scan supplements the kernel-axiom audit.

Only the nine modules listed in `primary-adapters.json` belong to the chosen
route. The historical strong signed-pole draft is outside `CoarsePNT/` and is
not part of the promoted source set.
