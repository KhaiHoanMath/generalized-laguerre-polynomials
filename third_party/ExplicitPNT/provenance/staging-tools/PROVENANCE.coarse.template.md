# Provenance and adaptation record

| Source | Pinned commit | Modules | License |
|---|---|---:|---|
| `dbsanfte/RiemannGaussian` | `bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6` | @MODULE_COUNT@ | Apache-2.0 |

The documented source closure contains @MODULE_COUNT@ Lean files and
@SOURCE_BYTES@ packaged source bytes, installed in
[`../../RiemannGaussian`](../../RiemannGaussian). This metadata directory is
`third_party/ExplicitPNT/` in the consuming repository. The exact module list
is `provenance/SOURCES.txt`; the import closure is `provenance/import-graph.json`.

The nine separately named project adaptations use the namespace
`RiemannGaussian.CoarsePNT`. The excluded sharp upstream theorem files remain
unchanged.
Their `1/16` mass bound retains actual analytic multiplicities and both
ordinate signs. No finite zero certificate or LeanCert module belongs to
this selected upstream closure.

The final zero-free input is the separately extracted half-logarithm strip
`1 / (24 * log (abs t + 22))`. The original sharp margin statements remain
unchanged. `ZetaPhaseExactDivision`, `ZetaPhaseDivisionData`, and their unused
resource-repair experiments are outside the selected source closure. The
contact-root certificate is still included and must pass the normal gate.
`HalfLogStrip` uses a separately extracted classical coefficient family with
the original actual nontrivial-zero and analytic-multiplicity types.

## Machine-readable evidence

- `provenance/git/`: commit-resolved root and namespace trees. Their Git object
  hashes are recomputed before staging; each source blob is checked against
  its tree path and the original fetched index.
- `provenance/manifest.json`: original Git blob SHA-1, original SHA-256,
  replayed SHA-256, packaged SHA-256, imports, exact compatibility patches,
  and the verified replay fingerprint for every selected module.
- `provenance/patches/upstream-to-adapted.patch`: the complete source port,
  including the recorded API/import updates. Historical experiments on
  excluded modules are not part of these packaged source patches.
- `provenance/patches/adapted-to-staged-notices.patch`: packaging comments only.
- `provenance/replay/`: the completion report, selected build metadata, source
  hash records, and compatibility manifests from the quiescent replay.
- `provenance/replay-tools/`: historical and immutable launch-verified replay
  implementations, kept distinguishable by their filenames and hash records.
- `provenance/staging-tools/`: the exact packaging script and templates, with
  hashes recorded in the source manifest. The archived script accepts
  `--evidence-root` to reuse the included Git evidence.
- `provenance/upstream-config/`: exact upstream package/toolchain files for
  reference. They do not configure the consuming project's dependencies.

When added, `provenance/replay-resources/` separately records launch arguments
and measured resource use. Its manifest binds the selected final resource
record to the exact completed replay-report hash; a successful process exit
by itself is not treated as proof of a completed replay.

The recursive replay key retains its historical opaque format identifier,
which mentions an old shim. No shim is included: the relevant imports use
the genuine pinned `Mathlib.Data.Real.Basic` module. Any expanded external
cache-coverage record is separate from the actual source/import closure.

## Reproduction and final checks

The staging program reconstructs each adapted source from its pristine blob
and recorded patches. It rejects unrecorded edits, stale fingerprints,
missing or mismatched artifact hashes, failed selected builds, active replay
processes, changed snapshots, and unexpected dependencies. Packaging copies
the exact replayed source bytes and appends only a recorded notice to changed
files; it changes no theorem statement or proof.

The consuming repository must compile the packaged sources and the separate
coarse analytic chain normally, check the actual exported theorem statements,
and audit their transitive axioms. The target trust set is `propext`,
`Classical.choice`, and `Quot.sound`. That audit is a separate obligation,
not an inference from this provenance record.
