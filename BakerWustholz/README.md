# Baker–Wüstholz proof

This directory contains a Lean 4.33.1 backport of the proof submitted in
[`SkidanovAlex/leaneval-deepseek`](https://github.com/SkidanovAlex/leaneval-deepseek/tree/896822d055dbaee35de1ca04cf46c2bf203000c9)
at commit `896822d055dbaee35de1ca04cf46c2bf203000c9`. The statement is the
[LeanEval benchmark](https://github.com/leanprover/lean-eval/tree/f03b744959aac50ab1dd8ee2d4dd4397df5d4e6f)
at commit `f03b744959aac50ab1dd8ee2d4dd4397df5d4e6f`.

The Laguerre application uses the specialization to at most eight logarithms
of positive rational numbers, with coefficient `2^128`. The varying-rank
scalar and simultaneous estimates used elsewhere in the project have their
own proofs; they are not consequences of this fixed-eight specialization.

## Entry points

| File | Content |
| --- | --- |
| [RationalEight.lean](RationalEight.lean) | The real rational specialization used by the Laguerre proof. |
| [BenchmarkFixture.lean](BenchmarkFixture.lean) and [BenchmarkStatement.lean](BenchmarkStatement.lean) | The benchmark definitions and complete expected proposition, elaborated before importing the candidate proof. |
| [BenchmarkContract.lean](BenchmarkContract.lean) | The universal number-field theorem with exactly the benchmark hypotheses; `exact_universal_contract` checks the independently defined proposition. |
| [ClosureAudit.lean](ClosureAudit.lean) | The transitive axiom check for the exported Baker–Wüstholz declarations. The repository audit additionally checks private declarations by source module. |

## Sources and compatibility

The 991 candidate files and one benchmark fixture are combined in dependency
order into 24 module checkpoints. `SOURCE` markers preserve the original
module boundaries. Private helper names are made unique during amalgamation;
two definitions needed across checkpoint boundaries are exported.
[source_manifest.json](source_manifest.json) records the original upstream
modules and their hashes.

The project pins Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. The exact API changes, source
hashes, and earlier compilation records are in
[provenance.json](provenance.json). The compatibility modules provide:

- `SymmetricEval`: symmetric-polynomial evaluation and its prerequisites.
- `Compat004`: Hasse-derivative compatibility and the finite-place extension formula.
- `Compat007`: evaluation of a finite sum of derivations.
- `Compat014`: Krull-dimension and nontriviality equivalences, and a finite-span height bound.

An internal ring-equivalence helper requires `Module.Free ℤ` instances,
supplied in its applications to rings of integers. A finite product of
integral denominators replaces the later `natDenominator` API. Neither
adaptation adds a hypothesis to the universal benchmark theorem.

## Verification

Run the complete repository gate from the repository root:

```sh
bash verification/check.sh --fetch-cache
```

The gate validates all local modules through Lake and rebuilds stale modules,
checks the public theorem contracts, and permits only `propext`,
`Classical.choice`, and `Quot.sound` as transitive axioms. The independent contract is
`BWBenchmarkContract.exact_universal_contract`.

Large modules are built sequentially. The library settings in
[lakefile.toml](../lakefile.toml) are `moreLeanArgs = ["-j1", "-M4800"]`.
These control resources without weakening kernel checking. The
[verification guide](../verification/README.md) explains the complete gate
and the distinction between source checks and mathematical coverage.

## Comment cleanup and historical records

[comment_sanitization.json](comment_sanitization.json) records the original
publication cleanup of runtime metadata and trailing whitespace.
[comment_cleanup_2026-11-29.json](comment_cleanup_2026-11-29.json) records the
later cleanup of 20 files: 94 repeated task-dispatch module comments and
12 obsolete status comments were removed, and 37 comments were revised,
based on commit `bba399201df3ea2ff00b8b31fb326f735cd6362c`.
The cleanup removes 995,731 bytes while preserving every byte outside
comments. Mathematical explanations and theorem docstrings are retained,
with obsolete claims about admitted proofs and blocked dependencies corrected.
`SOURCE` markers, copyright notices, and author attributions are unchanged.

The later certificate contains the before/after source hashes, the hash of
the unchanged non-comment source, and the exact edited-comment spans and
hashes. It records a source comparison; compiler and axiom-audit results
come from the repository verification gate. Earlier manifests and
compilation records remain historical snapshots, with the later
normalization identified separately in `provenance.json`.

## License

The proof and identified Mathlib adaptations use the Apache 2.0 license.
The upstream [LICENSE](LICENSE) and [NOTICE](NOTICE) are retained. This
directory contains the Baker–Wüstholz proof closure and the compatibility
sources identified in the provenance record.
