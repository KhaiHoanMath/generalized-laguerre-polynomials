# Effective Theorem 1.1: preservation checkpoint

**Full normal repository verification is incomplete.** This branch preserves
the exact frozen source for the effective Theorem 1.1 continuation.

The complete effective theorem and its component proofs have compiled in
their individual Lean checks. The original normal repository run was
interrupted after an execution-service disconnect. A fresh full normal run
is pending or in progress; this checkpoint claims no completed repository-wide
gate or successful CI run for the expanded source snapshot.

- [Effective theorem and specified cutoff](Laguerre/TheoremOneOne.lean)
- [Actual numerical Chebyshev theorem](Laguerre/ExplicitChebyshev.lean)
- [Frozen manifest of all 1,261 Lean source files](verification/EFFECTIVE_THEOREM_ONE_ONE_SOURCES.sha256)
- [Selected explicit-PNT source provenance](third_party/ExplicitPNT/PROVENANCE.md)

The last successful published audit belongs to
[`ad04f91`](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/commit/ad04f911a5c91c08526ebbb43c8e852bdc42edb6)
and its earlier source snapshot:
[successful component audit](https://github.com/KhaiHoanMath/generalized-laguerre-polynomials/blob/ad04f911a5c91c08526ebbb43c8e852bdc42edb6/verification/AUDIT_2026-11-29_EFFECTIVE_COMPONENTS.md).
That audit does not certify this expanded checkpoint. Other retained reports
describe their own historical revisions.

The public verification command is:

```sh
bash verification/check.sh --fetch-cache
```

This preservation branch is `work/effective-theorem-one-one-checkpoint`. Final success documentation and main
publication remain contingent on a complete fresh normal verification run.
