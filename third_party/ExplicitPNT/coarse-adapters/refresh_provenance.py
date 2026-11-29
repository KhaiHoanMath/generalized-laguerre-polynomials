#!/usr/bin/env python3
"""Record the exact separate coarse adapters; never edit their Lean sources.

The output describes the scratch module names. The consuming project records
the later CoarsePNT -> Laguerre.CoarsePNT import relocation separately.
"""
from pathlib import Path
import difflib
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
INVENTORY = WORK / "pnt_effective_inventory_bbcc0615"
STAGE = WORK / "pnt_vendor_staging/explicit-pnt-coarse-bbcc0615-lean433"
COMMIT = "bbcc0615a14ece5e6dcc8f80714e7a1e1cdd77b6"

ORIGINS = {
    "ZeroGap": ["ZetaCenteredEulerZeroFree"],
    "ZeroMass": ["RosserSchoenfeldZeroMass"],
    "ZeroPrimitive": ["RosserSchoenfeldZeroPrimitive"],
    "TrivialPrimitive": ["RosserSchoenfeldTrivialPrimitive"],
    "ExplicitFormula": ["RosserSchoenfeldExplicitFormula"],
    "ZeroTail": ["RosserSchoenfeldZeroTail"],
    "SmoothedError": ["RosserSchoenfeldSmoothedError"],
    "HalfLogStrip": ["ZetaHalfLogZeroFree", "ZetaStechkinZeroFree", "ZetaPhaseExactZeroBound"],
    "HalfLogError": ["RosserSchoenfeldSmoothedError", "RosserSchoenfeldSmoothingBudget"],
}
CHANGES = {
    "ZeroGap": "Extract only the elementary genuine-zero ordinate-square > 3 proof and its absolute-ordinate corollary, importing EtaCenteredEulerExpansion directly. The stronger later zero-free-region proof is excluded.",
    "ZeroMass": "Retain the exact xi/Poisson identities and actual nontrivial zeros with their analytic multiplicities. Replace height-14/54 inputs by ZeroGap, compare reciprocal ordinate squares with 4/3 times the Poisson weight, and prove the strict full mass bound < 1/16. Use the direct complex norm-square identity in the two norm comparisons.",
    "ZeroPrimitive": "Retain the atom, complete zero sum and exact Laplace transform. Use the separately proved coarse mass and 1/16 in norm/integrability majorants. A convert proof uses an explicit all-goals rfl/ring branch for Lean 4.33.1.",
    "TrivialPrimitive": "Use the separate zero-atom and transform names; retain the original trivial-zero functions, constants and conclusions.",
    "ExplicitFormula": "Use the separate zero and trivial primitives while retaining the literal upstream von-Mangoldt prime primitive and exact spectral/Laplace identities. Only quantitative mass coefficients change to 1/16.",
    "ZeroTail": "Use the separate full-mass summability theorem; retain the actual complete high-zero tail and the unchanged (8 + 2 log T) / T estimate.",
    "SmoothedError": "Expose the precise pointwise cutoff zero-edge bound as an explicit hypothesis. Retain the complete zero series and high-zero tail, with the separately proved 1/16 mass coefficient.",
    "HalfLogStrip": "Extract the actual half-logarithm strip proof from ZetaHalfLogZeroFree, the classical three-frequency family/kernel/weight bound from ZetaStechkinZeroFree, and only the elementary 3 < localZetaLogHeight proof from ZetaPhaseExactZeroBound. The distinct namespace retains the original actual zero and multiplicity types; no optimized phase comparison or division certificate is imported.",
    "HalfLogError": "New wrapper applying the generic coarse SmoothedError to the separately extracted actual HalfLogStrip and ZeroGap. Prove the explicit cutoff exp(3r/8) and its margin >= (1/10)/r for r >= 1000. The listed upstream sources identify the cutoff-edge and smoothing pattern, not a claim of byte-identical copying.",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def lexical_code(text):
    """Blank nested comments and quoted strings, preserving line numbers."""
    out = []
    i = depth = 0
    string = escaped = False
    while i < len(text):
        c = text[i]
        if depth:
            if text.startswith("/-", i):
                depth += 1; out.extend("  "); i += 2
            elif text.startswith("-/", i):
                depth -= 1; out.extend("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif string:
            out.append("\n" if c == "\n" else " ")
            if escaped: escaped = False
            elif c == "\\": escaped = True
            elif c == '"': string = False
            i += 1
        elif text.startswith("/-", i):
            depth = 1; out.extend("  "); i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.extend(" " * (end - i)); i = end
        elif c == '"':
            string = True; out.append(" "); i += 1
        else:
            out.append(c); i += 1
    if depth or string:
        raise RuntimeError("Unclosed comment or string in source snapshot")
    return "".join(out)


def main():
    index = load(INVENTORY / "import-graph-complete.json")["index"]
    selected = load(HERE / "primary-adapters.json")
    assert selected == ["CoarsePNT." + name for name in ORIGINS]
    assert set(p.stem for p in (HERE / "CoarsePNT").glob("*.lean")) == set(ORIGINS)
    vendor = load(STAGE / "provenance/manifest.json")
    assert vendor["module_count"] == 635
    build = load(HERE / "core-build-report.json")
    for module, filename in [
            ("CoarsePNT.HalfLogStrip", "half-log-strip-build-report.json"),
            ("CoarsePNT.HalfLogError", "half-log-error-build-report.json")]:
        report = load(HERE / filename)
        report["module"] = module
        build[module] = report
    records = {}
    patches = []
    snapshots = {}
    for name, origin_names in ORIGINS.items():
        path = HERE / "CoarsePNT" / (name + ".lean")
        adapted = path.read_bytes()
        snapshots[path] = adapted
        assert b"Copyright (c) 2026 David Sanftenberg" in adapted
        assert b"Released under Apache 2.0" in adapted
        origins = []
        original_texts = []
        for suffix in origin_names:
            module = "RiemannGaussian." + suffix
            entry = index[module]
            original = (INVENTORY / "source" / entry["path"]).read_bytes()
            git_blob = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
            assert git_blob == entry["sha"]
            origins.append({"module": module, "path": entry["path"], "git_blob": git_blob,
                            "sha256": sha(original), "bytes": len(original)})
            original_texts.append(original.decode())
        # A complete baseline-to-adapter diff records every adapted byte.
        # Multi-source extraction origins are all separately hash-pinned above.
        baseline = "" if name == "HalfLogError" else original_texts[0]
        from_name = "/dev/null" if name == "HalfLogError" else origins[0]["path"]
        patch = "".join(difflib.unified_diff(baseline.splitlines(keepends=True),
            adapted.decode().splitlines(keepends=True), fromfile=from_name,
            tofile="CoarsePNT/" + name + ".lean"))
        patches.append(patch)
        record = {"module": "CoarsePNT." + name, "path": "CoarsePNT/" + name + ".lean",
                  "namespace": "RiemannGaussian.CoarsePNT." + name,
                  "upstream_origins": origins, "adapted_sha256": sha(adapted),
                  "adapted_bytes": len(adapted), "adaptation": CHANGES[name],
                  "baseline_diff_sha256": sha(patch.encode())}
        evidence = build.get(record["module"])
        assert evidence and evidence.get("exit_code", evidence.get("exit")) == 0, (
            "Successful compile evidence is required for " + record["module"])
        assert evidence["source_sha256"] == record["adapted_sha256"]
        artifact = HERE / "build/lib/lean/CoarsePNT" / (name + ".olean")
        artifact_sha = sha(artifact.read_bytes())
        assert evidence["olean_sha256"] == artifact_sha
        log_path = Path(evidence["log"])
        evidence["log_sha256"] = sha(log_path.read_bytes())
        record["isolated_compile"] = evidence
        records[name] = record

    manifest = {
        "schema": "separate-coarse-pnt-adapters-v2", "repository": "dbsanfte/RiemannGaussian",
        "commit": COMMIT, "license": "Apache-2.0; original notices retained in every adapter",
        "scope": "Nine separately named project adaptations. The excluded sharp upstream theorem files remain unchanged.",
        "modules": records,
        "vendor_selection": {"module_count": 635, "namespace": "RiemannGaussian",
            "pristine_bytes": 8915382, "LeanCert_modules": 0,
            "roots_sha256": sha((HERE / "vendor-roots.json").read_bytes()),
            "closure_sha256": sha((HERE / "vendor-closure.json").read_bytes()),
            "staged_manifest_sha256": sha((STAGE / "provenance/manifest.json").read_bytes())},
        "validation": {"all_nine_adapters_compiled": True,
            "first_seven_literal_and_axiom_audit": load(HERE / "core-audit-report.json"),
            "half_log_strip_literal_and_axiom_audit": load(HERE / "half-log-strip-audit-report.json"),
            "normal_consuming_project_gate": "Required after module/import relocation; not replaced by these scratch compilation records."},
        "integration": {"planned_module_relocation": "CoarsePNT.* -> Laguerre.CoarsePNT.*",
            "namespace_unchanged": "RiemannGaussian.CoarsePNT",
            "final_relocated_hashes": "Recorded separately by the consuming project before its normal build and transitive axiom gate."},
        "generator_sha256": sha(Path(__file__).read_bytes()),
    }

    # Static scan is an independent source check, not a replacement for the
    # transitive kernel-axiom audit. It includes exactly the packaged sources.
    files = sorted((STAGE / "RiemannGaussian").rglob("*.lean")) + list(snapshots)
    assert len(files) == 644
    forbidden = re.compile(r"\b(?:axiom|sorry|admit|native_decide|unsafe|implemented_by|extern|ofReduceBool|ofReduceNat)\b|debug\.skipKernelTC")
    findings = []
    source_hashes = {}
    for path in files:
        data = path.read_bytes()
        snapshots.setdefault(path, data)
        key = str(path.relative_to(STAGE)) if path.is_relative_to(STAGE) else str(path.relative_to(HERE))
        source_hashes[key] = sha(data)
        code = lexical_code(data.decode())
        for match in forbidden.finditer(code):
            findings.append({"file": key, "line": code.count("\n", 0, match.start()) + 1,
                             "token": match.group()})
    assert not findings, findings
    for path, data in snapshots.items():
        assert path.read_bytes() == data, "Source changed during provenance capture: " + str(path)
    trust = {"scope": "Exactly 635 staged RiemannGaussian modules and nine separate coarse adapters",
             "module_count": 644, "source_sha256": source_hashes, "findings": findings,
             "method": "Nested comments and quoted strings are blanked; explicit proof-hole, unsafe/native and kernel-bypass tokens are then searched. Final transitive axiom audit remains authoritative.",
             "staged_manifest_sha256": manifest["vendor_selection"]["staged_manifest_sha256"],
             "generator_sha256": manifest["generator_sha256"]}
    (HERE / "source-provenance.json").write_text(json.dumps(manifest, indent=2) + "\n")
    (HERE / "upstream-to-coarse.patch").write_text("".join(patches))
    (HERE / "selected-source-trust-scan.json").write_text(json.dumps(trust, indent=2) + "\n")
    print(json.dumps({"adapters": len(records), "selected_sources": len(files),
          "all_origin_git_blobs_verified": True, "static_findings": findings,
          "source_provenance_sha256": sha((HERE / "source-provenance.json").read_bytes()),
          "complete_patch_sha256": sha((HERE / "upstream-to-coarse.patch").read_bytes()),
          "trust_scan_sha256": sha((HERE / "selected-source-trust-scan.json").read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
