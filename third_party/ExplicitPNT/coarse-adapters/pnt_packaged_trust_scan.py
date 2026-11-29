#!/usr/bin/env python3
"""Read-only lexical review of the exact packaged PNT closure and nine adapters.

This scan is supplementary evidence, not a substitute for Lean's kernel and
the consuming repository's complete transitive axiom audit. It invokes no Lean
process and reads no unselected upstream inventory or replay source.
"""
from pathlib import Path
from collections import Counter
import argparse
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
REPO = BASE / "generalized-laguerre-polynomials"
ADAPTERS = (
    "ZeroGap", "ZeroMass", "ZeroPrimitive", "TrivialPrimitive",
    "ExplicitFormula", "ZeroTail", "SmoothedError", "HalfLogStrip", "HalfLogError",
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def mask_comments_and_literals(text):
    """Retain positions while masking nested comments, strings and characters.

    Interpolated strings are separately recorded and must be reviewed rather
    than silently treated as literal-only content. None is expected in these
    ordinary mathematical proof modules.
    """
    out = list(text)
    n = len(text)
    i = 0
    constructs = Counter()
    interpolated = []

    def mask(a, b):
        out[a:b] = ["\n" if c == "\n" else " " for c in text[a:b]]

    while i < n:
        if text.startswith("/-", i):
            start = i
            depth = 1
            i += 2
            while depth and i < n:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError("Unterminated block comment")
            constructs["block_comment"] += 1
            mask(start, i)
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                end = n
            constructs["line_comment"] += 1
            mask(i, end)
            i = end
        elif text[i] == "r" and (m := re.match(r'r(#+)"', text[i:])):
            start = i
            close = '"' + m.group(1)
            end = text.find(close, i + len(m.group()))
            if end < 0:
                raise ValueError("Unterminated raw string")
            i = end + len(close)
            constructs["raw_string"] += 1
            mask(start, i)
        elif text[i] == '"':
            start = i
            prefix = re.search(r"([A-Za-z_][A-Za-z0-9_']*!)$", text[:i])
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            else:
                raise ValueError("Unterminated string literal")
            if prefix:
                interpolated.append(dict(
                    line=text.count("\n", 0, start) + 1,
                    prefix=prefix.group(1), literal=text[start:i]))
            constructs["string"] += 1
            mask(start, i)
        elif text[i] == "'" and (m := re.match(
                r"'(?:[^\\'\n]|\\(?:u[0-9A-Fa-f]{4}|x[0-9A-Fa-f]{2}|[^\n]))'",
                text[i:])):
            end = i + len(m.group())
            constructs["character"] += 1
            mask(i, end)
            i = end
        else:
            i += 1
    clean = "".join(out)
    assert len(clean) == len(text) and clean.count("\n") == text.count("\n")
    return clean, constructs, interpolated


RISK = re.compile(r"\b(?:axiom|axiomDecl|sorry|admit|sorryAx|native_decide|"
    r"ofReduceBool|ofReduceNat|implemented_by|extern|unsafe|unsafeCast|"
    r"trustLevel|trust_level|mkSorry|mkSyntheticSorry|mkUnsafe|mkAxiom|"
    r"skipKernelTC|skipKernelTCDuringImport|evalExpr|evalConst|evalConstCore|"
    r"evalConstCheck|mkNativeDecideProof|Lean\.ofReduce\w*)\b")
META = re.compile(r"\b(?:run_cmd|run_tac|run_meta|initialize|builtin_initialize|"
    r"elab|macro|macro_rules|elab_rules|declare_config_elab|syntax|partial|opaque|"
    r"set_option|addDecl|addAndCompile|evalTactic|runTermElab|registerTraceClass)\b")
COMPUTATION = re.compile(r"\b(?:decide|decide_cbv|bv_decide|rfl|norm_num|norm_num1|"
    r"kernel|native|debug|compiler|System\.FilePath|IO\.FS)\b")


def locations(pattern, text, original, module):
    lines = original.splitlines()
    return [dict(module=module, line=text.count("\n", 0, m.start()) + 1,
                 token=m.group(), source=lines[text.count("\n", 0, m.start())].strip())
            for m in pattern.finditer(text)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--adapters", type=Path,
        default=BASE / "pnt_coarse_contingency/CoarsePNT")
    parser.add_argument("--report", type=Path,
        default=BASE / "pnt_packaged_trust_scan_report.json")
    args = parser.parse_args()
    manifest_path = REPO / "third_party/ExplicitPNT/provenance/manifest.json"
    manifest_bytes = manifest_path.read_bytes()
    manifest = json.loads(manifest_bytes)
    assert manifest["module_count"] == len(manifest["modules"]) == 635
    declared = {REPO / v["path"] for v in manifest["modules"].values()}
    actual = set((REPO / "RiemannGaussian").rglob("*.lean"))
    assert actual == declared, ("Unlisted or absent packaged module", actual ^ declared)
    assert {p.stem for p in args.adapters.glob("*.lean")} == set(ADAPTERS)
    sources = {}
    for module, item in sorted(manifest["modules"].items()):
        path = REPO / item["path"]
        data = path.read_bytes()
        assert sha(data) == item["staged_sha256"], ("Packaged source mismatch", module)
        sources[module] = (path, data, "packaged_vendor")
    for name in ADAPTERS:
        path = args.adapters / (name + ".lean")
        sources["Laguerre.CoarsePNT." + name] = (path, path.read_bytes(), "active_adapter")
    assert len(sources) == 644
    findings = []
    metaprograms = []
    raw_counts = Counter()
    code_counts = Counter()
    computations = Counter()
    constructs = Counter()
    options = Counter()
    interpolation = []
    raw_locations = []
    records = {}
    for module, (path, data, kind) in sorted(sources.items()):
        text = data.decode()
        clean, c, strings = mask_comments_and_literals(text)
        constructs.update(c)
        interpolation.extend(dict(module=module, **s) for s in strings)
        raw = locations(RISK, text, text, module)
        risks = locations(RISK, clean, text, module)
        raw_counts.update(r["token"] for r in raw)
        code_counts.update(r["token"] for r in risks)
        raw_locations.extend(raw)
        findings.extend(risks)
        metaprograms.extend(locations(META, clean, text, module))
        computations.update(m.group() for m in COMPUTATION.finditer(clean))
        for match in re.finditer(r"\bset_option\s+(\S+)\s+(\S+)", clean):
            options[(match.group(1), match.group(2))] += 1
        records[module] = dict(path=str(path), source_class=kind, bytes=len(data), sha256=sha(data))
    # No source edits or partial promotion may pass silently during the scan.
    for module, (path, data, _) in sources.items():
        assert path.read_bytes() == data, ("Source changed during scan", module)
    assert manifest_path.read_bytes() == manifest_bytes
    hashes = {module: item["sha256"] for module, item in records.items()}
    canonical = json.dumps(hashes, sort_keys=True, separators=(",", ":")).encode()
    report = dict(
        scope="Exact main packaged635 sources plus exactly nine active coarse adapters; no inventory/replay sources",
        modules=len(sources), packaged_vendor_modules=635, active_adapter_modules=9,
        adapter_root=str(args.adapters.resolve()),
        source_bytes=sum(len(data) for _, data, _ in sources.values()),
        source_map_sha256=sha(canonical), source_map_encoding="UTF-8 JSON, sorted keys, separators=(comma,colon)",
        packaged_manifest_sha256=sha(manifest_bytes), scanner_sha256=sha(Path(__file__).read_bytes()),
        packaged_hashes_match=True, snapshot_unchanged=True,
        lexical_constructs=dict(constructs), interpolated_strings=interpolation,
        raw_risk_tokens=dict(raw_counts), code_risk_tokens=dict(code_counts),
        findings=findings, raw_risk_locations=raw_locations,
        metaprogram_and_option_tokens=metaprograms,
        metaprograms_except_options=[x for x in metaprograms if x["token"] != "set_option"],
        options=[dict(option=a, value=b, count=c) for (a,b),c in sorted(options.items())],
        computation_tokens=dict(computations), sources=records,
        boundary="Static lexical review only; normal compilation, literal theorem contracts and full transitive axiom audit remain separate checks.")
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k:v for k,v in report.items() if k not in
          ("sources", "raw_risk_locations", "metaprogram_and_option_tokens")}, indent=2))


if __name__ == "__main__":
    main()
