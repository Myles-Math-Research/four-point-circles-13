# SPDX-License-Identifier: MIT
"""Read-only static audit of the four-point circle source release. Python 3.10+.

Examples
    python3 -B check_sources.py /path/to/extracted/package --provenance required
    python3 -B check_sources.py /path/to/kernel --profile proof --provenance off
    python3 -B check_sources.py /path/to/package --profile branches --family compat
    python3 -B check_sources.py --self-test

Pass the extracted release directory, not an archive. Subtrees named tools, tmp, build436, .lake, .git, __pycache__ or .venv are
never entered. Keep release sources out of those locations. The scanner does not
import any package code or invoke Lean. Exit 1 means a policy or inventory
error. Default provenance reports omissions without making them proof errors.
Use --provenance required for a package advertised as regenerable. Input
availability assumes the generators and their data can be staged together.
A clean Lean build and an object trust scan remain necessary.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import os
from pathlib import Path
import re
import stat
import sys
import tempfile
from collections import defaultdict

# Canonical direct-import adjacency digests. These bind the expected release
# graphs, not the contents of the declarations or the truth of a theorem.
EXPECTED = {
    "CirclesProof": (901, "49fb5011fc860b65a7070d2ceda522229ddbca3b9452a046cb7d32925543ea79"),
    "CirclesProofFast": (238, "c2a28f19f370515974f5d1c9a325eeb389c6bed61b457b79a623448252125077"),
    "globalFDKernel": (159, "c3b8c180f11eda5e2440c0f5be9d08d671ec0d9b2e37dad8da3834e9f466439c"),
    "compatDDPure": (243, "eaabc0fa699064ac85efd59b12ae77b2ce939d53dbd8834113acaa8a31bc0a40"),
    "globalKernelChecks": (130, "3fc8cd55d56c0ddf9323cdfb675c000f6d1a5b2cd312b4157e3b7e22a9732f30"),
    "globalFDSamples": (117, "410f3eb59439bc2721f80023a0886cf12738f560a61e730a7800c95a8bc484f6"),
    "compatKControls": (244, "6f556d327854ddfe8c0af29df62bbcef13d9cca901541fc2f7f40f8f5343137d"),
    "compatDDControls": (132, "f34bc4b128fcefecaad63b57f663e03fc594f7f4666d18bff132071d5dd46d35"),
}
PROFILES = {
    "proof": ["CirclesProof"],
    "fast": ["CirclesProofFast"],
    "branches": ["globalFDKernel", "compatDDPure"],
    "controls": ["globalKernelChecks", "globalFDSamples", "compatKControls"],
    "fast-controls": ["compatDDControls"],
    "all": list(EXPECTED),
}
BUILTINS = {"Init", "Std", "Lean"}
DD_NATIVE = {x: 1 for x in ("compatDDChecks", "compatJProof", "compatJTags", "searchJCoverage")}
FAST_NATIVE = {
    **DD_NATIVE, "TwoCentersNative": 1, "globalNative": 1, "searchFreeNative": 1,
    "sourcesFixedNative": 1, "classifyRowsValid": 2,
    **{f"auditFast{i}": n for i, n in enumerate([10] * 8 + [1])},
    **{f"classifyPack18_{i}": n for i, n in enumerate([20, 17, 17, 15, 10, 7, 2])},
    **{f"classifyPack19_{i}": n for i, n in enumerate([2, 2, 2, 1])},
}
NATIVE_BY_ROOT = {"CirclesProofFast": FAST_NATIVE, "compatDDControls": DD_NATIVE}
DRIVERS = ["Rebuild.py", "CirclesReplay.py", "CirclesTrust.py"]

# Extra dependencies read as text, including fast-side Lean templates which
# ARE NOT imports of the pure entry points. AST walking adds local .py imports.
CHARTS = "classify18.txt classify19.txt audit18_exact.jsonl audit19_exact.jsonl"
PAIRS = "sources_pairs.jsonl sources_marks.jsonl"
FAMILIES = {
    "global": (
        "global_rules global_invariants global_sym global_cuts global_live global_links global_trials sources_tables_lean sources_pairs",
        CHARTS + " " + PAIRS,
    ),
    "compat": (
        "compat_frames compat_inverse compat_polys compat_jtable compat_tags search_jcases compat_dd compat_extract compat_batch compat_route compat_ids compat_triangular compat_masks",
        CHARTS + " compat_masks.jsonl searchJCoverage.lean compatJTags.lean compatJProof.lean compatDDData.lean compatDDChecks.lean compatDDSound.lean compatDD.lean compatJData.lean",
    ),
    "search": (
        "search_cases search_realized search_k4 search_orbit search_forced search_jcases search_pack",
        CHARTS + " " + PAIRS + " auditCharts.lean TwoCentersFF.lean CirclesSync.jsonl",
    ),
    "sources": (
        "sources_pairs sources_tables_lean sources_mod_data sources_mod_kernel two_centers_data CirclesSync CirclesMap",
        CHARTS + " " + PAIRS + " CirclesSync.jsonl searchRetained.lean",
    ),
    "common": (
        "audit_generate audit_rows audit_retained classifyKernelGen classifyPackGen classifyTermBuild classifyValidGen orchard_batch orchard_leaves exactFFBridge exactPositive exactProducts exactReduced",
        CHARTS + " classify20.txt classifyPerms.lean orchard18.orientation.keep orchard19.orientation.keep orchard18.orientation.drop orchard19.orientation.drop",
    ),
}
# This checks the table regeneration layer starting from existing input tables.
# It does not require Sage to rediscover the mask ledger or a new chart search.
SKIP = {"tools", "tmp", "build436", ".git", "__pycache__", ".lake", ".venv"}
RAW_IMPORT = re.compile(r"^import\s+(\w+)\s*$", re.M)
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)\s+)*import\b[^\n]*", re.M)
BLOCKED = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|opaque|extern|implemented_by|include_str|"
    r"run_cmd|run_tac|partial|macro|elab|initialize|builtin_initialize|meta|trustCompiler)\b"
)
TOK = re.compile(r'--[^\n]*|/-|-/|"(?:[^"\\]|\\.)*"|"')
COMMENT = re.compile(r"/-|-/")


def lean_code(text: str) -> str:
    """Discard strings, line comments and nested block comments."""
    p, depth, out = 0, 0, []
    while m := (COMMENT if depth else TOK).search(text, p):
        if not depth:
            out.append(text[p:m.start()])
        token = m.group()
        if token == "/-":
            depth += 1
        elif token == "-/":
            depth -= 1
        if depth < 0 or token == '"':
            raise ValueError("unbalanced Lean comment or string")
        if not depth:
            out.append(" ")
        p = m.end()
    if depth:
        raise ValueError("unclosed Lean comment")
    return "".join(out) + text[p:]


def parse_lean(path: Path):
    raw = path.read_text(encoding="utf-8-sig")
    code = lean_code(raw)
    deps = []
    for m in IMPORT.finditer(code):
        h = re.fullmatch(r"import[ \t]+([A-Za-z_]\w*)\s*", m.group().strip())
        if not h:
            raise ValueError("unsupported import syntax: " + m.group()[:100])
        deps.append(h.group(1))
    if deps != RAW_IMPORT.findall(raw):
        raise ValueError("imports differ from simple replay-driver syntax")
    return deps, sorted(set(BLOCKED.findall(code))), len(re.findall(r"\bnative_decide\b", code))


def is_link(st) -> bool:
    return stat.S_ISLNK(st.st_mode) or bool(getattr(st, "st_file_attributes", 0) & 0x400)


def audit_tree(root: Path, flat: bool):
    """Index basenames, never following a symbolic link or Windows reparse point."""
    idx = defaultdict(list)
    errors = []
    def visit(path: Path, level: int):
        if level > 8:
            errors.append(f"depth limit exceeded: {path}")
            return
        with os.scandir(path) as items:
            for e in items:
                p = Path(e.path)
                if e.name.casefold() in SKIP:
                    if not flat and e.name.casefold() in {"build436", ".lake"}:
                        errors.append(f"active build/cache directory excluded: {p}")
                    continue
                st = e.stat(follow_symlinks=False)
                if is_link(st):
                    errors.append(f"link/reparse point excluded: {p}")
                elif stat.S_ISDIR(st.st_mode):
                    if not flat:
                        visit(p, level + 1)
                elif stat.S_ISREG(st.st_mode):
                    idx[e.name.casefold()].append(p)
    visit(root, 0)
    return idx, errors


def signature(g):
    src = "\n".join(n + " " + ",".join(g[n]) for n in sorted(g))
    return len(g), hashlib.sha256(src.encode()).hexdigest()

class Audit:
    def __init__(self, root, flat=False, allow_objects=False):
        self.root = root
        self.index, problems = audit_tree(root, flat)
        self.errors = set(problems)
        self.cache = {}
        if not allow_objects:
            for filename, paths in self.index.items():
                if re.search(r"\.[oi]lean(?:\.|$)", filename):
                    for p in paths:
                        self.errors.add(f"prebuilt Lean object: {p}")
        for name in BUILTINS:
            if self.index.get(name.casefold() + ".lean"):
                self.errors.add(f"possible system-module shadowing: {name}.lean")

    def file(self, name, failures, home=None, who=""):
        paths = self.index.get(name.casefold(), [])
        hint = " required by " + who if who else ""
        if not paths:
            failures.add(f"missing {name}{hint}")
            return None
        if len(paths) > 1:
            failures.add(f"shadow candidates for {name}: " + ", ".join(str(p.relative_to(self.root)) for p in paths))
        valid = [p for p in paths if p.name == name and (home is None or p.parent == home)]
        if not valid:
            failures.add(f"wrong case or directory: expected {name}{hint}, found {paths[0]}")
            return None
        return valid[0]

    def closure(self, entry, home=None, baseline=True, drivers=True):
        root = self.file(entry + ".lean", self.errors, home)
        if not root:
            return {}
        home = root.parent
        if drivers:
            for driver in DRIVERS:
                self.file(driver, self.errors, home, entry)
        seen, stack, native = {}, set(), {}

        def visit(n, caller):
            if n in stack:
                self.errors.add(f"import cycle: {caller} -> {n}")
                return
            if n in seen or n in BUILTINS:
                return
            p = self.file(n + ".lean", self.errors, home, caller)
            if not p:
                return
            if p not in self.cache:
                try:
                    self.cache[p] = parse_lean(p)
                except ValueError as e:
                    self.errors.add(f"{p}: {e}")
                    self.cache[p] = ([], [], 0)
            deps, forbidden, count = self.cache[p]
            if forbidden:
                self.errors.add(f"{entry} reaches restricted source tokens in {n}: {forbidden}")
            if count:
                native[n] = count
            seen[n] = deps
            stack.add(n)
            for dep in deps:
                visit(dep, n)
            stack.remove(n)

        visit(entry, entry)
        for a, b in [
            ("globalFD", "globalFDKernel"), ("compatDD", "compatDDPure"),
            ("compatRawTags", "compatJTags"), ("compatRawData", "compatDDData"),
            ("auditCoverage", "auditCoverageKernel"), ("auditCoverageFast", "auditCoverageKernel"),
        ]:
            if a in seen and b in seen:
                self.errors.add(f"incompatible imports in {entry}: {a} and {b}")
        allowed = NATIVE_BY_ROOT.get(entry, {})
        if native != allowed:
            for key in sorted(set(native) | set(allowed)):
                if native.get(key, 0) != allowed.get(key, 0):
                    self.errors.add(f"{entry}: {key} native_decide tokens {native.get(key, 0)}, expected {allowed.get(key, 0)}")
        if baseline and signature(seen) != EXPECTED[entry]:
            self.errors.add(f"release graph drift at {entry}: {signature(seen)} vs {EXPECTED[entry]}")
        return seen

    def provenance(self, families):
        issues, done = set(), set()

        def script(name, caller):
            if name in done:
                return
            done.add(name)
            p = self.file(name + ".py", issues, who=caller)
            if not p:
                return
            try:
                tree = ast.parse(p.read_text(encoding="utf-8-sig"))
            except (SyntaxError, ValueError) as exc:
                issues.add(f"cannot parse {p}: {exc}")
                return
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    modules = [x.name for x in node.names]
                elif isinstance(node, ast.ImportFrom) and node.module:
                    modules = [node.module]
                else:
                    continue
                for mod in modules:
                    top = mod.partition(".")[0]
                    if top in sys.stdlib_module_names or top == "__future__":
                        if self.index.get(top.casefold() + ".py"):
                            issues.add(f"possible standard library shadow: {top}.py")
                    else:
                        script(top, name + ".py")

        for family in families:
            code, data = FAMILIES[family]
            for f in data.split():
                self.file(f, issues, who=family)
            for name in code.split():
                script(name, family)
        return issues, done


def self_test():
    """Use tiny fixtures beside this script. Do not copy the project."""
    def require(ok, note):
        if not ok:
            raise RuntimeError("self-test failed: " + note)
    with tempfile.TemporaryDirectory(prefix="fixture-", dir=Path(__file__).resolve().parent) as tmp:
        p = Path(tmp)
        base = p / "src"
        base.mkdir()
        entry = base / "CirclesProof.lean"
        entry.write_text("import A\n", encoding="utf-8")
        a = base / "A.lean"
        a.write_text('import Std\n/- /- sorry -/ native_decide -/\n-- axiom\ndef note := "sorry"\n', encoding="utf-8")

        def check():
            q = Audit(p)
            g = q.closure("CirclesProof", baseline=False, drivers=False)
            return g, "\n".join(q.errors)

        g, report = check()
        require(not report and set(g) == {"A", "CirclesProof"}, "tiny clean graph")
        entry.write_text("import Missing\n", encoding="utf-8")
        require("missing Missing.lean" in check()[1], "missing import")
        entry.write_text("import A\n", encoding="utf-8")
        with tempfile.TemporaryDirectory(dir=p) as d:
            (Path(d) / "a.lean").write_text("import Std\n", encoding="utf-8")
            require("shadow" in check()[1], "case-folded shadow")
        with tempfile.TemporaryDirectory(dir=p) as d:
            (Path(d) / "A.olean").write_bytes(b"old")
            require("prebuilt" in check()[1], "stale object")
        with tempfile.TemporaryDirectory(dir=p) as d:
            (Path(d) / "A.lean").write_bytes(a.read_bytes())
            require("shadow" in check()[1], "same-name shadow")
        a.write_text("import Std\ntheorem bad : True := by native_decide\n", encoding="utf-8")
        require("native_decide" in check()[1], "kernel trust boundary")
        a.write_text("import CirclesProof\n", encoding="utf-8")
        require("cycle" in check()[1], "cycle")
        issues, _ = Audit(p).provenance(["compat", "search", "sources"])
        for wanted in ("compatJProof.lean", "TwoCentersFF.lean", "CirclesSync.jsonl"):
            require(any(wanted in x for x in issues), "missing input " + wanted)
    print("PASS miniature fixtures: clean, missing, shadow, stale object, native, cycle, hidden inputs")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("directory", type=Path, nargs="?")
    parser.add_argument("--profile", action="append", choices=list(PROFILES), help="repeatable, default all")
    parser.add_argument("--source-dir", type=Path, help="relative Lean-source directory within the release")
    parser.add_argument("--provenance", choices=["report", "off", "required"], default="report")
    parser.add_argument("--family", action="append", choices=list(FAMILIES), help="repeatable, default all")
    parser.add_argument("--list-inputs", action="store_true", help="list generator and table names to check")
    parser.add_argument("--flat", action="store_true", help="only inspect immediate regular files")
    parser.add_argument("--allow-objects", action="store_true", help="development workspace only")
    parser.add_argument("--no-drivers", action="store_true", help="audit a Lean-only source package")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        if not args.directory:
            return 0
    if not args.directory:
        parser.error("provide an extracted package directory")
    root = args.directory.absolute()
    if not root.is_dir() or is_link(root.lstat()):
        parser.error("expected a real, non-link directory")
    home = None
    if args.source_dir is not None:
        if args.source_dir.is_absolute() or ".." in args.source_dir.parts:
            parser.error("--source-dir must be a relative path inside the package")
        home = root / args.source_dir
    if root.name.casefold() in SKIP:
        parser.error("refusing a tool, cache or temporary root; pass the extracted package")
    q = Audit(root, flat=args.flat, allow_objects=args.allow_objects)
    entries = dict.fromkeys(k for profile in args.profile or ["all"] for k in PROFILES[profile])
    combined = set()
    for entry in entries:
        g = q.closure(entry, home=home, drivers=not args.no_drivers)
        combined.update(g)
        print(entry, len(g), "local modules;", signature(g)[1])
    print("Union", len(combined), "local Lean modules")
    if args.provenance != "off":
        issues, files = q.provenance(args.family or list(FAMILIES))
        if args.list_inputs:
            required = {n + ".py" for n in files}
            for family in args.family or list(FAMILIES):
                required.update(FAMILIES[family][1].split())
            for f in sorted(required):
                print("INPUT", f)
        print("Generator scripts requested", len(files), "provenance issues", len(issues))
        if args.provenance == "required":
            q.errors.update(issues)
        else:
            for msg in sorted(issues):
                print("PROVENANCE", msg)
    for msg in sorted(q.errors):
        print("ERROR", msg, file=sys.stderr)
    print("FAIL" if q.errors else "PASS", "static audit only. No Lean or generator was executed.")
    return int(bool(q.errors))


if __name__ == "__main__":
    sys.exit(main())

