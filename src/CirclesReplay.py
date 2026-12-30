# SPDX-License-Identifier: MIT
"""Clean Lean 4.36.0 replay. Uses only the Python standard library."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
SAFE = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = {"Classify.Twenty.checks" + k + "._native.native_decide.ax_1_1" for k in "AB"}
TARGETS = ["Circles.Main.solution_of_pair", "Circles.Main.interval65",
           "Circles.Main.interval61_of_cover", "Circles.General.paired_of_56",
           "Circles.General.Paired.same_pencil", "Circles.Ellipse.Audit.accepted"]
KERNEL_TARGETS = [
    "Classify.Twenty.Kernel.covers20", "Circles.Kernel.interval61",
    "Circles.Kernel.upper61", "Circles.Kernel.solution_of_coverage",
    "Circles.Ratios.valid_pivots", "Circles.Space.normalized_pair",
    "Circles.Masks.listed_bound", "Circles.Masks.plane_bound",
    "Circles.Ledger.pair_bound", "Circles.Ledger.of_model",
]
SINGLE_MASK = """import CirclesKernel
open Circles Circles.Main Lean.Grind Circles.Ellipse
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]
example (hc : Complete K) (h : ∃ (Q : Space.Idx → Space.Vec K) (i j : Space.Idx),
    Space.NormalizedPair Q i j ∧ Ledger.Hit Q i j) : Solution K 55 :=
  Circles.Kernel.solution_of_coverage hc h
"""
CONTROL = """import Circles
open Circles Circles.Main Lean.Grind Circles.Ellipse
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]
example (hc : Complete K) (cover : _root_.Orchard.Covers20) : Solution K 55 :=
  interval61_of_cover hc cover
"""
def modules(name="Circles"):
    """The local module graph for this package uses simple one-name imports."""
    seen = set()
    def visit(q):
        if q in seen or q in {"Lean", "Std", "Init"}:
            return
        src = ROOT / (q + ".lean")
        contents = src.read_text(encoding="utf-8-sig")
        seen.add(q)
        for dep in re.findall(r"(?m)^import\s+(\w+)\s*$", contents):
            yield from visit(dep)
        yield q
    yield from visit(name)

TABLE_DECLS = {
    "Circles.P5.tag_replay",
    "Circles.Space.Retained.id_replay",
    "Circles.Space.Retained.DD.replay",
    "Circles.Space.Retained.Discrete.replay",
    "Circles.Space.Retained.FD.exhaustive",
    "Circles.Space.Buckets.verified5",
    "Circles.Space.Buckets.verifiedFree",
    "Circles.TwoCenters.reduced_table",
}
TABLE_NATIVE = {n + "._native.native_decide.ax_1_1" for n in TABLE_DECLS}
CLASS_NATIVE = {
    f"Classify.Pack.done{n}_{i}._native.native_decide.ax_1"
    for n, size in [(18, 88), (19, 7)] for i in range(size)
} | {f"Classify.Keys.valid{n}._native.native_decide.ax_1" for n in (18, 19)}
FAST_NATIVE = CLASS_NATIVE | {
    f"Audit.Screen.part{n}_{128*i}._native.native_decide.ax_1_1"
    for n, size in [(18, 77), (19, 4)] for i in range(size)
}
AUTO = {
    "Circles": TARGETS,
    "CirclesKernel": KERNEL_TARGETS,
    "CirclesBound": ["Circles.Bound.solution_iff","Circles.Bound.unique",
                     "Circles.Bound.upper","Circles.Bound.interval","Circles.Bound.of_pair"],
    "CirclesNative": ["Circles.WithCover.interval61","Circles.WithCover.reduction"],
    "CirclesReduction": ["Circles.Reduction.solution","Circles.Reduction.compatible"],
    "CirclesTwins": ["Circles.Space.Retained.Twins.Pairing.forced",
                     "Circles.Space.Retained.Twins.Pairing.reverse"],
    "CirclesJAgree": ["Circles.Space.Retained.Twins.Pairing.agree_of_ids"],
    "CirclesBranches": ["Circles.Space.Retained.solution_of_branches"],
    "CirclesTableAudit": ["Circles.Space.Retained.MatchRow.same_sigma"],
    "CirclesRemaining": ["Circles.Space.Retained.Sync.inclusion",
                         "Circles.Space.Retained.Sync.enumeration_size",
                         "Circles.Space.Retained.Sync.removed_size",
                         "Circles.Space.Retained.Sync.finish"],
    "CirclesCombined": ["Circles.Space.Retained.combined"],
    "CirclesSpace": ["Circles.Space.valence_le", "Circles.Space.spatial_upper",
                     "Circles.Space.spatial_max"],
    "CirclesProofFast": ["Circles.Fast.answer"],
    "CirclesProof": ["Circles.Proof.residual", "Circles.Proof.pair53", "Circles.Proof.upper",
                     "Circles.Proof.answer", "Circles.Proof.space"],
    "TwoCentersKernel": ["Circles.TwoCenters.Kernel.remainder"],
    "exactReduced": ["Circles.TwoCenters.Kernel.reduced_table"],
    "sourcesModKernel": ["Circles.Space.Coarse.verifiedKernel"],
    "searchPackProof": ["Circles.Space.Buckets.Pack.verifiedFreeKernel"],
    "compatDDPure": ["Circles.Space.Retained.KDD.branch"],
    "globalFDKernel": ["Circles.Space.Retained.FD.coverage"],
    "TwoCentersComplete": ["Circles.TwoCenters.tail53"],
    "compatDD": ["Circles.Space.Retained.DD.branch"],
    "globalFD": ["Circles.Space.Retained.FD.coverage"],
    "exactFF": ["Circles.FreeFree.complete"],
    "auditCoverage": ["Audit.Screen.coverage"],
    "auditCoverageFast": ["Audit.Screen.coverage"],
    "auditCoverageKernel": ["Audit.Screen.coverage"],
    "TwoCentersGlue": ["Circles.TwoCenters.original_replay"],
    "TwoCentersNative": ["Circles.TwoCenters.reduced_table"],
    "sourcesFixedNative": ["Circles.Space.Buckets.verified5"],
    "searchFreeNative": ["Circles.Space.Buckets.verifiedFree"],
}

def output_axioms(output):
    for thm, names in re.findall(r"'([^'\n]+)' depends on axioms: \[([^]]*)\]", output):
        yield thm, {x.strip() for x in names.split(",") if x.strip()}
    for thm in re.findall(r"'([^'\n]+)' does not depend on any axioms", output):
        yield thm, set()

def sha(name):
    return hashlib.sha256((ROOT / (name + ".lean")).read_bytes()).hexdigest()

def verify(output, allowed, *, short):
    """Shortened printing can occur within a namespace in a module body.
    Explicit final audits below require the fully-qualified names."""
    if re.search(r"\bsorry(Ax)?\b", output):
        raise RuntimeError("proof placeholder")
    checked = {}
    for thm, ax in output_axioms(output):
        extra = ax - SAFE - allowed
        if short:
            extra = {a for a in extra if not ("._native.native_decide." in a and
                     any(full.endswith("." + a) for full in allowed))}
        if extra:
            raise RuntimeError(("unexpected proof dependencies", thm, sorted(extra)))
        checked[thm] = ax
    return checked

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default="lean")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--kernel", action="store_true",
                       help="kernel-only classification, mask ledger and conditional 55 bound")
    group.add_argument("--with-cover", action="store_true",
                       help="include the two explicit native certificate checks for the 61 bound")
    group.add_argument("--target", action="append", default=[], metavar="MODULE",
                       help="repeat to check a joint import graph")
    parser.add_argument("--check", action="append", default=[], metavar="DECL",
                        help="repeat to require explicit axiom audits in the joint environment")
    parser.add_argument("--native-table", action="store_true",
                        help="permit only the listed native evaluations in the projection tables")
    parser.add_argument("--fast-classification", action="store_true",
                        help="also permit the separate 178 native classification checks")
    parser.add_argument("--plan", action="store_true", help="print the source inventory without building")
    parser.add_argument("--trust-scan", action="store_true",
                        help="also scan every locally compiled declaration using CirclesTrust.py")
    parser.add_argument("--audit-existing", metavar="LEAN_PATH",
                        help="audit prebuilt objects only. Does not check freshness or rebuild")
    opts = parser.parse_args()
    roots = opts.target or ["CirclesNative" if opts.with_cover else
                            "CirclesKernel" if opts.kernel else "Circles"]
    for root in roots:
        if not re.fullmatch(r"[A-Za-z_]\w*", root):
            parser.error("expected a local module name: " + root)
    graph = list(dict.fromkeys(m for root in roots for m in modules(root)))
    if len({"auditCoverage", "auditCoverageFast", "auditCoverageKernel"} & set(graph)) > 1:
        parser.error("alternative coverage modules must be checked separately")
    if {"globalFD","globalFDKernel"} <= set(graph):
        parser.error("alternative mixed direction modules must be checked separately")
    targets = list(dict.fromkeys([t for m in graph for t in AUTO.get(m, [])] + opts.check))
    if not targets and not opts.plan:
        parser.error("this module has no configured audit endpoint; use --check")
    for thm in targets:
        if not re.fullmatch(r"[\w.']+", thm):
            parser.error("expected a declaration name: " + thm)
    allowed = set()
    if opts.with_cover:
        allowed |= NATIVE
    if opts.native_table:
        allowed |= TABLE_NATIVE
    if opts.fast_classification:
        allowed |= FAST_NATIVE
    digests = {m: sha(m) for m in graph}
    print("Joint imports", *roots, flush=True)
    print("Explicit checks", *targets, flush=True)
    print("Inventory", len(graph), "modules,", len(allowed), "permitted native names", flush=True)
    if opts.plan:
        for m, digest in digests.items():
            print(m, digest)
        return
    begin = time.monotonic()
    version = subprocess.check_output([opts.lean, "--version"], text=True)
    if "version 4.36.0," not in version:
        raise ValueError(version)
    print(version.strip(), flush=True)
    seen = set()
    with tempfile.TemporaryDirectory(dir=ROOT, prefix=".circles-replay-") as out:
        tmp = Path(out)
        path = opts.audit_existing or out
        def run(argv, source=None):
            proc = subprocess.run([opts.lean, "-j1", *argv], cwd=ROOT,
                env={**os.environ, "LEAN_PATH":path, "LEAN_NUM_THREADS":"1"},
                encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, input=source)
            print(proc.stdout, end="", flush=True)
            return proc
        if opts.audit_existing:
            print("Existing objects only. Source consistency NOT verified.", flush=True)
        else:
            for name in graph:
                print(name, digests[name], flush=True)
                proc = run(["-o", str(tmp / (name + ".olean")), name + ".lean"])
                proc.check_returncode()
                seen.update(verify(proc.stdout, allowed, short=True))
        print("Full-name endpoint checks", flush=True)
        source = "\n".join(["import " + m for m in roots] +
                           ["set_option pp.fullNames true"] +
                           ["#print axioms " + t for t in targets]) + "\n"
        joint = run(["--stdin"], source)
        joint.check_returncode()
        report = verify(joint.stdout, allowed, short=False)
        seen.update(report)
        if missing := set(targets) - set(report):
            raise RuntimeError(("missing axiom audit", missing))
        actual = set().union(*report.values()) - SAFE
        print("Actual additional axioms", len(actual), *sorted(actual), flush=True)
        controls = 0
        if "Circles" in graph:
            print("Negative control. The following type mismatch is required.", flush=True)
            bad = run(["--stdin"], CONTROL)
            if (bad.returncode != 1 or "type mismatch" not in bad.stdout.lower()
                    or "Solution K 55" not in bad.stdout):
                raise RuntimeError("negative control did not reject the weakened claim")
            good = run(["--stdin"], CONTROL.replace("Solution K 55",
                       "Ellipse.Audit.Statement K 55 ∧ AtMost K 61"))
            good.check_returncode()
            controls += 1
        if "CirclesKernel" in graph:
            print("Negative control. A single hit cannot replace universal coverage.", flush=True)
            rejected = run(["--stdin"], SINGLE_MASK)
            if (rejected.returncode != 1 or "type mismatch" not in rejected.stdout.lower()
                    or "Ledger.Coverage K" not in rejected.stdout):
                raise RuntimeError("one-hit control did not reject the weakened hypothesis")
            strong = re.sub(r"\(h : ∃.*?j\) :", "(h : Ledger.Coverage K) :",
                            SINGLE_MASK, count=1, flags=re.S)
            if strong == SINGLE_MASK:
                raise RuntimeError("positive control failed to expand")
            run(["--stdin"], strong).check_returncode()
            controls += 1
        for endpoint, thm in [("CirclesProofFast", "Circles.Fast.answer"),
                              ("CirclesProof", "Circles.Proof.answer")]:
            if endpoint not in graph:
                continue
            exact = ("import " + endpoint + "\n" +
                     "open Lean.Grind Circles Circles.Ellipse\n" +
                     "variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]\n" +
                     "  [Std.LawfulOrderLT K] [OrderedRing K] [IsCharP K 0]\n" +
                     "example (hc : Complete K) : Main.Solution K 55 := " + thm + " hc\n")
            run(["--stdin"], exact).check_returncode()
            print("Negative control. A claim of 54 must not type-check.", flush=True)
            bad = run(["--stdin"], exact.replace("Solution K 55", "Solution K 54"))
            if (bad.returncode != 1 or "type mismatch" not in bad.stdout.lower()
                    or "Solution K 54" not in bad.stdout or "Solution K 55" not in bad.stdout):
                raise RuntimeError("final exact-value control failed")
            controls += 1
        if opts.trust_scan:
            scanner = [sys.executable, "-B", str(ROOT / "CirclesTrust.py"),
                       "--lean", opts.lean, "--audit-existing", path]
            for root in roots:
                scanner.extend(["--target", root])
            for thm in opts.check:
                scanner.extend(["--check", thm])
            if opts.with_cover:
                scanner.append("--with-cover")
            if opts.native_table:
                scanner.append("--native-table")
            if opts.fast_classification:
                scanner.append("--fast-classification")
            subprocess.run(scanner, cwd=ROOT, check=True)
        for name, digest in digests.items():
            if sha(name) != digest:
                raise RuntimeError(("source changed during replay", name))
        print("Generated bytes", sum(p.stat().st_size for p in tmp.iterdir() if p.is_file()))
    if tmp.exists():
        raise RuntimeError("temporary output directory remains")
    print("PASS", "object audit only" if opts.audit_existing else "clean rebuild",
          len(digests), "graph modules,", len(seen), "axiom audits,", controls, "control pairs,",
          round(time.monotonic()-begin,3), "seconds. Removed temporary output.", flush=True)

if __name__ == "__main__":
    main()
