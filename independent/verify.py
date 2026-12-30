# SPDX-License-Identifier: MIT
"""Replay the circle proof using Python's standard library and optional independent checks."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
PAPER = ROOT.parent / "manuscript" / "paper.tex"
ENV = dict(os.environ, OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
           OMP_NUM_THREADS="1", LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")


def run(*args, cwd=ROOT):
    start = time.monotonic()
    print("\n+", " ".join(map(str, args)), flush=True)
    subprocess.run(args, cwd=cwd, env=ENV, check=True)
    print("Passed in %.1f s" % (time.monotonic()-start), flush=True)


def py(script, *args, cwd=ROOT):
    run(sys.executable, "-B", "-u", script, *args, cwd=cwd)


def sage(sage_bin):
    inputs = ["compat_full.py", "compat_match.py", "compat_planes.py", "compat_pencil.py",
              "classify18.txt", "classify19.txt", "audit18_exact.jsonl", "audit19_exact.jsonl"]
    with TemporaryDirectory(dir=ROOT, prefix=".glue-") as name:
        temp = Path(name)
        for src in inputs:
            shutil.copyfile(ROOT / src, temp / src)
        run(sage_bin, "-python", "-B", "-u", "compat_full.py", "--fresh", cwd=temp)
        py(ROOT / "compat_masks.py", "--output", "compatReplay.lean", cwd=temp)
        if (temp / "compatReplay.lean").read_text(encoding="utf8") != (ROOT / "compatLedger.lean").read_text(encoding="utf8"):
            raise ValueError("Different mask ledger")
        for file in ["sources_pair51.py", "sources_pair51.lean"]:
            shutil.copyfile(ROOT / file, temp / file)
        py("sources_pair51.py", cwd=temp)


def main():
    if not __debug__ or sys.flags.optimize:
        sys.exit("Assertions are required. Omit -O, -OO and PYTHONOPTIMIZE.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stages", nargs="*", help="quick, main, complex, signs, sympy, sage or lean")
    p.add_argument("--lean-bin", default="lean")
    p.add_argument("--sage-bin", default="sage")
    args = p.parse_args()
    stages = set(args.stages or ["main"])
    if diff := stages - {"quick","main","complex","signs","sympy","sage","lean"}:
        p.error("unknown stage " + ", ".join(sorted(diff)))
    start = time.monotonic()
    print(sys.version, flush=True)
    if "quick" in stages or "main" in stages:
        py("exact-census.py")
        py("sources_tables.py", PAPER)
        py("audit_replay.py", "--negative")
        py("quadric_filter.py")
    if "main" in stages:
        py("classify_verify.py")
        py("audit_replay.py")
        py("recheck_pairs.py")
    if "complex" in stages:
        py("exactTestPairs.py")
    if "signs" in stages:
        py("global_verify.py", "--regression", "--control", "--lean-replay",
           "--lean-bin", args.lean_bin)
    if "sympy" in stages:
        for s in ["audit_pairs.py", "sources_quadric_audit.py", "sources_pair51.py"]:
            py(s)
    if "sage" in stages:
        sage(args.sage_bin)
    if "lean" in stages:
        py("CirclesReplay.py", "--lean", args.lean_bin, "--target", "CirclesProofFast",
           "--check", "Circles.Fast.answer", "--check", "Circles.Fast.pair53",
           "--native-table", "--fast-classification")
    print("PASS", sorted(stages), "%.1f s" % (time.monotonic()-start), flush=True)


if __name__ == "__main__":
    main()

