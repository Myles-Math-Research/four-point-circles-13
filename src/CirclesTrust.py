# SPDX-License-Identifier: MIT
"""Scan imported local Lean objects, independently of #print commands.
Use the fresh-source replay to check consistency between sources and objects.
"""
import argparse
import os
import re
import subprocess
import time

from CirclesReplay import ROOT, SAFE, NATIVE, TABLE_NATIVE, FAST_NATIVE, modules, AUTO

# The automatically generated implementation of an inductive type's
# constructor index is unsafe even for a two-constructor enum. Check each
# allowed name, source module, parent inductive, body dependencies, and
# the absence of any direct references by the safe environment.
TAG_HELPERS = {
    ("searchCases", "Circles.Space.Retained.Model.ctorIdx._impl"),
    ("audit", "Audit.Step.ctorIdx._impl"),
    ("auditScreen", "Audit.Screen.Proof.ctorIdx._impl"),
}
SCAN = r"""open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd
  let env ← getEnv
  let mut external : Std.HashSet Name := {}
  for mod in env.header.moduleNames do
    if mod.getRoot == `Init || mod.getRoot == `Lean || mod.getRoot == `Std then continue
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let info := env.header.moduleData[idx.toNat]!
    let mut proofs := 0
    let mut axioms := 0
    let mut unsafeDefs := 0
    let mut placeholders := 0
    let mut unsafeUses := 0
    let mut opaqueCount := 0
    for ci in info.constants do
      let body := ci.value? true
      if let .thmInfo _ := ci then
        proofs := proofs + 1
        unless body.isSome do throwError "missing proof body {ci.name}"
      if let .axiomInfo _ := ci then
        IO.println s!"AXIOM {mod} {ci.name}"
        axioms := axioms + 1
      if let .opaqueInfo _ := ci then opaqueCount := opaqueCount + 1
      if ci.isUnsafe then
        let parent := ci.name.getPrefix.getPrefix
        let some (.inductInfo _) := env.find? parent | throwError "unexpected unsafe declaration {ci.name}"
        let some val := body | throwError "missing body {ci.name}"
        unless ci.name == parent ++ `ctorIdx._impl &&
            val.getUsedConstants == #[parent, `getObjTagNat] do
          throwError "unexpected unsafe dependencies {ci.name}"
        unsafeDefs := unsafeDefs + 1
        IO.println s!"UNSAFE {mod} {ci.name}"
      if ci.type.hasSorry || body.any Expr.hasSorry then
        placeholders := placeholders + 1
        IO.println s!"PLACEHOLDER {mod} {ci.name}"
      if !ci.isUnsafe then
        let deps := ci.type.getUsedConstants ++ ((body.map Expr.getUsedConstants).getD #[])
        for dep in deps do
          let some idx := env.getModuleIdxFor? dep | throwError "missing dependency {dep}"
          let owner := env.header.moduleNames[idx.toNat]!.getRoot
          if owner == `Lean || owner == `Std || owner == `Init then
            external := external.insert dep
          if (env.find? dep).any ConstantInfo.isUnsafe then
            unsafeUses := unsafeUses + 1
            IO.println s!"UNSAFE_REF {mod} {ci.name} {dep}"
    IO.println s!"MODULE {mod} {info.constants.size} {proofs} {axioms} {unsafeDefs} {placeholders} {unsafeUses} {opaqueCount}"
  let mut builtins : Std.HashSet Name := {}
  for n in external do
    for a in ← collectAxioms n do
      builtins := builtins.insert a
  IO.println s!"CORE {external.size} {builtins.size} {String.intercalate "," (builtins.toList.map Name.toString)}"
"""

def main():
    ag = argparse.ArgumentParser()
    ag.add_argument("--lean", default="lean")
    ag.add_argument("--target", action="append", default=[])
    ag.add_argument("--check", action="append", default=[])
    ag.add_argument("--native-table", action="store_true")
    ag.add_argument("--fast-classification", action="store_true")
    ag.add_argument("--with-cover", action="store_true")
    ag.add_argument("--audit-existing", default=os.environ.get("LEAN_PATH","."))
    cfg = ag.parse_args()
    roots = cfg.target or ["CirclesKernel"]
    for name in roots:
        if not re.fullmatch(r"[A-Za-z_]\w*", name):
            ag.error("expected a local module name: " + name)
    active = set(m for root in roots for m in modules(root))
    checks = sorted(set(t for m in active for t in AUTO.get(m, [])) | set(cfg.check))
    if not checks:
        ag.error("unconfigured target: specify --check DECL")
    allowed = SAFE.copy()
    if cfg.native_table:
        allowed |= TABLE_NATIVE
    if cfg.fast_classification:
        allowed |= FAST_NATIVE
    if cfg.with_cover:
        allowed |= NATIVE
    script = "import Lean\n" + "".join("import " + m + "\n" for m in roots) + SCAN
    for thm in checks:
        if not re.fullmatch(r"[\w.']+", thm):
            ag.error("expected a declaration name: " + thm)
        script += '  unless env.contains `' + thm + ' do throwError "declaration missing"\n'
        script += "  let found ← collectAxioms `" + thm + "\n"
        script += '  IO.println s!"USES ' + thm + ' {found.size} {String.intercalate \",\" (found.toList.map Name.toString)}"\n'
    begin = time.monotonic()
    print("Object scan", *roots, flush=True)
    print(subprocess.check_output([cfg.lean, "--version"], text=True).strip(), flush=True)
    cp = subprocess.run([cfg.lean, "-j1", "--stdin"], cwd=ROOT,
        env={**os.environ, "LEAN_PATH":cfg.audit_existing, "LEAN_NUM_THREADS":"1"},
        encoding="utf-8", input=script, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(cp.stdout, end="", flush=True)
    cp.check_returncode()
    records = {}
    deps = {}
    axioms = set()
    helpers = set()
    core = None
    for line in cp.stdout.splitlines():
        if line.startswith("MODULE "):
            _, name, *n = line.split()
            records[name] = tuple(map(int,n))
        elif line.startswith("AXIOM "):
            axioms.add(line.split(" ",2)[2])
        elif line.startswith("CORE "):
            _, n, a, *items = line.split(" ",3)
            core = set(items[0].split(",")) if int(a) else set()
            if len(core)!=int(a):
                raise RuntimeError("incomplete external list")
        elif line.startswith("UNSAFE "):
            _, mod, name = line.split()
            helpers.add((mod, name))
        elif line.startswith("USES "):
            _, thm, n, *items = line.split(" ",3)
            used = set(items[0].split(",")) if int(n) else set()
            if len(used) != int(n):
                raise RuntimeError(("incomplete list",thm))
            deps[thm] = used
    if set(records) != active:
        raise RuntimeError(("module graph mismatch",sorted(set(records)^active)))
    if set(deps) != set(checks):
        raise RuntimeError(("missing checks",sorted(set(checks)^set(deps))))
    totals = tuple(map(sum,zip(*records.values())))
    if len(totals) != 7:
        raise RuntimeError("bad scanner output")
    constants, proofs, n_ax, unsafe, placeholders, refs, opaque = totals
    if core is None or core-SAFE:
        raise RuntimeError(("missing or untrusted external dependencies", core))
    used = set().union(*deps.values())
    extra = (used | axioms) - allowed
    print("SUMMARY", len(active), "modules,", constants, "constants,", proofs,
          "theorem declarations,", n_ax, "local axioms,", unsafe, "unsafe definitions,",
          placeholders, "placeholders,", refs, "references to unsafe constants,", opaque,
          "opaque declarations,", len(checks), "endpoint audits", flush=True)
    print("Checked generated constructor helpers", *sorted(helpers), flush=True)
    if helpers - TAG_HELPERS or len(helpers) != unsafe:
        raise RuntimeError(("unexpected unsafe definitions", sorted(helpers)))
    if extra or placeholders or refs or opaque or len(axioms)!=n_ax:
        raise RuntimeError(("unexpected trust",sorted(extra),unsafe,placeholders,refs,opaque))
    print("PASS object scan. Additional axioms across named checks",len(used-SAFE),
          "in",round(time.monotonic()-begin,3),"seconds.",flush=True)

if __name__ == "__main__":
    main()
