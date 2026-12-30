# SPDX-License-Identifier: MIT
"""Resumable ordinary-kernel replay. Build with -j1, hashing each dependency.
The cache is never shipped. Use a new output directory for a clean replay.
For the independent final audit, see CirclesReplay.py --audit-existing.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from CirclesReplay import ROOT, modules, verify


def checksum(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default="lean")
    p.add_argument("--out", default=".kernel-build")
    p.add_argument("--plan", action="store_true")
    p.add_argument("--audit", action="store_true")
    p.add_argument("--gate", help="optional executable that waits for spare memory and CPU")
    p.add_argument("roots", nargs="*")
    args = p.parse_args()
    roots = args.roots or ["CirclesProof"]
    for name in roots:
        if not re.fullmatch(r"[a-zA-Z_]\w*", name):
            p.error("invalid local module: " + name)
    graph = list(dict.fromkeys(m for name in roots for m in modules(name)))
    files = {m: ROOT/(m+".lean") for m in graph}
    sources = {m: checksum(f) for m,f in files.items()}
    print(f"Replay plan {len(graph)} modules for {' '.join(roots)}", flush=True)
    if args.plan:
        for m in graph:
            print(m, sources[m])
        return
    out = Path(args.out).resolve()
    if out == ROOT:
        p.error("choose an output directory different from the source directory")
    out.mkdir(exist_ok=True, parents=True)
    manifest = out/"records.json"
    if not manifest.exists() and any(out.iterdir()):
        p.error("start with an empty output directory or a verified resumable build")
    if not manifest.exists():
        manifest.write_text("{}", encoding="utf8")
    records = json.loads(manifest.read_text(encoding="utf8"))
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        raise ValueError(version)
    print(version, flush=True)
    begin = time.monotonic()
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1")
    done, reused, fresh = {}, 0, 0
    for k,m in enumerate(graph,1):
        src = files[m].read_text(encoding="utf-8-sig")
        deps = [d for d in re.findall(r"(?m)^import\s+(\w+)\s*$",src)
                if d not in {"Lean","Std","Init"}]
        payload = [version, m, sources[m], [done[d] for d in deps]]
        key = hashlib.sha256(json.dumps(payload).encode()).hexdigest()
        target = out/(m+".olean")
        log = out/(m+".log")
        rec = records.get(m,{})
        if (rec.get("key") == key and target.is_file() and log.is_file()
                and rec.get("object") == checksum(target) and rec.get("log") == checksum(log)):
            verify(log.read_text(encoding="utf8"),set(),short=True)
            done[m] = key
            reused += 1
            continue
        if args.gate:
            subprocess.run([args.gate], check=True)
        if checksum(files[m]) != sources[m]:
            raise RuntimeError("changed before check: "+m)
        start = time.monotonic()
        print(f"[{k}/{len(graph)}] {m} {sources[m]}",flush=True)
        proc = subprocess.run([args.lean, "-j1", "-o", str(target), m+".lean"],
            cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log.write_bytes(proc.stdout)
        if proc.returncode:
            print(proc.stdout.decode("utf8","replace")[-4800:],flush=True)
            proc.check_returncode()
        verify(proc.stdout.decode("utf8"),set(),short=True)
        if checksum(files[m]) != sources[m]:
            raise RuntimeError("changed while checking: "+m)
        dt = round(time.monotonic()-start,2)
        records[m] = dict(source=sources[m], object=checksum(target), log=checksum(log),
                          key=key, seconds=dt)
        done[m]=key
        pending = out/"records.next"
        pending.write_text(json.dumps(records, indent=1, sort_keys=True), encoding="utf8")
        pending.replace(manifest)
        fresh += 1
        print(f"  {dt} s",flush=True)
    if any(checksum(f)!=sources[m] for m,f in files.items()):
        raise RuntimeError("affected by a concurrent edit. Rerun this command.")
    print("Passed",fresh,"fresh,",reused,"previously checked,",
          round(time.monotonic()-begin,1),"s",flush=True)
    if args.audit:
        cmd=[sys.executable, "-B","CirclesReplay.py","--lean",args.lean,
             "--audit-existing",str(out),"--trust-scan"]
        for name in roots:
            cmd.extend(["--target",name])
        if "CirclesProof" in graph:
            for t in ("pair53","upper","space","answer","residual"):
                cmd.extend(["--check","Circles.Proof."+t])
        subprocess.run(cmd,cwd=ROOT,check=True)


if __name__=="__main__":
    main()
