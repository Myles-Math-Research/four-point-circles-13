"""Offline integrity and proof-tree checks for the 82-file snapshot."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

BASE = Path(__file__).resolve().parent
FILES = BASE / "files"
PROBLEM = "maximum-four-point-circles-in-the-plane"
INDEX_SHA256 = "af53ad4d4e46e9bb33d0804e4feb27835ead645e0bbd5c460abc5ffe6a04fbbc"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def namespace(name, statement=False):
    return ("OMA.S_" if statement else "OMA.R_") + re.sub(r"[.-]", "_", name)


def verify(show_pending=False):
    raw = (BASE / "index.json").read_bytes()
    check(digest(raw) == INDEX_SHA256, "index.json differs from the frozen index")
    index = json.loads(raw)
    check(index["problem"] == PROBLEM and index["lean"] == "4.33.1", "wrong snapshot")
    nodes = {x["path"]: x for x in index["files"]}
    check(len(nodes) == len(index["files"]) == 82, "there must be 82 distinct paths")
    paths = list(FILES.rglob("*"))
    check(not FILES.is_symlink() and not any(p.is_symlink() for p in paths), "unexpected symlink")
    actual = {p.relative_to(FILES).as_posix() for p in paths if p.is_file()}
    check(set(nodes) == actual, "unexpected or missing files: " + str(sorted(actual ^ set(nodes))))
    seen, pending = set(), []
    depths, states = Counter(), Counter()

    def visit(folder, stem, ancestry=(), target="", required_import=""):
        name = f"{folder}/{stem}.lean"
        check(name in nodes and name not in seen, "missing or repeated child " + name)
        seen.add(name)
        entry = nodes[name]
        depth = len(ancestry)
        depths[depth] += 1
        check(entry["parent"] == (ancestry[-1] if ancestry else None), "wrong parent " + name)
        check(entry["group"] == ("public" if depth < 3 else "continuation"), "wrong group " + name)
        data = (FILES / name).read_bytes()
        check(len(data) == entry["bytes"] and digest(data) == entry["sha256"], "changed file " + name)
        chain = "".join(nodes[n]["sha256"] + "  " + n + "\n" for n in ancestry + (name,))
        check(digest(chain.encode()) == entry["lineage_sha256"], "wrong ancestors " + name)
        state = entry["local_snapshot"]
        states[state] += 1
        if state == "unconfirmed":
            check(folder == "proofs", "unexpected unconfirmed node " + name)
            pending.append(name)
        text = data.decode("utf-8")
        lines = text.splitlines()
        own_imports = [x for x in lines if x.startswith("import OMA")]
        declarations = [x for x in lines if x.startswith(("theorem main :", "theorem OMA.solution :"))]
        check(len(declarations) == 1, "ambiguous principal declaration " + name)
        decl = declarations[0]
        if folder == "statements":
            ns = namespace(stem, True)
            check(not own_imports and state == "template", "statement metadata")
            check(decl == "theorem main : IsGreatest {m : ℕ | Attainable m} 55 := by", "statement target")
            check(lines.count("  sorry") == 1, "expected the statement placeholder")
        else:
            ns = namespace(stem)
            check(own_imports == [required_import] and lines[0] == required_import, "wrong import " + name)
            check(not re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", text), "unexpected marker " + name)
        if folder == "proofs":
            check(decl.split(":=", 1)[0].strip() == "theorem OMA.solution : " + target, "wrong leaf " + name)
            return
        check("namespace " + ns in lines and "end " + ns in lines, "wrong namespace " + name)
        next_chain = ancestry + (name,)
        if folder == "statements":
            visit("reductions", stem + ".R1", next_chain, "type_of% @" + ns + ".main",
                  "import OMAStatements." + ns[4:])
            return
        labels = re.findall(r"^def (H[1-9]) : Prop :=", text, re.M)
        check(2 <= len(labels) <= 4 and labels == ["H1", "H2", "H3", "H4"][:len(labels)],
              "unexpected hypothesis list " + name)
        expected = "theorem main : " + " → ".join(labels + [target]) + " := by"
        check(decl == expected, "wrong reduction theorem " + name)
        for label in labels:
            stem2 = stem + "." + label
            sub = "reductions/" + stem2 + ".R1.lean"
            leaf = "proofs/" + stem2 + ".lean"
            check((sub in nodes) != (leaf in nodes), "expected exactly one child of " + stem2)
            args = (next_chain, ns + "." + label, "import OMAReductions." + ns[4:])
            if sub in nodes:
                visit("reductions", stem2 + ".R1", *args)
            else:
                visit("proofs", stem2, *args)

    visit("statements", PROBLEM)
    check(seen == set(nodes), "disconnected entries")
    check(depths == {0: 1, 1: 1, 2: 4, 3: 16, 4: 60}, "wrong depths")
    check(states == {"template": 1, "recorded": 65, "unconfirmed": 16}, "wrong snapshot counts")
    count = sum(x["bytes"] for x in nodes.values())
    check(count == 31_828_164, "wrong total size")
    print(f"OK: 82 sources, {count:,} bytes, 81 edges. All SHA-256 and ancestry checks passed.")
    print("Public subset: 6. Continuation: 76. Local snapshot: 1 template, 65 recorded, 16 unconfirmed.")
    print("Static verification only. Lean was not run.")
    if show_pending:
        for name in sorted(pending):
            print(name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pending", action="store_true", help="list leaves lacking a local verdict in this snapshot")
    try:
        verify(parser.parse_args().pending)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        sys.exit("Verification failed: " + str(exc))
