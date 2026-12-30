# SPDX-License-Identifier: MIT
"""Small negative controls for independent19. All mutations are in memory."""
import argparse
import json
from collections import Counter
from pathlib import Path

from independent19 import (Signs, V, check, affine_masks, reorient, samples, inputs,
                           replay, verify_transport, unique)


def reject(label, want, test):
    try:
        test()
    except ValueError as e:
        check(want in str(e), ("unexpected rejection", label, str(e)))
        print("Rejected", label)
        return
    raise ValueError("accepted mutation " + label)


def test(directory, certificate):
    charts, lines = inputs(directory)
    first = charts.splitlines()[0]
    original = json.loads(first)
    line = lines.decode("ascii").splitlines()[237]
    triples = {tuple(int(x, 16) for x in word) for word in line.split()}
    sig = samples(original, triples)[0]
    table = reorient(sig, affine_masks(sig)[0])
    graph = Signs(table)
    identity = tuple(V)
    cert = json.loads(certificate.read_bytes(), object_pairs_hook=unique)
    good = cert["0.0.0"]

    def run(x):
        replay(x, graph, triples, original, Counter(), [identity])

    run(good)
    reject("unsolved leaf", "unfinished node", lambda: run({"case": []}))
    reject("rank before any choice", "rank 9", lambda: run({"rank": 9}))
    reject("missing dual coverage", "non-strict dual", lambda: run([]))
    reject("reversed weight", "bad dual term", lambda: run([[1, -1, 1]]))
    reject("inflated point allowance", "unsupported cap", lambda: run([[1, 1, 20]]))
    reject("inactive index", "inactive split",
           lambda: run({"i": graph.size, "yes": good, "no": good}))
    j = next(i for i in range(1, graph.size) if not graph.incompatible(0,i))
    reject("spurious clique", "unproved clique edge",
           lambda: run([[1 | (1 << j), 1, 1]]))
    reject("incorrect permutation", "triple signs", lambda:
           verify_transport(table, table, (1,0) + identity[2:]))
    reject("repeated key", "duplicate JSON key",
           lambda: json.loads('{"i":1,"i":2}', object_pairs_hook=unique))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    test(args.directory, args.certificate)
