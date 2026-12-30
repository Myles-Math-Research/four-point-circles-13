# SPDX-License-Identifier: MIT
"""Independent exact replay of the degree-19 exclusion, using standard Python.

Inputs are the three projective charts, their triple lists and bound19.json.
This replay checks the necessary affine signatures, incompatibilities and
integer bounds. See README.md for the reduction and its geometric hypotheses.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cmp_to_key
from hashlib import sha256
from itertools import combinations
import json
from math import comb, factorial
from pathlib import Path
import re
from zipfile import ZipFile

V = range(12)
T = tuple(combinations(V, 3))
Q = tuple(combinations(V, 4))
MODELS = [238, 488, 491]
BREAKS = {488: (-2, -1, 0), 491: (-2, -1, Fraction(-1, 2), 0, 1)}
CHARTS = "fd671a337841ed0e0ea85c90b7b825131b449c5ba829c91080f15865a9afa5f2"


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def evaluate(expr, t):
    """Parse the integral monomials in these three charts."""
    value = 0
    text = expr.replace(" ", "")
    while text:
        term = re.match(r"([+-]?)(?:(?:(\d+)\*)?t(?:\*\*([1-4]))?|(\d+))", text)
        check(term, expr)
        sign, coeff, exp, const = term.groups()
        v = int(const) if const else int(coeff or "1") * t ** int(exp or "1")
        value += -v if sign == "-" else v
        text = text[term.end():]
    return value


def det(a, b, c):
    return sum(c[i] * (a[(i+1) % 3] * b[(i+2) % 3] -
                       a[(i+2) % 3] * b[(i+1) % 3]) for i in range(3))


def polynomial(vals):
    """Integer coefficients by forward differences, degree at most 12."""
    out = [0] * len(vals)
    falling = [1]
    for j in range(len(vals)):
        q, r = divmod(vals[0], factorial(j))
        check(r == 0, "non-integral divided difference")
        for i, v in enumerate(falling):
            out[i] += q*v
        falling = [a-j*b for a, b in zip([0]+falling, falling+[0])]
        vals = [b-a for a, b in zip(vals, vals[1:])]
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def sign(x):
    return int(x > 0) - int(x < 0)


def quad_sign(poly, eps):
    """Evaluate at 2 + eps*sqrt(2) with pairs of integers."""
    a, b = 0, 0
    for v in reversed(poly):
        a, b = 2*a + 2*eps*b + v, eps*a + 2*b
    if not b:
        return sign(a)
    if not a or sign(a) == sign(b):
        return sign(b)
    return sign(a)*sign(a*a-2*b*b)


def interval_sign(poly, left, right):
    """Map u > 0 to the open interval by t=(a+b*u)/(c+d*u)."""
    if not poly:
        return 0
    if left is None:
        a, b, c, d = right, -1, 1, 0
    elif right is None:
        a, b, c, d = left, 1, 1, 0
    else:
        a, b, c, d = left.numerator, right.numerator, left.denominator, right.denominator
    n = len(poly)-1
    coeff = [0]*(n+1)
    for i, p in enumerate(poly):
        for j in range(i+1):
            x = p * comb(i,j) * a**(i-j) * b**j
            for k in range(n-i+1):
                coeff[j+k] += x * comb(n-i,k) * c**(n-i-k) * d**k
    sides = {sign(y) for y in coeff if y}
    check(len(sides) == 1, ("inconclusive interval", poly, left, right, coeff))
    return sides.pop()


def samples(chart, triples):
    points = [[[evaluate(x, t) for x in row] for row in chart["pts"]] for t in range(13)]
    polys = {q: polynomial([det(*(p[i] for i in q)) for p in points]) for q in T}
    ident = chart["id"]
    if ident == 238:
        check(chart["eq"] == ["t**2 - 4*t + 2"], "quadratic chart")
        signatures = [{q: quad_sign(p, eps) for q,p in polys.items()} for eps in (-1,1)]
    else:
        check(chart["eq"] == [], "free chart")
        roots = BREAKS[ident]
        signatures = [{q: interval_sign(p, left, right) for q,p in polys.items()}
                      for left,right in zip((None,)+roots, roots+(None,))]
        for t in roots:
            extra = [q for q,p in polys.items() if q not in triples and
                     sum(v*t**i for i,v in enumerate(p)) == 0]
            check(any(len(set(x) & set(y)) == 2 for x in extra for y in triples),
                  ("a breakpoint could preserve exact triples", ident, t))
    for sig in signatures:
        check({q for q in T if sig[q] == 0} == triples, "triple labels")
    return signatures


def mask(labels):
    return sum(1 << i for i in labels)


def bits(n):
    while n:
        k = n & -n
        yield k.bit_length()-1
        n ^= k


def circuits(sig):
    """The nonzero coefficients of the alternating cofactor dependence."""
    relations = {}
    for q in Q:
        row = [(-1)**i * sig[q[:i]+q[i+1:]] for i in range(4)]
        pos = mask(x for x, v in zip(q, row) if v > 0)
        neg = mask(x for x, v in zip(q, row) if v < 0)
        support = pos|neg
        pair = min((pos,neg),(neg,pos))
        check(support.bit_count() >= 3 and relations.setdefault(support,pair) == pair,
              "inconsistent triple circuit")
    return relations


def affine_masks(sig):
    # If a linear functional is positive on all rescaled rows then
    # each dependence has coefficients of both signs in these rows.
    # Fix the sign of the last label, which chooses the overall sign.
    rel = circuits(sig)
    possible = set(range(1 << 11))
    for support, (pos,neg) in rel.items():
        forbidden = {pos,neg}
        possible = {m for m in possible if (support & m) not in forbidden}
    check(len(possible) == 48, "affine reorientations")
    return sorted(possible)


def reorient(sig, changes):
    return {q: (-v if (mask(q) & changes).bit_count() % 2 else v)
            for q, v in sig.items()}


def verify_transport(source, dest, perm):
    """Check the selected label bijection independently of the pivot ordering."""
    check(set(perm) == set(V), "not a label bijection")
    possible = {-1, 1}
    for q in T:
        t = tuple(perm[i] for i in q)
        inv = sum(a > b for a,b in combinations(t, 2))
        value = dest[tuple(sorted(t))] * (-1)**inv
        possible = {s for s in possible if s*value == source[q]}
    check(len(possible) == 1, "triple signs are not preserved")


def representative(sig):
    """Try all extreme pivots and both global orientations.

    Each key is an actual relabelling of the full alternating table.
    A nonminimal key would cost extra representatives but cannot merge
    nonisomorphic signatures.
    """
    val = {}
    for (i,j,k), v in sig.items():
        val[i,j,k] = val[j,k,i] = val[k,i,j] = v
        val[k,j,i] = val[j,i,k] = val[i,k,j] = -v
    keys = []
    for x in V:
        others = [i for i in V if i != x]
        # A supporting line with no points on the opposite ray.
        def ray(y):
            A = {val[x,y,j] for j in others if j != y} - {0}
            if len(A) != 1:
                return False
            z = next(j for j in others if j != y and val[x,y,j])
            return all(val[x,y,t] or val[x,t,z] == val[x,y,z]
                       for t in others if t not in (y,z))
        if not any(ray(y) for y in others):
            continue
        for eps in (-1,1):
            def compare(a,b):
                if a == b:
                    return 0
                if val[x,a,b]:
                    return -eps * val[x,a,b]
                z = next(j for j in others if j not in (a,b) and val[x,a,j])
                return -val[a,b,z]*val[x,a,z]
            f = [x] + sorted(others, key=cmp_to_key(compare))
            keys.append((tuple(eps*val[f[i],f[j],f[k]] for i,j,k in T), tuple(f)))
    check(keys, "no pivot in affine arrangement")
    return min(keys)


class Signs:
    def __init__(self, sig):
        deps = circuits(sig)
        self.blocks = []
        self.members = []
        self.above = []
        self.below = []
        forced = []
        for q, (pos,neg) in deps.items():
            if pos.bit_count() == neg.bit_count():
                self.blocks.append(tuple(bits(q)))
            else:
                if pos.bit_count() < neg.bit_count():
                    pos,neg = neg,pos
                check(neg.bit_count() == 1, "singleton class")
                forced.append((q,pos,neg))
        self.blocks.sort()
        for q in self.blocks:
            b = mask(q)
            self.members.append(b)
            positive = negative = 0
            for support, pos, neg in forced:
                diff = support & ~b
                if diff.bit_count() == 1:
                    positive |= pos & diff
                    negative |= neg & diff
            check(not (positive & negative), "opposite residual signs")
            self.above.append(positive)
            self.below.append(negative)
        self.stars = [mask(j for j,q in enumerate(self.blocks) if i in q) for i in V]
        self.size = len(self.blocks)
        # Each orientation of a dependence is a separate bit. To test a
        # difference of two affine functions, look for a dependence giving
        # a sum of nonnegative terms with at least one strictly positive term.
        pairs = list(deps.values()) + [(m,p) for p,m in deps.values()]
        self.any = (1 << len(pairs)) - 1
        self.pos = [mask(j for j,(p,m) in enumerate(pairs) if p & (1<<i)) for i in V]
        self.neg = [mask(j for j,(p,m) in enumerate(pairs) if m & (1<<i)) for i in V]
        self.save = {}

    def incompatible(self, i, j):
        i,j = min(i,j),max(i,j)
        if (i,j) not in self.save:
            self.save[i,j] = self.prove_conflict(i,j)
        return self.save[i,j]

    def prove_conflict(self, i, j):
        a,b = self.members[i], self.members[j]
        common = a & b
        if common.bit_count() >= 3:
            return True
        positive = (self.below[i] & (b | self.above[j])) | (a & self.above[j])
        negative = (self.below[j] & (a | self.above[i])) | (b & self.above[i])
        check(not (positive & negative), "inconsistent difference")
        candidates = self.any
        for k in V:
            digit = 1 << k
            if digit & common:
                continue
            if not (positive & digit):
                candidates &= ~self.pos[k]
            if not (negative & digit):
                candidates &= ~self.neg[k]
            if not candidates:
                return False
        # The support has size >= 3 but the common zero set has size <= 2.
        return True


def rank_check(points, selected):
    """A modular rank lower bound suffices over the quadratic number field."""
    for prime in (257, 1009):
        check(all(prime % i for i in range(2,prime) if i*i <= prime), "prime")
        root = next(i for i in range(prime) if (i*i-4*i+2) % prime == 0)
        table = [[evaluate(x,root) for x in row] for row in points]
        pivots = {}
        for q in selected:
            relation = [0]*12
            for j,i in enumerate(q):
                relation[i] = (-1)**j * det(*(table[k] for k in q if k != i)) % prime
            check(all(sum(x*p[k] for x,p in zip(relation,table)) % prime == 0
                      for k in range(3)), "dependence modulo prime")
            for j in V:
                v = relation[j]
                if v == 0:
                    continue
                if j in pivots:
                    relation = [(x-v*y) % prime for x,y in zip(relation,pivots[j])]
                else:
                    k = pow(v,-1,prime)
                    pivots[j] = [x*k % prime for x in relation]
                    break
            if len(pivots) >= 9:
                return prime
    raise ValueError("rank 9 not certified")


def replay(cert, graph, triples, chart, total, relabel):
    def visit(node, active, chosen, caps):
        target = 36 - len(chosen)
        check(target > 0 and all(c >= 0 for c in caps), "branch parameters")
        if type(node) is list:
            total["dual"] += 1
            total["dual inequalities"] += len(node)
            mass = 0
            paid = [0] * graph.size
            for block, weight, cap in node:
                check(all(type(x) is int for x in (block,weight,cap)) and
                      0 < block < 1 << graph.size and weight > 0 and cap > 0,
                      "bad dual term")
                check(block & ~active == 0, "inactive entry")
                support = list(bits(block))
                if cap == 1:
                    for i,j in combinations(support,2):
                        check(graph.incompatible(i,j), ("unproved clique edge", i,j))
                else:
                    check(any(k == cap and block == (active & star)
                              for k,star in zip(caps,graph.stars)), "unsupported cap")
                mass += weight*cap
                for j in support:
                    paid[j] += weight
            check(active and mass < target * min(paid[j] for j in bits(active)),
                  ("non-strict dual", target))
            return
        check(type(node) is dict, "expected a branch or a rank witness")
        if node == {"rank": 9} and type(node["rank"]) is int:
            check(chart["id"] == 238, "rank requires the fixed chart")
            for perm in relabel:
                rows = [tuple(perm[x] for x in graph.blocks[i]) for i in chosen]
                prime = rank_check(chart["pts"], rows)
                total[f"rank modulo {prime}"] += 1
            total["rank leaves"] += 1
            return
        check(set(node) == {"i","yes","no"}, "unfinished node")
        i = node["i"]
        check(type(i) is int and 0 <= i < graph.size and (1 << i) & active, "inactive split")
        total["split"] += 1
        out = active ^ (1 << i)
        visit(node["no"], out, chosen, caps)
        kept = mask(j for j in bits(out) if not graph.incompatible(i,j))
        visit(node["yes"], kept, chosen + [i],
              [c - int(j in graph.blocks[i]) for j,c in enumerate(caps)])

    capacity = [17-sum(i in t for t in triples) for i in V]
    check(sorted(capacity) == [12]*9 + [13]*3, "unexpected capacities")
    visit(cert, (1 << graph.size)-1, [], capacity)
    total["edges"] += sum(graph.save.values())
    total["supports"] += graph.size


def unique(pairs):
    result = dict(pairs)
    check(len(result) == len(pairs), "duplicate JSON key")
    return result


def inputs(directory):
    names = ("audit19_exact.jsonl", "classify19.txt")
    if directory.is_dir():
        return tuple((directory / name).read_bytes() for name in names)
    with ZipFile(directory) as archive:
        return tuple(archive.read("independent/" + name) for name in names)


def run(directory, certificate):
    charts, lines = inputs(directory)
    check(sha256(charts).hexdigest() == CHARTS, "chart inventory")
    atlas = [json.loads(line) for line in charts.splitlines()]
    check([r["id"] for r in atlas] == MODELS, "chart IDs")
    lines = lines.decode("ascii").splitlines()
    raw = certificate.read_bytes()
    branch = json.loads(raw, object_pairs_hook=unique)
    print("Certificate SHA256", sha256(raw).hexdigest(), flush=True)
    total = Counter()
    required = set()
    for m, chart in enumerate(atlas):
        triples = {tuple(int(c,16) for c in t) for t in lines[chart["id"]-1].split()}
        check(len(triples) == 19 and len({u for t in triples for u in combinations(t,2)}) == 57,
              "not a packing")
        classes = {}
        cells = samples(chart, triples)
        for u, sig in enumerate(cells):
            for j, changes in enumerate(affine_masks(sig)):
                table = reorient(sig,changes)
                key, order = representative(table)
                total["cells"] += 1
                classes.setdefault(key, []).append((f"{m}.{u}.{j}", table, order))
        for group in classes.values():
            tag, table, ref = group[0]
            required.add(tag)
            graph = Signs(table)
            relabel = []
            for _, other, order in group:
                # Transport the representative blocks back to this specific
                # original chart labeling for every required rank check.
                perm = tuple(order[ref.index(i)] for i in V)
                verify_transport(table, other, perm)
                relabel.append(perm)
            try:
                replay(branch[tag], graph, triples, chart, total, relabel)
            except Exception as err:
                raise ValueError(f"failed at {tag}: {err}") from err
        print("Chart", chart["id"], "sign intervals or roots", len(cells),
              "representatives", len(classes), flush=True)
    check(set(branch) == required and len(required) == 72 and total["cells"] == 576,
          "incomplete enumeration or unexpected entries")
    print("PASS", dict(sorted(total.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="release ZIP or independent data directory")
    parser.add_argument("certificate", type=Path, help="bound19.json")
    opts = parser.parse_args()
    run(opts.directory, opts.certificate)
