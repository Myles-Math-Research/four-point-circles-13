# SPDX-License-Identifier: MIT
"""Basic projective arithmetic and the univariate input interface."""
import itertools as it
import json, re
from pathlib import Path
from sage.all import QQ, PolynomialRing, Graph

if not __debug__:
    raise RuntimeError("The replay requires Python assertions.")

R = PolynomialRing(QQ, "w")
w = R.gen()
Fw = R.fraction_field()
V = tuple(range(12))

def cell(s):
    assert re.fullmatch(r"[0-9t^*+ /-]+", s)
    return R(s.replace("**", "^").replace("t", "w"))

def det(x,y):
    return x[0]*y[1]-x[1]*y[0]

def vol(x,y,z):
    return x[2]*det(y,z)-y[2]*det(x,z)+z[2]*det(x,y)

def perms_lines(lines):
    # Completeness of this automorphism list is unnecessary. Each permutation
    # used to discard a root must preserve the complete line data.
    tags = tuple(range(12,12+len(lines)))
    edges = [(i,j+12) for j,l in enumerate(lines) for i in l]
    graph = Graph([V+tags,edges],format="vertices_and_edges")
    group = graph.automorphism_group(partition=[list(V),list(tags)])
    perms = [tuple(p(i) for i in V) for p in group]
    assert V in perms
    for perm in perms:
        assert tuple(sorted(perm))==V
        assert {tuple(sorted(perm[i] for i in l)) for l in lines}==set(lines)
    return perms

def groups(lines,r):
    piles=[tuple(sorted(i for i in l if i!=r)) for l in lines if r in l]
    used=set(it.chain.from_iterable(piles))
    piles.extend((i,) for i in V if i!=r and i not in used)
    assert sorted(it.chain.from_iterable(piles))==[i for i in V if i!=r]
    return tuple(sorted(piles,key=lambda p:(len(p),p)))

def degree(x):
    return max(x.numerator().degree(),x.denominator().degree())

def load_audit(*files):
    arrays={n:Path(f'classify{n}.txt').read_text().splitlines() for n in (18,19)}
    for f in files:
        for row in Path(f).read_text().splitlines():
            j=json.loads(row)
            n,k=j['n'],j['id']
            pts=[tuple(map(cell,h)) for h in j['pts']]
            assert len(pts)==12 and all(len(p)==3 for p in pts)
            P=R.zero()
            for h in j['eq']: P=P.gcd(cell(h))
            lines=[tuple(int(c,16) for c in x) for x in arrays[n][k-1].split()]
            assert len(lines)==n and len(set(lines))==n
            yield (n,k),lines,pts,P.monic() if P else R.zero()
