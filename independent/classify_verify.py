# SPDX-License-Identifier: MIT
"""Independent completeness checker for 12-point partial triple systems.

Consumes only classify{18,19,20}.txt. Standard Python 3.10+.
Each represented leave is read directly from the list of triples.
No graph6, nauty, C++ log or generated table of automorphisms is used.
"""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial
from pathlib import Path

V = range(12)
P = tuple(combinations(V, 2))
T = tuple(combinations(V, 3))
LABELS = "0123456789ab"
# K4 + K2 + K1,5. This odd leave has no triangle decomposition of its complement.
VOID18 = frozenset(combinations(range(4), 2)) | {(4,5)} | {(6,j) for j in range(7,12)}
PAIR = {e:1 << i for i,e in enumerate(P)}
ID = {b:i for i,b in enumerate(T)}
DIR = Path(__file__).resolve().parent

def require(ok, cause):
    if not ok:
        raise ValueError(cause)

def read(path, m):
    by_leave = defaultdict(list)
    for j, line in enumerate(path.read_text(encoding="ascii").splitlines(),1):
        blocks = tuple(tuple(LABELS.index(x) for x in b) for b in line.split())
        fail = f"row {j} in {path.name}"
        require(len(blocks)==m and all(t in ID for t in blocks), fail)
        covered = {e for b in blocks for e in combinations(b,2)}
        require(len(covered)==3*m, fail)
        leave = frozenset(set(P)-covered)
        by_leave[leave].append(tuple(ID[b] for b in blocks))
    return by_leave

def count_odd(e):
    # Root-of-unity filter: assign -1 to i vertices, +1 elsewhere.
    # There are a=i(12-i) negative edges and 66-a positive edges.
    total = 0
    for i in range(13):
        a = i*(12-i)
        total += (-1)**i * comb(12,i) * sum(
            (-1)**j * comb(a,j) * comb(66-a,e-j)
            for j in range(e+1))
    require(total % 4096 == 0, "parity count")
    return total//4096

def adj(G):
    A = [set() for i in V]
    for x,y in G:
        A[x].add(y)
        A[y].add(x)
    return A

def colors(A):
    return tuple((len(A[x]), tuple(sorted(len(A[y]) for y in A[x]))) for x in V)

def isos(G,H):
    A, B = adj(G), adj(H)
    c,d = colors(A), colors(B)
    if sorted(c)!=sorted(d):
        return
    L = sorted(V,key=lambda x:(c.count(c[x]),-len(A[x]),x))
    image = [-1]*12
    candidates = [[y for y in V if d[y]==c[x]] for x in V]
    def dfs(i):
        if i==12:
            yield tuple(image)
            return
        x = L[i]
        for y in candidates[x]:
            if y not in image and all((z in A[x]) == (image[z] in B[y]) for z in L[:i]):
                image[x]=y
                yield from dfs(i+1)
                image[x]=-1
    yield from dfs(0)

def count_covers(G):
    # Relabel high leave degrees first. Fixed order, not the C++ branching rule.
    A = adj(G)
    L = sorted(V,key=lambda x:-len(A[x]))
    S = sum(PAIR[i,j] for i,j in P if L[i] not in A[L[j]])
    options = defaultdict(list)
    for b in T:
        t = sum(PAIR[e] for e in combinations(b,2))
        if t & S == t:
            options[t & -t].append(t)
    @cache
    def count(s):
        if s==0:
            return 1
        return sum(count(s^t) for t in options[s & -s] if s & t == t)
    value = count(S)
    count.cache_clear()
    return value

def replay_orbits(rows, perm):
    # Each sorted byte string records the full triple set under one leave automorphism.
    orbit_sets = set()
    source = {bytes(sorted(row)): i for i,row in enumerate(rows)}
    require(len(source)==len(rows),"duplicate row")
    if not source:
        return 0
    for f in perm:
        action = [ID[tuple(sorted((f[a],f[b],f[c])))] for a,b,c in T]
        for i,row in enumerate(rows):
            code = bytes(sorted(action[t] for t in row))
            require(source.get(code,i)==i,"isomorphic representatives")
            orbit_sets.add(code)
    return len(orbit_sets)

def check(m, path, empty_leaves=()):
    part = read(path,m)
    for G in empty_leaves:
        require(len(G)==66-3*m and set(G)<=set(P) and G not in part, "bad extra leave")
        part[G]=[]
    weight = n_reps = n_full = n_labeled = 0
    k4 = Counter()
    done = []
    for G,rows in part.items():
        require(all(len(nb)%2==1 for nb in adj(G)), "even degree in leave")
        require(all(next(isos(G,H),None) is None for H in done), "isomorphic leaves")
        done.append(G)
        perm = list(isos(G,G))
        mult,rem = divmod(factorial(12),len(perm))
        require(rem==0, "leave automorphism order")
        weight += mult
        nc = count_covers(G)
        seen = replay_orbits(rows, perm)
        require(nc==seen, f"{m} triples: represented {seen} / {nc} decompositions for {G}")
        n_reps += len(rows)
        n_full += nc
        n_labeled += mult*nc
        q = sum(set(combinations(t,2))<=G for t in combinations(V,4))
        k4[q] += len(rows)
    require(weight==count_odd(66-3*m), f"incomplete leave coverage {weight} / {count_odd(66-3*m)}")
    print(f"{m} triples: {len(part)} leaves, {weight} labeled leaves, {n_reps} rows, "
          f"{n_full} decompositions of the listed leaves, {n_labeled} labeled systems, "
          f"K4 count -> rows {dict(k4)}", flush=True)

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('levels', nargs='*', type=int, default=[20,19,18])
    args = parser.parse_args()
    for m in args.levels:
        check(m,DIR / f"classify{m}.txt", [VOID18] if m==18 else [])
