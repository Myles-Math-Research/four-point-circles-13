# SPDX-License-Identifier: MIT
"""A conservative two-anchor bound using only characteristic-zero gcds.

Uses the 17 real charts already established by the input classification.
There is no real-root test from the start of the mark matching onward.
Only Python's standard library and integer_poly.py / recheck_pairs.py are used.
Run with python3 -B exactTestPairs.py from this source tree.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import time
import recheck_pairs as R
from integer_poly import O, Z, add, sub, mul, rem, det3, pgcd, sqfree, quotient


def keep_complex(f):
    # A nonzero constant has no zeros, all other polynomials are retained.
    return len(f) != 1


def depths(weights):
    """Group square-free polynomials by gcd, adding their integer weights."""
    cells = {}
    for p, n in weights.items():
        if not n or p == O:
            continue
        assert len(p)>1
        updated = {}
        for q, v in cells.items():
            d = pgcd(p, q)
            if d == O:
                updated[q] = v
                continue
            updated[d] = n+v
            p = quotient(p, d)
            residual = quotient(q, d)
            if residual != O:
                updated[residual] = v
        if p != O:
            updated[p] = n
        cells = updated
    return max([0]+list(cells.values()))


def pairwise_cap(weights):
    """Count the first vanishing residual and possible later ones."""
    forms = sorted(weights,key=lambda p:(len(p),p))
    return max((sum(weights[q] for q in forms[i:] if pgcd(p,q)!=O)
                for i,p in enumerate(forms)),default=0)


def check(pair, stats, peaks):
    A,B,seq,U,V,g,bad = pair
    P,W,M = R.pack_points(A,B,seq,U,V,g,bad)
    stats["matches"] += 1
    stats["fixed" if M else "variable"] += 1
    labels = tuple(sorted(P))
    tr = tuple(combinations(labels,3))
    links = {q:tuple(combinations(q,3)) for q in combinations(labels,4)}
    D = {q:rem(det3(*(P[i] for i in q)),M) for q in tr}
    fa = {t for t in A.C.triples if A.r not in t}
    fb = {t for t in B.C.triples if B.r not in t}
    common = {t for line in A.G for t in combinations(line,3)}
    n = tuple(sorted((A.C.n,B.C.n)))
    anchor = sum(n) - sum(len(t)==2 for t in A.G)
    assert fa == {q for q in tr if not D[q]}
    work = [q for q in links if fa.isdisjoint(links[q])]

    @lru_cache(None)
    def event(q,im):
        i,j,k,l = q
        a,b,c,d = im
        z = sub(add(mul(D[i,j,k],W[d]),mul(D[i,k,l],W[b])),
                add(mul(D[i,j,l],W[c]),mul(D[j,k,l],W[a])))
        if M:
            z = rem(z,M)
        if not z:
            return Z
        if M:
            return pgcd(z,M)
        return R.exclude(sqfree(z),bad)

    for mp in R.permutations_on_groups(A,B,seq):
        stats["label maps"] += 1
        back = {j:i for i,j in mp.items()}
        other = {tuple(sorted(back[j] for j in t)) for t in fb}
        if fa & other != common:
            stats["incompatible"] += 1
            continue
        touched = {}
        generic = []
        possible = {}
        for q in work:
            if not other.isdisjoint(links[q]):
                continue
            f = event(q,tuple(map(mp.get,q)))
            if not f:
                generic.append(q)
                for t in links[q]:
                    touched[t] = None if t in touched else q
            elif f != O:
                possible[q] = f
        s0 = anchor + sum(all(touched[t] == q for t in links[q]) for q in generic)
        weights = Counter(f for q,f in possible.items() if touched.keys().isdisjoint(links[q]))
        coarse = s0+sum(weights.values())
        pairwise = s0+pairwise_cap(weights)
        score = s0+depths(weights)
        assert score<=pairwise<=coarse
        for name,v in (("all",coarse),("pairwise",pairwise),("partition",score)):
            peaks[n,name] = max(peaks[n,name], v)
            if v>53: stats["above53-"+name] += 1
        if pairwise>53:
            raise ValueError((A.id,B.id,seq,U,V,g,mp,s0,pairwise,score))
    event.cache_clear()


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    start = time.monotonic()
    # Redirect only the root-selection callback in this Python process.
    R.has_real = keep_complex
    charts = R.load_charts()
    marks = [R.Mark(c,r) for c in charts for r in R.V]
    print("charts",len(charts),"marks",len(marks),flush=True)
    stats, peaks = Counter(),Counter()
    expected = {"trials":1288548, "variable":735, "fixed":4979, "lifts":179172}
    for j,pair in enumerate(R.glue(marks,expected=expected),1):
        check(pair,stats,peaks)
        if j%1000==0:
            print("checked",j,dict(stats),dict(peaks),round(time.monotonic()-start,2),flush=True)
    assert stats=={"matches":5714, "label maps":179172, "fixed":4979,
                   "variable":735, "incompatible":134441, "above53-all":3270}
    cases = ((18,18),(18,19),(19,19))
    assert tuple(peaks[k,"all"] for k in cases)==(103,51,107)
    for method in ("pairwise","partition"):
        assert tuple(peaks[k,method] for k in cases)==(53,51,53)
    print("summary",dict(stats),dict(peaks),"seconds",round(time.monotonic()-start,2),flush=True)


if __name__ == "__main__":
    main()
