# SPDX-License-Identifier: MIT
"""All affine sign tables needed for global_upper.cpp. Python 3.10+.

The upstream classification of exact three-point lines is a separate input.
Only the lists of triples are used. Their labels are zero-based hexadecimal.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from sys import argv

N = range(12)
T = list(combinations(N, 3))
Q = list(combinations(N, 4))

# One-based rows of the two input files.
ROWS = {
    18: [1673,2498,2527,2528,2587,2588,4701,5241,5243,5253,6056,8302,9099,9772],
    19: [238,488,491],
}

def tables():
    for n, indices in ROWS.items():
        raw = Path(f'classify{n}.txt').read_text('ascii').splitlines()
        for i in indices:
            lines = [tuple(int(k,16) for k in t) for t in raw[i-1].split()]
            assert len(lines)==len(set(lines))==n and set(lines)<=set(T)
            pairs = [p for t in lines for p in combinations(t,2)]
            assert len(pairs)==len(set(pairs))==3*n
            quads = [q for q in Q if all(p not in pairs for p in combinations(q,2))]
            assert quads==([(0,7,10,11)] if i==8302 else [])
            # Relax the exceptional row by testing both presence and absence.
            yield n,i,lines
            if quads: yield n,i,lines + list(combinations(quads[0],3))

def normalized(zeros):
    # One sign bit per nonzero increasing triple; bit zero of a row is
    # the constant of the corresponding affine equation over F_2.
    nonzero = [t for t in T if t not in zeros]
    index = {t:1<<i for i,t in enumerate(nonzero,1)}
    def mask(a,b,c):
        t = a,b,c
        return index[tuple(sorted(t))] ^ (sum(x>y for x,y in combinations(t,2))%2)
    rels = {}
    def add(w):
        while w and (q:=w.bit_length()-1) in rels:
            w ^= rels[q]
        if w: rels[q]=w

    for a,b,c in zeros:
        rest = [e for e in N if e not in (a,b,c) and tuple(sorted((a,b,e))) not in zeros]
        for x,y in [(a,b),(c,a)]:
            for e in rest[1:]:
                add(mask(x,y,rest[0]) ^ mask(b,c,rest[0]) ^ mask(x,y,e) ^ mask(b,c,e))

    # Choose a maximal independent set of rows of the incidence matrix
    # (over F_2). Flipping the projective representatives makes each positive.
    basis = {}
    for t in nonzero:
        m = sum(1<<x for x in t)
        while m and (q:=m.bit_length()-1) in basis:
            m ^= basis[q]
        if m:
            basis[q] = m
            add(index[t])
    assert 0 not in rels
    free = [i for i in range(1,len(nonzero)+1) if i not in rels]
    pivots = sorted(rels.items())
    # At most 8 free bits in the present input.
    for choice in product((0,1),repeat=len(free)):
        w = 1 + sum(b<<i for i,b in zip(free,choice))
        for i,v in pivots:
            w |= ((w&v).bit_count()%2)<<i
        assert all((v&w).bit_count()%2==0 for v in rels.values())
        s = {}
        for a,b,c in T:
            val = (1-2*((index[a,b,c]&w)!=0)) if (a,b,c) in index else 0
            s[a,b,c]=s[b,c,a]=s[c,a,b]=val
            s[a,c,b]=s[c,b,a]=s[b,a,c]=-val
        if gp(s): yield s

def gp(s):
    for x in N:
        for a,b,c,d in combinations([u for u in N if u!=x],4):
            terms = s[x,a,b]*s[x,c,d], s[x,a,c]*s[x,d,b], s[x,a,d]*s[x,b,c]
            if any(terms) and not (min(terms)<0<max(terms)): return False
    return True

def affine(s):
    # Enumerate every reorientation up to overall sign. On four affine
    # points the signed three-row minors sum to zero before taking signs.
    tests = [(a,b,c,d,s[b,c,d],-s[a,c,d],s[a,b,d],-s[a,b,c]) for a,b,c,d in Q]
    for p in product((1,-1),repeat=11):
        p = (1,)+p
        for a,b,c,d,w,x,y,z in tests:
            vals = p[a]*w,p[b]*x,p[c]*y,p[d]*z
            if any(vals) and not (min(vals)<0<max(vals)): break
        else:
            yield tuple(s[a,b,c]*p[a]*p[b]*p[c] for a,b,c in T)

if __name__=='__main__':
    out = Counter()
    with open(argv[1],'w',encoding='ascii') as f:
        for n,i,zeros in tables():
            for m in normalized(zeros):
                for h in affine(m):
                    print(n,i,''.join(str(1+y) for y in h),file=f)
                    out[n,i] += 1
    assert sum(out.values())==3020 and len(out)==17
    print('affine sign tables',sum(out.values()),sorted(out.items()))

