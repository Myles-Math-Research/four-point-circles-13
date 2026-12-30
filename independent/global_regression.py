# SPDX-License-Identifier: MIT
"""Regression checks on two independently obtained projective examples.

These are not lower bounds for circles. The 18+18 example has an orientation
satisfying every five-point test. Check that the search retains a concrete
witness possessing 53 exact four-point planes. Check that the 19+19 example
fails the five-point test even after arbitrary row sign changes.
"""
from pathlib import Path
from itertools import combinations,permutations,product
from collections import Counter
from ast import literal_eval
from global_generate import tables, normalized, affine
from math import prod

text=Path("compatWitness.lean").read_text(encoding="utf-8")
def sign(x):return (x>0)-(x<0)
def det(a):
    if len(a)==1:return a[0][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in a[1:]]) for j,x in enumerate(a[0]))

def iso(U,V,source,target):
    # Find label bijections from U to V preserving the zero-minor hypergraph.
    def data(X,T):
        degree=Counter(x for t in T for x in t)
        pair=Counter(tuple(sorted(p)) for t in T for p in combinations(t,2))
        def color(x):
            return degree[x],tuple(sorted((degree[y],pair[tuple(sorted((x,y)))]) for y in X if y!=x))
        return {x:color(x) for x in X}
    a,b=data(U,source),data(V,target)
    if Counter(a.values())!=Counter(b.values()):return
    order=sorted(U,key=lambda x:list(a.values()).count(a[x]))
    def search(f):
        if len(f)==len(order):
            yield f
            return
        x=order[len(f)]
        for y in V:
            if a[x]!=b[y] or y in f.values():continue
            if all((tuple(sorted((i,k,x))) in source)==
                   (tuple(sorted((f[i],f[k],y))) in target) for i,k in combinations(f,2)):
                yield from search({**f,x:y})
    yield from search({})

N=range(13)
A,B=1,12
for n in [18,19]:
    txt=text.split("def example"+str(n))[1].split("([")[1].split("] :")[0]
    P=literal_eval('['+txt+']')
    D={q:sign(det([P[i] for i in q])) for q in combinations(N,4)}
    tests=[(q,[(-1)**k*D[q[:k]+q[k+1:]] for k in range(5)]) for q in combinations(N,5)]
    pairs=[(q,z) for q,z in tests if {A,B}<=set(q)]
    def good(g,tests):
        for q,z in tests:
            s=[g[i]*t for i,t in zip(q,z)]
            if any(s) and (s.count(1)<2 or s.count(-1)<2):return False
        return True
    pair=full=0
    for bits in product((1,-1),repeat=12):
        g=(1,)+bits
        if good(g,pairs):
            pair+=1
            if good(g,tests):
                full+=1
                orient=g
    print(n,'pair and full orientation counts',pair,full)
    assert (pair,full)==((1,1) if n==18 else (0,0))
    if n==19:continue

    def s(*q):
        return sign(det([P[i] for i in q]))*prod(orient[i] for i in q)
    Q=[q for q,y in D.items() if not y]
    blocks=[q for q in Q if sum(len(set(q)&set(r))>=3 for r in Q)==1]
    assert len(blocks)==53
    assert all(sum(x in q for q in blocks)==18 for x in (A,B))
    for x in (A,B):
        V=sorted(set(N)-{x})
        support={t for t in combinations(V,3) if not s(x,*t)}
        found=False
        for n0,i,z in tables():
            if n0!=n:continue
            for f in iso(list(range(12)),V,set(z),support):
                wanted=tuple(s(x,*(f[t] for t in triple)) for triple in combinations(range(12),3))
                flip=tuple(-y for y in wanted)
                hits=sum(h in (wanted,flip) for m in normalized(z) for h in affine(m))
                assert hits==1
                print('anchor',x,'row',i,'labels',[f[k] for k in range(12)],'hits',hits)
                found=True
                break
            if found:break
        assert found
    U=sorted(set(N)-{A,B})
    def h(*q):return s(A,*q)
    def g(*q):return -s(B,*q)
    def M(x,y):
        assert h(B,x,y)==g(A,x,y)
        return h(B,x,y)
    assert all(M(i,j)==s(A,B,i,j) for i,j in permutations(U,2))
    common=sum(sum(M(x,y)==0 for y in U if y!=x)==1 for x in U)//2
    assert common==sum(A in q and B in q for q in blocks)
    for x,y,z in permutations(U,3):
        vals=[-g(x,y,z),-h(x,y,z),M(y,z),-M(x,z),M(x,y)]
        assert not any(vals) or (vals.count(1)>=2 and vals.count(-1)>=2)
    candidates=[]
    for q in combinations(U,4):
        vals=[h(*t) for t in combinations(q,3)]
        products={h(*t)*g(*t) for t in combinations(q,3)}
        if 0 in vals or vals[0]+vals[2]!=vals[1]+vals[3]:continue
        if products in ({1},{-1}):candidates.append(q)
    residual=[q for q in blocks if A not in q and B not in q]
    assert len(residual)==53-36+common
    assert set(residual)<=set(candidates)
    assert all(len(set(q)&set(r))<=2 for q,r in combinations(residual,2))
    print('retained',len(residual),'of',len(residual),'true residual blocks in',len(candidates),'candidates')


# A nonuniform planar test with both a five-point line and a five-point
# circle. The scaled inversion rows and the determinant lift are computed
# separately at every anchor. All operations use integers.
P=[(-5,0),(0,5),(3,4),(5,0),(0,-5),(0,0),(1,0),(2,0),(1,1),(1,2),(2,1),(2,2),(-3,1)]
L=[(x,y,x*x+y*y,1) for x,y in P]
def inverted(i,j):
    x,y=P[i]
    s,t=P[j]
    return s-x,t-y,(s-x)**2+(t-y)**2
D={}
for i in N:
    for a,b,c in combinations([t for t in N if t!=i],3):
        v=det([L[i],L[a],L[b],L[c]])
        assert v==-det([inverted(i,j) for j in (a,b,c)])
        if i<a:D[i,a,b,c]=v
allzero=0
for q in combinations(N,5):
    vals=[(-1)**j*sign(D[q[:j]+q[j+1:]]) for j in range(5)]
    if not any(vals):allzero+=1
    else:assert min(vals.count(1),vals.count(-1))>=2
assert allzero>=2
print('planar projections',13*220,'five-point tests',1287,'all zero',allzero)

