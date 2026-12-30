# SPDX-License-Identifier: MIT
"""Measure candidates and propose rational polynomials for the Lean checker."""
from recheck_pairs import Mark,load_charts,V,orders,match
from itertools import combinations
from collections import Counter,defaultdict
from functools import lru_cache
from search_orbit import certificate
marks=[Mark(c,r) for c in load_charts() for r in V]
roots={(*map(int,key.split('_')),r) for key,rs,_ in certificate() for r in rs}
rep=[m for m in marks if m.id in roots]
def typ(a,b):
    return ('D' if a.P else 'F')+('D' if b.P else 'F')
def stats(L):
    cnt=Counter();extra=Counter()
    for i,B in enumerate(L):
        for A in L[:i+1]:
            if A.shape!=B.shape:continue
            n=len(orders(B.shape,A.pattern))
            id=typ(A,B)
            cnt[id]+=n
            if A.P and len(A.P)!=len(B.P):extra['different degree']+=n
            elif A.P:extra['same degree']+=n
    print('size',len(L),'free',sum(not m.P for m in L),cnt,'all',sum(cnt.values()),extra)

from fractions import Fraction as F
from math import lcm
from integer_poly import Z,O,X,pgcd,hom,prim,mul,sub,add,quotient,rem,scale,det3,compose,cancel,det2,sqfree
def infield(p,q,P):
    k=len(P)-1
    cols=[rem((0,)*j+q,P) for j in range(k)]+[rem(p,P)]
    rows=[[F(col[i] if i<len(col) else 0) for col in cols] for i in range(k)]
    for j in range(k):
        v=next(i for i in range(j,k) if rows[i][j])
        rows[j],rows[v]=rows[v],rows[j]
        rows[j]=[x/rows[j][j] for x in rows[j]]
        for i in range(k):
            if i!=j and rows[i][j]:
                rows[i]=[x-y*rows[i][j] for x,y in zip(rows[i],rows[j])]
    d=lcm(*(x[-1].denominator for x in rows))
    from integer_poly import trim
    return trim([int(x[-1]*d) for x in rows]),(d,)
@lru_cache(None)
def canon(x,P):
    return infield(*x,P)
@lru_cache(None)
def minpoly(z,P):
    n,d=z
    k=len(P)-1
    cols=[]
    for i in range(k+1):cols.append(hom((0,)*i+O,n,d,P,k))
    rows=[[F(col[i] if i<len(col) else 0) for col in cols] for i in range(k)]
    for j in range(k+1):
        v=next((i for i in range(j,k) if rows[i][j]),None)
        if v is None:
            d0=lcm(*(rows[i][j].denominator for i in range(j)))
            q=tuple(-int(rows[i][j]*d0) for i in range(j))+(d0,)
            assert not hom(q,n,d,P)
            return q
        rows[j],rows[v]=rows[v],rows[j]
        rows[j]=[x/rows[j][j] for x in rows[j]]
        for i in range(k):
            if i!=j and rows[i][j]:
                rows[i]=[x-y*rows[i][j] for x,y in zip(rows[i],rows[j])]
def sig(x,P):
    return minpoly(canon(x,P),P)
def test():
    st=Counter();seen=defaultdict(set)
    for i,B in enumerate(rep):
        if not B.P:continue
        for A in rep[:i+1]:
            if A.shape!=B.shape:continue
            kind=typ(A,B)
            for f in orders(B.shape,A.pattern):
                x=B.values(f)
                s=tuple(sig(y,B.P) for y in x)
                for y in x:
                    seen['C'].add((B.P,canon(y,B.P)))
                    seen['M'].add(sig(y,B.P))
                seen['trial certificates '+kind].add((B.P,A.inv,canon(x[0],B.P)))
                if not A.P:continue
                a=tuple(sig(y,A.P) for y in A.expected)
                st['all']+=1
                for k in range(len(a)):
                    if a[k]!=s[k]: st['reject '+str(k)]+=1;break
                else:
                    st['admitted']+=1
                    if match(A,x,B.P):st['true']+=1
    print('summary',st,{k:len(v) for k,v in seen.items()},canon.cache_info())
    print('minimal degrees',Counter(len(y)-1 for y in seen['M']))
if __name__=='__main__':test()
