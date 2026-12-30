# SPDX-License-Identifier: MIT
"""Glue the pair of labelled projected charts. Used by compat_full.py."""
import itertools as it
from compat_match import R,poly_compose,reduce_pol

def collinear(X):
    return {t for l in X.lines for t in it.combinations(l,3) if X.r not in t}

def all_maps(A,B,k):
    for p in it.product(*(it.permutations(h) for h in k)):
        yield dict(zip(it.chain.from_iterable(A.order),it.chain.from_iterable(p)))

def normalize(A,B,k,t,q):
    a=A.normalize(A.order)
    b=B.normalize(k)
    a={i:tuple(poly_compose(x,t,q) for x in p) for i,p in a.items()}
    b={i:tuple(reduce_pol(x,q) for x in p) for i,p in b.items()}
    for G,H in zip(A.order,k):
        for i in G:
            for j in H:assert a[i][:2]==b[j][:2],(A.cid,B.cid,t,q,i,j,a[i],b[j])
    return a,b

def clearing(a,b,q,order,k):
    if q:return a,{i:v[2] for i,v in b.items()}
    # each group is cleared by one common factor across both projections.
    a=a.copy()
    b={i:v[2] for i,v in b.items()}
    for G,H in zip(order,k):
        f=R.one()
        for i in G:
            for x in a[i]: f=f.lcm(x.denominator())
        for j in H:f=f.lcm(b[j].denominator())
        for i in G:a[i]=tuple(R(x*f) for x in a[i])
        for j in H:b[j]=R(b[j]*f)
    return a,b
