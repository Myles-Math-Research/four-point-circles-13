# SPDX-License-Identifier: MIT
"""Recover necessary polynomial conditions for projective incidence types."""
from audit_frame import plan,load,V
from itertools import combinations
from collections import Counter
from functools import reduce
from sympy.polys.rings import ring
from sympy import ZZ,Poly
from math import gcd
import json,sys
import time
def cross(X,Y):
    a,b,c=X
    x,y,z=Y
    return b*z-c*y,c*x-a*z,a*y-b*x
def dot(X,Y):
    return X[0]*Y[0]+X[1]*Y[1]+X[2]*Y[2]
def build(ht):
    s,base,moves=plan(ht)
    R=(R1,R2)[s-1]
    one=R.one
    zero=R.zero
    P=dict(zip(base,[(one,zero,zero),(zero,one,zero),(zero,zero,one),(one,one,one)]))
    var=iter(R.gens)
    eq=[]
    for i,lines in moves:
        if len(lines)==1:
            a,b=lines[0]
            x=next(var)
            P[i]=tuple(u+x*v for u,v in zip(P[a],P[b]))
            continue
        (a,b),(c,d),*extra=lines
        P[i]=cross(cross(P[a],P[b]),cross(P[c],P[d]))
        for u,v in extra:
            e=dot(cross(P[u],P[v]),P[i])
            if e: eq.append(e)
    return R,[P[i] for i in V],eq
R1,t=ring('t',ZZ)
R2,x,y=ring('t,u',ZZ)
def exclusions(ht,P):
    for i,j,k in ht:
        z=cross(P[i],P[j])
        for l in V:
            if l not in (i,j,k):
                yield dot(z,P[l])
def lines_ok(ht,P,nonzero=bool):
    return all(any(nonzero(z) for z in cross(P[i],P[j])) for i,j in combinations(V,2)) and all(nonzero(e) for e in exclusions(ht,P))
def save(n,id,P,eq,f):
    print(json.dumps(dict(n=n,id=id,pts=[[str(v) for v in row] for row in P],eq=[str(e) for e in eq])), file=f)
def one_case(ht,P,eq):
    if not eq:
        if lines_ok(ht,P):
            yield P,[]
        return
    g=reduce(lambda a,b:a.gcd(b),eq)
    if g.is_ground:return
    for h,_ in g.factor_list()[1]:
        if h.degree()>1 and not Poly(h.as_expr()).count_roots():continue
        pp=[tuple(v.rem(h) for v in row) for row in P] if h.LC==1 else P
        if lines_ok(ht,pp,lambda e:e.rem(h) if h.LC==1 else e.prem(h)):
            yield pp,[h]
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        c=Counter()
        start=time.monotonic()
        with open(f'audit{n}_uni.jsonl','w') as f:
            for k,ht in load(n):
                R,P,eq=build(ht)
                if R==R1:
                    before=c['real']
                    for pp,s in one_case(ht,P,eq):
                        save(n,k,pp,s,f)
                        c['real']+=1
                        c['deg',s[0].degree() if s else '*']+=1
                    if before==c['real']:c['discard']+=1
                else:
                    c['bivar']+=1
                    if c['bivar']<=2:print('sample',n,k,eq)
                if k%1000==0:print(n,k,c,time.monotonic()-start,flush=True)
        print(n,c,time.monotonic()-start)
