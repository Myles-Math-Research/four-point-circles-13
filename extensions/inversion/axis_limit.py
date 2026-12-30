"""Enumerate possible triple concurrence for all noncircular axial stretches."""

from collections import Counter
from itertools import combinations
from axis_cert import ALL,N,D,S,W,ONE,scale,mul,add,sub,sign,setup,require


def minor(a,b,c,d):
    return sub(mul(a,d),mul(b,c))


def ceiling():
    setup()
    R = sub(scale(4,ONE),mul(W,W))
    G = [mul(R,add(*(S[i] for i in t))) for t in ALL]
    verts = [set(t) for t in ALL]
    cases = Counter()
    for i,j,k in combinations(range(len(ALL)),3):
        if any(len(verts[u]&verts[v])>1 for u,v in ((i,j),(i,k),(j,k))):
            cases['shared pair'] += 1
            continue
        a,b,c = sub(D[j],D[i]),sub(G[i],G[j]),sub(N[j],N[i])
        d,e,f = sub(D[k],D[i]),sub(G[i],G[k]),sub(N[k],N[i])
        w = minor(a,b,d,e)
        if sign(w)==0:
            cases['zero minor'] += 1
            continue
        x = minor(c,b,f,e)
        y = minor(a,c,d,f)
        q = add(mul(N[i],w),mul(scale(-1,D[i]),x),mul(G[i],y))
        u = sub(scale(8,sub(mul(w,w),mul(x,x))),mul(q,w))
        v = sub(scale(2,mul(R,mul(y,y))),mul(q,w))
        if sign(u)*sign(v)<=0:
            cases['excluded ratio'] += 1
            continue
        if sign(sub(u,v))==0:
            cases['unit ratio'] += 1
            continue
        hits = []
        for m,t in enumerate(ALL):
            diff = sub(add(mul(N[m],w),mul(scale(-1,D[m]),x),mul(G[m],y)),q)
            if sign(diff)==0:
                hits.append(m)
        require({i,j,k}.issubset(hits) and len(hits)<=4,'unexpected concurrence')
        cases[len(hits)] += 1
    expected = {'shared pair':19976, 'zero minor':15, 'excluded ratio':4560, 3:1592, 4:92}
    require(cases==expected,'unexpected counts')
    print('Triple counts',dict(cases))


if __name__=='__main__':
    ceiling()
