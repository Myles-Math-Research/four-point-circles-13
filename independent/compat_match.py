# SPDX-License-Identifier: MIT
"""All simultaneous realizations of the two projections, modulo relabelling.
Sage 9.5. The input is the labelled, univariate chart atlas of audit18_exact.jsonl and audit19_exact.jsonl.
"""
import itertools as it
import collections
from compat_pencil import R, Fw, w, V, vol, groups, perms_lines, load_audit, degree
from sage.all import QQ, matrix, vector


def reduce_pol(x,P):
    # For all uses, denominators are units because distinct directions never
    # coincide at a valid parameter.
    if not P:return Fw(x)
    if x.parent() is R:return x%P
    a,b=R(x.numerator()),R(x.denominator())
    return a%P if b==1 else (a*b.inverse_mod(P))%P

def permutes(g,pattern):
    by=collections.defaultdict(list)
    for h in g:by[len(h)].append(h)
    for parts in it.product(*(it.permutations(L) for L in by.values())):
        iters=dict(zip(by,map(iter,parts)))
        yield tuple(next(iters[i]) for i in pattern)

def good(P):
    return not P or P.degree()>0

def value(f,a):
    if f.parent() is R:return f(a)
    return f.numerator()(a)/f.denominator()(a)

def poly_compose(f,a,P):
    if not P:return value(f,a)
    if f.parent() is R:return f(a)%P
    x,y=f.numerator()(a)%P,f.denominator()(a)%P
    if not y:raise ZeroDivisionError()
    return (x*y.inverse_mod(P))%P

def prime_factors(P):
    return {q.monic() for q,_ in P.factor()}

def data(files):
    seen=set()
    for cid,lines,pts,P in load_audit(*files):
        assert cid not in seen
        seen.add(cid)
        assert all(tuple(sorted(t))==t for t in lines)
        if P:assert P.is_irreducible() and P.number_of_real_roots()
        pairs={tuple(x) for t in lines for x in it.combinations(t,2)}
        banned=set()
        rest=[]
        extra={}
        for t in it.combinations(V,3):
            v=vol(*(pts[i] for i in t))
            if P:v%=P
            if t in lines:
                assert not v
                continue
            if not v:rest.append(t)
            elif not P:
                for q in prime_factors(v):
                    if any(p in pairs for p in it.combinations(t,2)):banned.add(q)
                    else:extra.setdefault(q,[]).append(t)
        # Extra collinear triples in a projection could be part of a
        # four-point line, which would not count toward n. Check explicitly.
        for q,t in extra.items():
            if q not in banned and q.number_of_real_roots():
                assert not any(len(set(a)&set(b))>=2 for a,b in it.combinations(t+rest,2)), (cid,t,q)
        if rest:
            line=(0,7,10,11)
            assert cid==(18,8302) and P and rest==list(it.combinations(line,3))
            assert pairs.isdisjoint(it.combinations(line,2))
            lines=lines+[line]
        ban=R.one()
        for q in banned.union(extra):ban*=q
        yield cid,lines,pts,P,ban

class Root:
    def __init__(self,j,cid,lines,pts,P,ban,r):
        self.j,self.cid,self.lines,self.pts,self.P,self.ban,self.r=j,cid,lines,pts,P,ban,r
        self.g=groups(lines,r)
        self.lam=sum(len(h)==2 for h in self.g)
        self.shape=tuple(map(len,self.g))
        self.d={}
        for a,b in it.permutations([h[0] for h in self.g],2):
            self.d[a,b]=vol(pts[r],pts[a],pts[b])
        for h in it.combinations(self.g,4):
            k=h+tuple(g for g in self.g if g not in h)
            x=self.cross(k)[0]
            if not P and degree(x)!=1:continue
            if P and x.degree()<=0:continue
            self.order=k
            self.pattern=tuple(map(len,k))
            self.X=self.cross(k)
            if P:
                d=P.degree()
                powers=[x**i%P for i in range(d+1)]
                M=matrix(QQ,d,d,lambda i,j:powers[j][i])
                if M.is_singular():continue
                rep=lambda f:R(list(M.solve_right(vector(QQ,[f[i] for i in range(d)]))))
                self.minpoly=w**d-rep(powers[-1])
                self.inv=rep(w)
                self.need=[rep(f) for f in self.X[1:]]
            else:
                a,b=x.numerator(),x.denominator()
                self.inv=(a[0]-b[0]*w)/(b[1]*w-a[1])
                self.minpoly=R.zero()
                self.need=[value(f,self.inv) for f in self.X[1:]]
            return
        raise ValueError((cid,r,"no primitive ratio"))

    def cross(self,k):
        a,b,c,*others=(h[0] for h in k)
        D=self.d
        def ratio(z):
            return reduce_pol((D[z,b]*D[c,a])/(D[z,a]*D[c,b]),self.P)
        return tuple(map(ratio,others))

    def normalize(self,k):
        a,b,c=(h[0] for h in k[:3])
        P=self.P
        v=self.pts
        d=lambda i,j:vol(v[self.r],v[i],v[j])
        def triple(i,h):
            x=d(i,b)*d(c,a)
            y=d(i,a)*d(c,b)
            z=vol(v[a],v[b],v[i])
            f=x if h==k[0] else y
            return tuple(reduce_pol(t/f,P) for t in (x,y,z))
        return {i:triple(i,h) for h in k for i in h}

def roots(data):
    L=[]
    for cid,lines,pts,P,ban in sorted(data,key=lambda d:(not d[3],d[0])):
        aut=perms_lines(lines)
        for r in V:
            if min(p[r] for p in aut)==r:
                L.append(Root(len(L),cid,lines,pts,P,ban,r))
        reps={p.r for p in L if p.cid==cid}
        assert all(any(p[r] in reps for p in aut) for r in V)
    return L

def unif(A,B,Y):
    # B carries the independent parameter w. A's parameter is determined by
    # the fourth direction and the inverse computed by Root.
    x=Y[0]
    P=B.P
    if P:
        if A.P.degree()!=P.degree():return
        if A.minpoly(x)%P:return
        if not all((f(x)-y)%P==0 for f,y in zip(A.need,Y[1:])):return
        yield A.inv(x)%P,P
        return
    Q=R(value(A.minpoly,x).numerator()) if A.P else R.zero()
    if not good(Q):return
    try:
        for f,y in zip(A.need,Y[1:]):
            Q=Q.gcd(R((value(f,x)-y).numerator()))
            if not good(Q):return
        t=value(A.inv,x)
        ban=B.ban*t.denominator()*value(A.ban,t).numerator()
    except ZeroDivisionError:
        return
    if not ban:return
    if not Q:
        assert not A.P
        yield t,R.zero()
    else:
        for q in sorted(prime_factors(Q)):
            if ban%q and q.number_of_real_roots():
                yield reduce_pol(t,q),q

def matches(L):
    # L is ordered by discrete before free. A long loop is avoided by
    # reusing cross ratios for all group orderings with the same pattern.
    for B in L:
        byshape=collections.defaultdict(list)
        for A in L[:B.j+1]:
            if A.shape==B.shape and (not B.P or B.P.degree()==A.P.degree()):
                byshape[A.pattern].append(A)
        for shape,As in byshape.items():
            for k in permutes(B.g,shape):
                Y=B.cross(k)
                for A in As:
                    for t,q in unif(A,B,Y):
                        yield A,B,k,t,q

def default_data():
    files = [f'audit{n}_exact.jsonl' for n in [18,19]]
    rows=list(data(files))
    assert sorted(j for (n,j),*_ in rows if n==18)==[1673,2498,2527,2528,2587,2588,4701,5241,5243,5253,6056,8302,9099,9772]
    assert sorted(j for (n,j),*_ in rows if n==19)==[238,488,491]
    return rows
