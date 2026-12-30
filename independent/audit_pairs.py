# SPDX-License-Identifier: MIT
"""Differential and adversarial tests of the two-projection recheck.

The primary proof does not depend on SymPy. This separate test uses it as
an arithmetic oracle. Run from this directory with Python and SymPy 1.14.
"""
import random
from collections import Counter
from itertools import combinations, product
import sympy as sp
from sympy.polys.rings import ring
from sympy import ZZ,QQ
import integer_poly as ip
import recheck_pairs as rp
rng=random.Random(20261229)
R,x=ring('x',ZZ)
S,y=ring('x',QQ)
def to_R(p):
    return R.from_dict({(i,):v for i,v in enumerate(p) if v})
def from_R(f):
    return tuple(int(f.get((i,),0)) for i in range(f.degree()+1)) if f else ()
def draw(n):
    return ip.trim([rng.randint(-5,5) for _ in range(n+1)])
def powers(x,i):
    return x**i if i else R.one
def unit(p):
    return S.from_dict({(i,):v for i,v in enumerate(p) if v})
def hom(f,n,d,k):
    return sum((c*powers(n,i)*powers(d,k-i) for i,c in enumerate(f)),R.zero)
def same_roots(a,b):
    if not a or not b:return not a and not b
    return a.set_ring(S).sqf_part().monic()==b.set_ring(S).sqf_part().monic()
def arithmetic():
    tries=400
    for j in range(tries):
        f=draw(rng.randrange(1,8))
        g=draw(rng.randrange(1,6)) or (1,)
        if j%3==0:f=ip.mul(f,ip.mul(g,g))
        F,G=map(to_R,(f,g))
        p=unit(f).rem(unit(g))
        q=unit(ip.prem(f,g))
        if p:
            assert q and p.monic()==q.monic() and p.LC*q.LC>0
        else:assert not q
        assert unit(ip.pgcd(f,g)).monic()==unit(f).gcd(unit(g)).monic()
        if f:
            assert same_roots(to_R(ip.sqfree(f)),F)
            real=sp.Poly(F.as_expr(),sp.Symbol('x')).count_roots()>0
            assert bool(real)==ip.has_real(f)
        a,b=draw(2),draw(2)
        k=len(f)+rng.randrange(3)
        monic=draw(3)+(1,)
        Q=to_R(monic)
        H=hom(f,to_R(a),to_R(b),k)
        assert H==to_R(ip.hom(f,a,b,degree=k))
        assert H.rem(Q)==to_R(ip.hom(f,a,b,monic,k))
        pair=ip.compose((f,g),a,b,monic)
        for original,z in zip((f,g),pair):
            assert to_R(z)==hom(original,to_R(a),to_R(b),max(len(f),len(g))-1).rem(Q)
        # A repeated scalar polynomial with roots, plus a zero coordinate.
        t=ip.mul(g,g)
        row=(ip.mul(t,f),ip.mul(t,g),())
        X,Y,Z=map(to_R,ip.cancel(row))
        assert not Z and X*G==Y*F and X.gcd(Y).degree()==0
    print(f'{tries} polynomial tests passed.',flush=True)
def split_tests():
    factors=(x-1,x+2,x*x+1,2*x-3)
    pp={mask:from_R(sp.prod(factors[i] for i in range(4) if (mask>>i)&1))
         for mask in range(1,16)}
    for masks in product(range(1,16),repeat=3):
        events={}
        for j,m in enumerate(masks):events.setdefault(pp[m],[]).append(j)
        cells=rp.pieces(events)
        seen=0
        for p,indices in cells.items():
            z=to_R(p)
            assert z.degree()>0
            for j,f in enumerate(factors):
                if not z.rem(f):
                    bit=1<<j
                    assert not (seen&bit)
                    seen|=bit
                    assert sorted(indices)==[i for i,m in enumerate(masks) if m&bit]
                    z=z.exquo(f)
            assert z==R.one
        assert seen==masks[0]|masks[1]|masks[2]
    print('3375 three-event overlaps passed, including repeated sets, real and nonreal disjoint factors.',flush=True)
def marks():
    count=0
    for C in rp.load_charts():
        H=to_R(C.P)
        mod=lambda p:p.rem(H) if H else p
        for r in rp.V:
            A=rp.Mark(C,r)
            a,b,c,d=A.frame[:4]
            raw=((A.D[a,d],A.D[c,b]),(A.D[d,b],A.D[a,c]))
            n,e=[mod(to_R(u)*to_R(v)) for u,v in raw]
            k=max(map(len,A.inv))-1
            u,v=[mod(hom(t,n,e,k)) for t in A.inv]
            assert not mod(u-v*x)
            if H:
                assert v.gcd(H).degree()==0
            else:
                bad=to_R(C.bad)
                assert v and v.sqf_part().gcd(bad).degree()==v.sqf_part().degree()
            coords=A.normalize(A.frame)
            for j in A.idx:
                for l in A.G[j]:
                    U,V,W=map(to_R,coords[l])
                    pivot=U if j!=b else V
                    assert pivot
                    if H:assert pivot.gcd(H).degree()==0
                    else:
                        assert pivot.sqf_part().gcd(bad).degree()==pivot.sqf_part().degree()
                    if j not in (a,b,c):
                        N=to_R(A.D[a,j])*to_R(A.D[c,b])
                        E=to_R(A.D[j,b])*to_R(A.D[a,c])
                        assert not mod(V*E-U*N)
            count+=1
    assert count==204
    print('204 marked configurations passed inverse and pivot checks on raw, uncancelled ratios.',flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled.')
    arithmetic()
    split_tests()
    marks()
