# SPDX-License-Identifier: MIT
"""Small exact univariate arithmetic for the independent projection check.
Polynomials are integer tuples in increasing degree. () is zero.
No arithmetic from the chart search or from a CAS is used.
"""
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm
import re

Z, O, X = (), (1,), (0,1)

def trim(v):
    while v and not v[-1]:
        v.pop()
    return tuple(v)

def parse(s):
    # Strictly consume each signed monomial in the input file.
    s=s.replace(' ','')
    a=[]
    for m in re.finditer(r'[+-]?[^+-]+',s):
        h=m[0]
        if not re.fullmatch(r'[+-]?(?:[0-9]+|(?:[0-9]+\*)?t(?:\*\*[0-9]+)?)',h):
            raise ValueError(h)
        atom=h.lstrip('+-')
        if 't' in atom:
            coeff,power=atom.split('t')
            k=int(power[2:] or '1')
            c=int(coeff.rstrip('*') or '1')
        else:
            k,c=0,int(atom)
        while len(a)<=k:
            a.append(0)
        a[k]+=(-c if h[0]=='-' else c)
    assert s and ''.join(m[0] for m in re.finditer(r'[+-]?[^+-]+',s))==s
    return trim(a)

def scale(f,n):
    if n==1:return f
    if n==0:return Z
    return tuple(n*x for x in f)

def add(f,g):
    if len(f)<len(g):f,g=g,f
    if not g:return f
    a=list(f)
    for j,c in enumerate(g):a[j]+=c
    return trim(a)

def sub(f,g):
    if not g:return f
    if f==g:return Z
    a=list(f)+[0]*max(0,len(g)-len(f))
    for j,c in enumerate(g):a[j]-=c
    return trim(a)

def mul(f,g):
    if not f or not g:return Z
    if len(f)==1:return scale(g,f[0])
    if len(g)==1:return scale(f,g[0])
    a=[0]*(len(f)+len(g)-1)
    for i,c in enumerate(f):
        if c:
            for j,d in enumerate(g):
                a[i+j]+=c*d
    return trim(a)

def prim(f,positive=True):
    if not f:return f
    c=gcd(*f)
    if positive and f[-1]<0:c=-c
    return f if c==1 else tuple(x//c for x in f)

def quotient(f,g):
    assert g
    if not f or g==O:return f
    k=len(f)-len(g)
    assert k>=0
    q=[0]*(k+1)
    r=list(f)
    for i in range(k,-1,-1):
        q[i],rem=divmod(r[i+len(g)-1],g[-1])
        assert not rem
        for j,v in enumerate(g):r[i+j]-=q[i]*v
    assert not any(r)
    return tuple(q)

def rem(f,g):
    """Ordinary monic remainder. The zero modulus means no reduction."""
    if not g or len(f)<len(g):return f
    assert g[-1]==1
    r=list(f)
    for i in range(len(f)-len(g),-1,-1):
        d=r.pop()
        if d:
            for j,c in enumerate(g[:-1]):r[i+j]-=d*c
    return trim(r)

def prem(f,g):
    """A positive rational multiple of the ordinary remainder."""
    assert g
    if g[-1]==1:return rem(f,g)
    if g[-1]<0:g=scale(g,-1)
    while len(f)>=len(g):
        f=sub(scale(f,g[-1]),(0,)*(len(f)-len(g))+scale(g,f[-1]))
        f=prim(f,False)
    return f

@lru_cache(maxsize=65536)
def pgcd(f,g):
    while g:
        if len(g)==1:return O
        f,g=g,prem(f,g)
    return prim(f)

def derivative(f):
    return tuple(i*f[i] for i in range(1,len(f)))

@lru_cache(maxsize=32768)
def sqfree(f):
    assert f
    return prim(quotient(f,pgcd(f,derivative(f))))

@lru_cache(maxsize=32768)
def has_real(f):
    """Sturm variation difference at negative and positive infinity."""
    if not f:return True
    if len(f)==1:return False
    if len(f)==2:return True
    p=sqfree(f)
    q=derivative(p)
    minus=[]; plus=[]
    while p:
        plus.append(p[-1]>0)
        minus.append(plus[-1] if len(p)%2 else not plus[-1])
        p,q=q,scale(prem(p,q),-1) if q else Z
    def variations(a):
        return sum(x!=y for x,y in zip(a,a[1:]))
    v=variations(minus)-variations(plus)
    assert v>=0
    return v>0

def hom(f,n,d,mod=Z,degree=None):
    # d^k * f(n/d), k equal to degree unless padded.
    if not f:return Z
    k=len(f)-1 if degree is None else degree
    assert k>=len(f)-1
    a=(f[-1],); b=O
    for c in reversed(f[:-1]):
        b=rem(mul(b,d),mod)
        a=rem(add(mul(a,n),scale(b,c)),mod)
    for _ in range(k+1-len(f)):a=rem(mul(a,d),mod)
    return a

def cancel(row):
    """Divide homogeneous coordinates by their common polynomial and content."""
    assert any(row)
    g=Z
    for f in row:
        g=pgcd(g,f)
        if g==O:break
    row=tuple(quotient(f,g) for f in row)
    d=gcd(*(v for f in row for v in f))
    if next(f for f in reversed(row) if f)[-1]<0:d=-d
    return row if d==1 else tuple(tuple(c//d for c in f) for f in row)

def compose(pair,n,d,mod=Z):
    u,v=pair
    k=max(len(u),len(v))-1
    return hom(u,n,d,mod,k),hom(v,n,d,mod,k)

def det2(a,b,c,d):
    return sub(mul(a,d),mul(b,c))

def det3(a,b,c):
    x,y,z=a
    u,v,w=b
    l,m,n=c
    return add(sub(mul(x,det2(v,w,m,n)),mul(y,det2(u,w,l,n))),mul(z,det2(u,v,l,m)))

def inverse_ratio(n,d,P):
    """Find polynomials A,B with A(n/d)/B(n/d) = t on the chart.
    Only the final identity and denominator check certify this change."""
    if not P:
        if max(len(n),len(d))!=2:return None
        n0,n1=(n+(0,))[:2]
        d0,d1=(d+(0,))[:2]
        if n0*d1==n1*d0:return None
        A,B=trim([-n0,d0]),trim([n1,-d1])
    else:
        # Solve d^(k-1) t = sum c_i n^i d^(k-1-i) mod P.
        k=len(P)-1
        cols=[hom((0,)*i+O,n,d,P,k-1) for i in range(k)]
        cols.append(rem(mul(X,cols[0]),P))
        rows=[[Fraction(f[i] if i<len(f) else 0) for f in cols] for i in range(k)]
        for j in range(k):
            pivot=next((i for i in range(j,k) if rows[i][j]),None)
            if pivot is None:return None
            rows[j],rows[pivot]=rows[pivot],rows[j]
            rows[j]=[u/rows[j][j] for u in rows[j]]
            for i in range(k):
                if i!=j:
                    rows[i]=[u-v*rows[i][j] for u,v in zip(rows[i],rows[j])]
        scale0=lcm(*(x[-1].denominator for x in rows))
        A,B=trim([int(x[-1]*scale0) for x in rows]),(scale0,)
    u,v=compose((A,B),n,d,P)
    assert v and not rem(sub(u,mul(X,v)),P)
    if P:assert pgcd(v,P)==O and pgcd(d,P)==O
    else:assert len(v)==1
    return A,B

