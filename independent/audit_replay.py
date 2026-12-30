# SPDX-License-Identifier: MIT
"""Integer-only necessary-condition replay of 12-point projective charts.

This module uses no computer-algebra library.  Every computed row is a
necessary equation, so neither termination nor completeness of a Groebner
basis algorithm is a premise of the exclusions.
"""
from audit_frame import plan,load,V
from collections import Counter
from itertools import combinations
from math import gcd
import json,time,sys
from pathlib import Path
from functools import reduce
from heapq import heappop, heappush
O={}
I={(0,0):1}
X={(1,0):1}
Y={(0,1):1}
def combine(a,b,r=1,s=1,i=0,j=0):
    q=a.copy() if r==1 else {k:v*r for k,v in a.items()}
    for (m,n),v in b.items():
        u=(m+i,n+j)
        c=q.get(u,0)+s*v
        if c:q[u]=c
        elif u in q:del q[u]
    return q
def mul(a,b):
    if not a or not b:return {}
    q={}
    for (m,n),c in a.items():
        for (i,j),d in b.items():
            u=(i+m,j+n)
            q[u]=q.get(u,0)+c*d
    return {u:c for u,c in q.items() if c}
def dot(a,b):
    return reduce(combine,(mul(x,y) for x,y in zip(a,b)))
def cross(a,b):
    return [combine(mul(a[i],b[j]),mul(a[j],b[i]),1,-1)
            for i,j in [(1,2),(2,0),(0,1)]]
def chart(ht):
    s,base,moves=plan(ht)
    a,b,c,d=base
    H={tuple(sorted(v)) for v in ht}
    assert len(H)==len(ht) and all(len(set(v))==3 for v in H)
    assert len({p for u in H for p in combinations(u,2)})==3*len(H)
    assert len(set(base))==4 and any(tuple(sorted((a,b,i))) in H and
        tuple(sorted((c,d,i))) in H for i in V)
    P={a:(I,O,O),b:(O,I,O),c:(O,O,I),d:(I,I,I)}
    used=set()
    params=[Y,X]
    for i,lines in moves:
        assert i not in P
        for j,k in lines[:2]:
            t=tuple(sorted((i,j,k)))
            assert t in H and j in P and k in P and t not in used
            used.add(t)
        if len(lines)==1:
            j,k=lines[0]
            r=params.pop()
            P[i]=[combine(x,mul(r,y)) for x,y in zip(P[j],P[k])]
        else:
            (j,k),(l,m)=lines[:2]
            P[i]=cross(cross(P[j],P[k]),cross(P[l],P[m]))
    assert len(params)==2-s and set(P)==set(V)
    equations=[dot(P[a],cross(P[b],P[c])) for a,b,c in sorted(H-used)]
    return s,P,[p for p in equations if p]
def primitive(p,saturate=True):
    if not p:return {}
    c=gcd(*p.values())*(1 if p[max(p)]>0 else -1)
    i=min(m for m,n in p) if saturate else 0
    j=min(n for m,n in p) if saturate else 0
    if i==j==0 and c==1:return p
    return {(m-i,n-j):v//c for (m,n),v in p.items()}
def reduce_row(p,rows,saturate=True):
    # Integer pseudo-division. Optional saturation by X,Y at the end.
    h=[(*max(b),b[max(b)],b) for b in rows if b]
    while True:
        moved=False
        for m,n in sorted(p,reverse=True):
            for i,j,c,b in h:
                if m>=i and n>=j:
                    p=primitive(combine(p,b,c,-p[m,n],m-i,n-j),False)
                    moved=True
                    break
            if moved:break
        if not moved:return primitive(p,saturate)
def basis(eq):
    B=[]
    queue=[]
    def push(r):
        p=reduce_row(primitive(r),B)
        if not p:return
        m,n=max(p)
        for k,q in enumerate(B):
            i,j=max(q)
            if min(m,i)+min(n,j)==0:continue
            heappush(queue,(max(m,i)+max(n,j),len(B),k))
        B.append(p)
    for p in sorted(eq,key=lambda p:(max(p),len(p))):
        push(p)
        if B and B[-1]==I:return [I]
    while queue:
        _,idx,jdx=heappop(queue)
        p,q=B[idx],B[jdx]
        m,n=max(p)
        i,j=max(q)
        r={(a+max(0,i-m),b+max(0,j-n)):v for (a,b),v in p.items()}
        push(combine(r,q,q[i,j],-p[m,n],max(0,m-i),max(0,n-j)))
        if B and B[-1]==I:return [I]
    # Retain a triangular list of necessary rows; no completeness assumption.
    H=[]
    for p in sorted(B,key=lambda p:(max(p),len(p))):
        q=reduce_row(p,H)
        if q:H.append(q)
    return H
def divexact(p,g):
    if not p:return {}
    r={}
    i,j=max(g)
    while p:
        m,n=max(p)
        if m<i or n<j or p[m,n]%g[i,j]:return None
        z=p[m,n]//g[i,j]
        r[m-i,n-j]=z
        p=combine(p,g,1,-z,m-i,n-j)
    return r
def split(B):
    for r in (Y,X):
        for k in (1,-1,2,-2):
            for p in B:
                if sum(max(p))<2:continue
                for c in (1,2):
                    g=combine(r,I,c,k)
                    a=divexact(p,g)
                    if a and a!=I:
                        assert mul(a,g)==p
                        return p,g,a
    return None
def forbidden(H,P,G):
    # Test point coincidences first, then a fourth point on an exact line.
    R={i:tuple(v for v in P[i]) for i in V}
    zero=lambda p:not reduce_row(p,G,False)
    for a,b in combinations(V,2):
        if all(zero(c) for c in cross(R[a],R[b])):return True
    for a,b,c in H:
        u=cross(R[a],R[b])
        for i in V:
            if i not in (a,b,c) and zero(dot(u,R[i])):return True
    return False
def halfline_test(p):
    # The remaining hard univariate exclusions are positive on each of
    # (-inf,0], [0,1/2], [1/2,1], [1,inf). Their Mobius transforms have
    # nonnegative coefficients and strictly positive constant term.
    from math import comb
    if not p or any(j for i,j in p):return False
    n=max(p)[0]
    if n not in (4,6) or p.get((0,0),0)<=0:return False
    if any((-1)**i*v<0 for (i,j),v in p.items()):return False
    for k in range(n+1):
        if sum(v*comb(i,k) for (i,_),v in p.items()) < int(k==0):return False
        for a,b in ((0,1),(1,2)):
            # (2+2z)^n p((a+bz)/(2+2z)), z>=0
            if sum(v*comb(i,l)*a**(i-l)*b**l*comb(n-i,k-l)*2**(n-i)
                   for (i,j),v in p.items() for l in range(min(i,k)+1)) < int(k==0):return False
    return True
def forced_extra(ht,P,G):
    # A further triple is impossible at the specified exact level unless
    # a fourth point lies on it. Prove all such fourth points impossible.
    H=set(ht)
    occupied={p for t in H for p in combinations(t,2)}
    for a,b,c in combinations(V,3):
        if (a,b,c) in H:continue
        if any(e in occupied for e in [(a,b),(b,c),(a,c)]):continue
        z=cross(P[a],P[b])
        if reduce_row(dot(z,P[c]),G,False):continue
        for d in V:
            if d in (a,b,c):continue
            if any(tuple(sorted((d,i))) in occupied for i in (a,b,c)):continue
            eq=dot(z,P[d])
            G1=basis(G+([eq] if eq else []))
            if not any(no_real_root(g) for g in G1) and not forbidden(ht,P,G1):break
        else:return True
    return False
def no_real_root(p):
    if halfline_test(p):return True
    # Every active variable is nonzero, so a sum of positive even
    # monomials is strictly positive. A quadratic may have negative discriminant.
    if not p:return False
    if all(c>0 and i%2==0 and j%2==0 for (i,j),c in p.items()):return True
    for v in (X,Y):
        i,j=max(v)
        if set(p)<={(0,0),(i,j),(2*i,2*j)} and 4*p.get((0,0),0)*p.get((2*i,2*j),0)>p.get((i,j),0)**2:
            return True
    return False
def leaves(ht,P,G):
    if any(no_real_root(p) for p in G):return
    s=split(G)
    if s:
        p,q,r=s
        res=[v for v in G if v!=p]
        yield from leaves(ht,P,basis(res+[q]))
        if q!=r:yield from leaves(ht,P,basis(res+[r]))
        return
    if not forbidden(ht,P,G) and not forced_extra(ht,P,G):yield G
def parse(s,param):
    # Accept the exact common format generated by audit_algebra.py.
    import re
    parts=re.findall(r'([+-]?)([0-9]+)?(\*?t(?:\*\*[0-9]+)?)?',s.replace(' ',''))
    p={}
    for sign,num,t in parts:
        if not num and not t:continue
        i=(int(t.split('**')[1]) if '**' in t else 1) if t else 0
        idx=(i,0) if param=='x' else (0,i)
        p[idx]=p.get(idx,0)+(-1 if sign=='-' else 1)*int(num or 1)
    # Re-serialize the actual parsed polynomial; no ignored or ambiguous input.
    parts=[]
    for k in sorted(p,reverse=True):
        c=p[k]
        if not c:continue
        d=sum(k)
        term=(str(abs(c)) if d==0 or abs(c)!=1 else '')
        if d:term+=('*' if term else '')+'t'+('**'+str(d) if d>1 else '')
        parts.append(('-' if c<0 else ('+' if parts else ''))+term)
    assert (''.join(parts) or '0')==s.replace(' ','')
    return {k:c for k,c in p.items() if c}
def check_map(d,P,G,param):
    zero=lambda p:not reduce_row(p,G,False)
    h=[parse(s,param) for s in d['eq']]
    if not all(zero(p) for p in h):return False
    if len(d['pts'])!=12:return False
    for i,row in enumerate(d['pts']):
        if len(row)!=3:return False
        q=[parse(s,param) for s in row]
        if not all(zero(p) for p in cross(P[i],q)):return False
        if q==list(P[i]):continue
        if I in basis([v for v in h+q if v]):continue
        # In the remaining rational parametrization the scale is a
        # power of a strictly positive quadratic.
        scale={(2,0):2,(1,0):2,(0,0):1}
        assert no_real_root(scale)
        a=list(P[i])
        for k in range(10):
            if all(zero(combine(r,s,1,-1)) for r,s in zip(a,q)):break
            a=[mul(r,scale) for r in a]
        else:return False
    return True
def replay(n):
    start=time.monotonic()
    counts=Counter()
    js=[json.loads(v) for v in Path(f'audit{n}_exact.jsonl').read_text().splitlines()]
    D={d['id']:d for d in js}
    assert len(D)==len(js) and all(d['n']==n for d in js)
    seen=set()
    for k,h in load(n):
        assert len(h)==n and all(tuple(sorted(t))==t and all(i in V for i in t) for t in h)
        s,P,E=chart(h)
        B=basis(E)
        for G in leaves(h,P,B):
            assert k in D,(k,G)
            assert any(check_map(D[k],P,G,z) for z in ('x','y')[:s]),(k,G)
            seen.add(k)
            counts[s]+=1
    assert k=={18:9805,19:511,20:5}[n] and seen==set(D)
    print(f'level {n}, checked {k} packings, {len(D)} exact families, {dict(counts)} leaves, {time.monotonic()-start:.2f}s',flush=True)
def negative_test():
    n,k=19,238
    H=dict(load(n))[k]
    s,P,E=chart(H)
    G,=leaves(H,P,basis(E))
    d,=[j for j in map(json.loads,Path('audit19_exact.jsonl').read_text().splitlines()) if j['id']==k]
    assert s==1 and check_map(d,P,G,'x')
    assert not check_map(dict(d,eq=['t**2 - 4*t + 3']),P,G,'x')
    assert not check_map(dict(d,pts=d['pts'][:-1]),P,G,'x')
    assert not check_map(dict(d,pts=[['0','0','0']]+d['pts'][1:]),P,G,'x')
    print('Rejected a modified polynomial, a missing point and a zero row.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('This checker requires assertions. Do not use -O.')
    if '--negative' in sys.argv:
        negative_test()
        sys.exit()
    for n in map(int,sys.argv[1:] or (20,19,18)):replay(n)
