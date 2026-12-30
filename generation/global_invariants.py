# SPDX-License-Identifier: MIT
"""Estimate savings from symmetry tests for the mixed branch."""
from integer_poly import O,Z,add,sub,mul,rem,pgcd,scale
import sources_tail as S
from itertools import permutations
from math import gcd
from collections import Counter

def elementary(v,P):
    e=[O]
    for x,y in v:
        m=[mul(y,p) for p in e]+[Z]
        for j,p in enumerate(e):m[j+1]=add(m[j+1],mul(p,x))
        e=[rem(p,P) for p in m]
    return e

def model_frame(A,seq):
    a,b,c=seq
    return (a,b,c) if A.size==6 else (b,a,c)

def signatures(A,seq):
    a,b,c=model_frame(A,seq)
    inds=[k for k in A.idx if k not in seq]
    if not A.P:
        return elementary([A.ratio(b,a,c,k) for k in inds],Z)
    D=A.D
    pairs=[(rem(mul(D[k,b],D[c,a]),A.P),rem(mul(D[k,a],D[c,b]),A.P)) for k in inds]
    assert all(pgcd(x,A.P)==O and pgcd(y,A.P)==O for x,y in pairs)
    return elementary(pairs,A.P)

def frames(A):
    if A.size==6:return [(0,i,j) for i,j in permutations(range(1,6),2)]
    f=[i for i in A.idx if A.shape[i]==(1 if A.size==7 else 2)]
    assert len(f)==3
    return list(permutations(f))

def powers(v,weight):
    def rec(l,budget):
        if l==len(v):
            if not budget:yield ()
            return
        for i in range(budget//v[l]+1):
            for w in rec(l+1,budget-v[l]*i):yield (i,)+w
    return rec(0,weight)

def monomial(e,w,P):
    x=O
    for v,n in zip(e,w):
        for _ in range(n):x=rem(mul(v,x),P)
    return x

def relations(e,weights,d):
    W=list(powers(weights,d))
    basis={}
    for i,w in enumerate(W):
        f=monomial(e,w,Z)
        a=(0,)*i+(1,)
        while f:
            j=len(f)-1
            if j not in basis:
                basis[j]=f,a
                break
            x,y=basis[j]
            c=f[-1]
            z=x[-1]
            f=sub(scale(f,z),scale(x,c))
            a=sub(scale(a,z),scale(y,c))
            g=gcd(*f,*a)
            if g>1:
                f=tuple(x//g for x in f)
                a=tuple(x//g for x in a)
        if not f:yield [(u,v) for u,v in zip(W,a) if v]

def evaltest(e,rel,P):
    r=Z
    for w,m in rel:r=add(r,scale(monomial(e,w,P),m))
    return pgcd(P,r)==O

def proposals():
    marks=S.marks()
    for i,A in enumerate(marks[:10]):
        alts=[]
        for fa in frames(A):
            e=signatures(A,fa)
            w=(1,)*len(e)
            for d in range(1,5):
                rs=list(relations(e,w,d))
                if rs:
                    for rel in rs:
                        alts.append((d,len(rel),max(abs(a) for _,a in rel),fa,rel))
                    break
        d,_,_,fa,rel=min(alts)
        yield i,A,d,fa,rel

def test():
    from math import factorial
    from pathlib import Path
    import json
    from recheck_pairs import orders
    data=[r for r in map(json.loads,Path("sources_pairs.jsonl").read_text('ascii').splitlines()) if r["kind"]=="FD"]
    cache={}
    confirmed=set()
    M=S.marks()
    counts=Counter()
    for i,A,d,fa,rel in proposals():
        frame=tuple(A.frame.index(x) for x in fa)
        left=tuple(j for j in range(A.size) if j not in frame)
        tests=alive=0
        admissible=set()
        for j,B in enumerate(M[10:],10):
            if B.shape!=A.shape:continue
            for fb in frames(B):
                tests+=1
                if (j,fb) not in cache:cache[j,fb]=signatures(B,fb)
                if not evaltest(cache[j,fb],rel,B.P):
                    alive+=1
                    admissible.add((j,fb))
            sigma_to_frames=Counter(tuple(seq[k] for k in frame) for seq in orders(B.shape,A.pattern))
            assert sigma_to_frames=={fb:factorial(len(left)) for fb in frames(B)}
        for r in data:
            if r['i']!=i:continue
            j=r['j']
            f=tuple(M[j].frame[r['sigma'][k]] for k in frame)
            assert (j,f) in admissible
            confirmed.add(r['index'])
        counts['frames']+=tests
        counts['perms']+=tests*factorial(len(left))
        counts['frames_kept']+=alive
        counts['perms_kept']+=alive*factorial(len(left))
        print(i,A.id,'frame in Model.blocks',model_frame(A,frame),'degree',d,'terms',len(rel),'trials',tests,'survive',alive)
    print(dict(counts))
    print('Distinct right frame evaluations',len(cache))
    assert len(cache)==1426
    assert len(confirmed)==85
    print("All 85 listed direction permutations retained.")
    assert counts=={'frames':6812,'perms':59592,'frames_kept':104,'perms_kept':912}
if __name__=='__main__':test()

