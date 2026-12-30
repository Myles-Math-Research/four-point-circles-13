# SPDX-License-Identifier: MIT
"""Polynomial identities for rejecting candidate 12-point projective tables.

A row p with multipliers w, (c,i,j) records
    c*x^i*y^j*p = sum(w[r]*E[r]).
Normalizing by a common monomial or integer updates the multipliers explicitly.
The final certificate is verified from scratch before serialization.
"""
from audit_replay import (I,V,combine,mul,primitive,chart,cross,dot,plan,
                          load,reduce_row,basis,heappop,heappush)
from pathlib import Path
from math import gcd,lcm
from collections import Counter
from dataclasses import dataclass
import sys,time

def shift(q,c,i,j):
    return {(a+i,b+j):c*v for (a,b),v in q.items()}
@dataclass
class Row:
    p:dict
    w:list
    D:tuple=(1,0,0)
    def normalize(self,sat):
        if not self.p:return self
        a=primitive(self.p,sat)
        i,j=max(self.p)
        k,l=max(a)
        c,u,v=self.D
        s=self.p[i,j]//a[k,l]
        if s<0:self.w=[shift(h,-1,0,0) for h in self.w]
        c,u,v=c*abs(s),u+i-k,v+j-l
        terms=[(e,f,z) for h in self.w for (e,f),z in h.items()]
        r=gcd(c,*(z for e,f,z in terms))
        x=min([u]+[e for e,f,z in terms])
        y=min([v]+[f for e,f,z in terms])
        if r!=1 or x or y:
            self.w=[{(e-x,f-y):z//r for (e,f),z in h.items()} for h in self.w]
        self.p=a
        self.D=(c//r,u-x,v-y)
        return self
    def minus(self,b,r,s,m=0,n=0,i=0,j=0):
        c,u,v=self.D
        d,w,z=b.D
        p=combine(shift(self.p,r,m,n),b.p,1,s,i,j)
        a=max(0,u-m,w-i)
        h=max(0,v-n,z-j)
        g=lcm(c,d)
        ww=[combine(shift(t,r*(g//c),a+m-u,h+n-v),q,1,s*(g//d),a+i-w,h+j-z)
            for t,q in zip(self.w,b.w)]
        return Row(p,ww,(g,a,h))
    def reduce(self,B,sat=True):
        while True:
            for m,n in sorted(self.p,reverse=True):
                step=next((b for b in B if m>=max(b.p)[0] and n>=max(b.p)[1]),None)
                if step is None:continue
                i,j=max(step.p)
                self=self.minus(step,step.p[i,j],-self.p[m,n],i=m-i,j=n-j).normalize(False)
                break
            else:return self.normalize(sat)
def tracked(E):
    B=[]
    pending=[]
    def push(r):
        r=r.normalize(True).reduce(B)
        if not r.p:return
        m,n=max(r.p)
        for k,q in enumerate(B):
            i,j=max(q.p)
            if min(m,i)+min(n,j)>0:
                heappush(pending,(max(m,i)+max(n,j),len(B),k))
        B.append(r)
    for idx in sorted(range(len(E)),key=lambda i:(max(E[i]),len(E[i]))):
        push(Row(E[idx],[I if i==idx else {} for i in range(len(E))]))
        if B and B[-1].p==I:return [B[-1]]
    while pending:
        _,idx,jdx=heappop(pending)
        p,q=B[idx],B[jdx]
        m,n=max(p.p)
        i,j=max(q.p)
        push(p.minus(q,q.p[i,j],-p.p[m,n],max(0,i-m),max(0,j-n),max(0,m-i),max(0,n-j)))
        if B and B[-1].p==I:return [B[-1]]
    H=[]
    for p in sorted(B,key=lambda p:(max(p.p),len(p.p))):
        q=p.reduce(H)
        if q.p:H.append(q)
    return H
def check(D,w,E,t):
    c,i,j=D
    r=shift(t,c,i,j)
    assert c>0 and min(i,j)>=0 and len(w)==len(E)
    for f,h in zip(w,E):
        assert all(min(idx)>=0 for idx in f)
        r=combine(r,mul(f,h),1,-1)
    assert not r,r
def build(H):
    s,P,E=chart(H)
    B=tracked(E)
    assert [v.p for v in B]==basis(E)
    if B and B[0].p==I:
        r=B[0]
        check(r.D,r.w,E,I)
        return None,r.D,r.w
    for a,b,c in H:
        u=cross(P[a],P[b])
        for i in V:
            if i in (a,b,c):continue
            target=dot(u,P[i])
            if reduce_row(target,[p.p for p in B],False):continue
            C=[Row(m.p,m.w+[{}],m.D) for m in B]
            r=Row(target,[{} for _ in E]+[I]).reduce(C,False)
            assert not r.p and len(r.w[-1])==1
            ((e,f),z),=r.w[-1].items()
            D=(abs(z),e,f)
            w=[shift(h,-1 if z>0 else 1,0,0) for h in r.w[:-1]]
            check(D,w,E,target)
            return (a,b,c,i),D,w
    return None
def tables(n,allcases):
    keep=set(map(int,Path(f'orchard{n}.orientation.keep').read_text().split()))
    for k,H in load(n):
        if allcases or k in keep:yield k,H
def test(allcases):
    start=time.monotonic()
    reasons=Counter()
    maxs=Counter()
    for n in (20,19,18):
        for k,H in tables(n,allcases):
            t=build(H)
            if t is None:
                reasons[n,'other']+=1
                continue
            target,D,w=t
            reasons[n,'nondet' if target else 'unit']+=1
            maxs['c']=max(maxs['c'],D[0])
            maxs['pow']=max(maxs['pow'],D[1],D[2])
            maxs['terms']=max(maxs['terms'],sum(map(len,w)))
            for h in w:
                for (i,j),z in h.items():
                    maxs['deg']=max(maxs['deg'],i,j)
                    maxs['mult']=max(maxs['mult'],abs(z))
    print(reasons,maxs,time.monotonic()-start)
if __name__=='__main__':test('--all' in sys.argv)
