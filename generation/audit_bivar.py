# SPDX-License-Identifier: MIT
"""Secondary elimination for two-parameter frame constructions."""
from audit_algebra import *
from sympy.polys.groebnertools import groebner
from sympy import QQ
RQ,A,B=ring('t,u',QQ)
def subst(P,v,num,den):
    # clear denominators separately for each homogeneous point
    global x,y
    for row in P:
        n=max(a.degree(v) for a in row)
        if n<0:
            yield (R1.zero,)*3
            continue
        def app(a):
            r=R1.zero
            for (i,j),z in a.items():
                if v==y:i,j=j,i
                r+=z*num**i*den**(n-i)*t**j
            return r
        yield tuple(map(app,row))
def two_case(ht,P,eq):
    if not eq:
        if lines_ok(ht,P):yield P,[]
        return
    g=reduce(lambda a,b:a.gcd(b),eq)
    if not g.is_ground:
        for h,pow in g.factor_list()[1]:
            q=h.set_ring(RQ)
            if lines_ok(ht,P,lambda v:v.set_ring(RQ).rem(q)):
                if h.degree(y)==1:
                    num=R1.from_dict({(i,):-z for (i,j),z in h.items() if j==0})
                    den=R1.from_dict({(i,):z for (i,j),z in h.items() if j==1})
                    # h is irreducible, hence its two coefficients have no common root.
                    assert num and den and num.gcd(den).is_ground
                    yield list(subst(P,y,num,den)),[]
                else:
                    yield P,[h]
    G=groebner([e.exquo(g) for e in eq],R2)
    if G[0].is_ground:return
    assert G[-1].degree(x)==0
    ueq=R1.from_dict({(j,):z for (i,j),z in G[-1].items()})
    for h,pow in ueq.factor_list()[1]:
        if h.degree()>1 and not Poly(h.as_expr()).count_roots():continue
        if h.degree()==1:
            num,den= -h.get((0,),0), h.LC
            if not num:continue # u=0 would duplicate a seed point
            P1=list(subst(P,y,R1(num),den))
            G1=[e for e,_,_ in subst([(a,R2.zero,R2.zero) for a in G],y,R1(num),den) if e]
            assert G1
            yield from one_case(ht,P1,G1)
            continue
        H=groebner(G+[R2.from_dict({(0,i):z for (i,),z in h.items()})],R2)
        while H[0].degree(x)>0 and all(i>=1 for i,j in H[0]):
            H=groebner([H[0].exquo(x)]+H[1:],R2)
        if H[0].is_ground:continue
        if H[0].degree(x)==1 and H[0].LM==(1,0):
            num=R1.from_dict({(j,):-z for (i,j),z in H[0].items() if i==0})
            if not num:continue
            den=H[0].LC
            P1=list(subst(P,x,num,den))
            yield from one_case(ht,P1,[h])
        else:
            print('EXCEPTION',H)
            yield P,H
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        c=Counter()
        start=time.monotonic()
        with open(f'audit{n}_bi.jsonl','w') as f:
            for k,ht in load(n):
                if plan(ht)[0]==1: continue
                R,P,eq=build(ht)
                assert R==R2
                before=c['real']
                for pp,s in two_case(ht,P,eq):
                    print('survive',n,k,s,flush=True)
                    save(n,k,pp,s,f)
                    c['real']+=1
                    c['deg',s[0].degree() if s else '*']+=1
                if before==c['real']:c['discard']+=1
                if k%100==0:print(n,k,c,time.monotonic()-start,flush=True)
        print(n,c,time.monotonic()-start)
