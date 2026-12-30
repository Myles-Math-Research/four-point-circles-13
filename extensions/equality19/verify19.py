# SPDX-License-Identifier: MIT
"""Exact, standard-library certificate checker for the degree-19 exclusion.
The named 19-line coordinate classification and global conditional pair bound
are the mathematical inputs. See README.md. No floating point or LP is used here.
"""

from itertools import combinations as C
from pathlib import Path
from fractions import Fraction
import itertools, collections,json
HERE=Path(__file__).resolve().parent
COORDINATES=HERE/'audit19_exact.jsonl'
N=list(range(12));T=list(C(N,3));Q=list(C(N,4))
def trim(p):
    z=list(p)
    while z and z[-1]==0:z.pop()
    return tuple(z)
def add(*polys):
    return trim([sum(u) for u in itertools.zip_longest(*polys,fillvalue=0)])
def neg(x):return tuple(-v for v in x)
def mul(f,g):
    v=[0]*(len(f)+len(g))
    for i,a in enumerate(f):
        for j,b in enumerate(g):v[i+j]+=a*b
    return trim(v)
def div(f,g):
    z=list(f); q=[0]*max(0,len(f)-len(g)+1)
    while len(z)>=len(g):
        if z[-1]%g[-1]:return None
        i=len(z)-len(g);a=z[-1]//g[-1];q[i]=a
        for b,c in enumerate(g):z[i+b]-=a*c
        z=list(trim(z))
    if not z:return tuple(q)
def expr(s):
    import ast
    def at(x):
        if isinstance(x,ast.Constant) and isinstance(x.value,int):return trim([x.value])
        if isinstance(x,ast.Name) and x.id=='t':return (0,1)
        if isinstance(x,ast.UnaryOp) and isinstance(x.op,ast.USub):return neg(at(x.operand))
        if isinstance(x,ast.BinOp):
            if isinstance(x.op,ast.Pow):
                assert isinstance(x.right,ast.Constant) and 0<=x.right.value<=6
                a=(1,)
                for _ in range(x.right.value):a=mul(a,at(x.left))
                return a
            a,b=at(x.left),at(x.right)
            if isinstance(x.op,ast.Mult):return mul(a,b)
            if isinstance(x.op,ast.Add):return add(a,b)
            if isinstance(x.op,ast.Sub):return add(a,neg(b))
        raise ValueError
    return at(ast.parse(s,mode='eval').body)
def minor(A,B,C):
    a,b,c=A;d,e,f=B;x,y,z=C
    def mm(a,b,c):return mul(mul(a,b),c)
    return add(mm(a,e,z),mm(b,f,x),mm(c,d,y),neg(mm(c,e,x)),neg(mm(b,d,z)),neg(mm(a,f,y)))
def sign(v):return int(v>0)-int(v<0)
def fixed(p,eps):
    a=b=0
    for v in reversed(p):a,b=v-2*b,a+4*b
    c,d=a+2*b,eps*b
    return sign(c) if c*c>2*d*d else sign(d)
def value(p,t):
    a=0
    for v in reversed(p):a=a*t+v
    return a
def cells(a):
    col=[t for t in T if not a[t]]
    assert len(col)==19 and len(set(p for t in col for p in C(t,2)))==57
    chi={q:tuple(a[q[:j]+q[j+1:]]*(-1)**j for j in range(4)) for q in Q}
    bad=set()
    for q,x in chi.items():
        block=sum(1<<i for i,w in zip(q,x) if w)
        pos=sum(1<<i for i,w in zip(q,x) if w>0)
        bad.add((block,pos));bad.add((block,block^pos))
    cs=[]
    for m in range(2048):
        if not any(m&block==u for block,u in bad):
            cs.append([-1 if (m>>i)&1 else 1 for i in N])
    assert len(cs)==48
    return a,cs,col,chi
def samples(m):
    dat=json.loads(COORDINATES.read_text().splitlines()[m])
    assert dat['id']==[238,488,491][m]
    P=[tuple(expr(u) for u in row) for row in dat['pts']]
    D={q:minor(*[P[i] for i in q]) for q in T}
    if m==0:
        assert dat['eq']==['t**2 - 4*t + 2']
        return [cells({q:fixed(w,s) for q,w in D.items()}) for s in [-1,1]]
    assert not dat['eq']
    roots=([-2,-1,0] if m==1 else [-2,-1,Fraction(-1,2),0,1])
    factors=[(-u.numerator,u.denominator) for u in roots]+[(2,2,1),(1,1,1)]
    for v in D.values():
        if not v:continue
        for ff in factors:
            while (r:=div(v,ff)) is not None:v=r
        assert len(v)==1
    assert sum(not v for v in D.values())==19
    assert all(sum(not value(v,t) for v in D.values())>19 for t in roots)
    points=[roots[0]-1]+[Fraction(a+b,2) for a,b in zip(roots,roots[1:])]+[roots[-1]+1]
    return [cells({q:sign(value(v,t)) for q,v in D.items()}) for t in points]

def autos(L):
    edge={frozenset([u,v]):x for t in L for u,v,x in itertools.permutations(t)}
    deg=[sum(i in t for t in L) for i in N]
    def extend(f):
        if len(f)==12:
            if {tuple(sorted(f[i] for i in t)) for t in L}==set(L):
                yield tuple(f[i] for i in N)
            return
        def opts(i):
            for j in set(N)-set(f.values()):
                if deg[i]!=deg[j]:continue
                for u,v in f.items():
                    r=edge.get(frozenset([i,u]));z=edge.get(frozenset([j,v]))
                    if (r is None)!=(z is None) or (r in f and f[r]!=z):break
                else:yield j
        _,i,J=min((len(j),i,j) for i in N if i not in f for j in [list(opts(i))])
        for j in J:yield from extend({**f,i:j})
    return list(extend({}))
def parity(a,b,c):
    return 1 if (a-b)*(b-c)*(c-a)>0 else -1
def alternating(a):
    return {(i,j,k):parity(i,j,k)*w for t,w in a.items() for i,j,k in itertools.permutations(t)}
def classes(samples):
    AUT=autos(samples[0][2])
    assert all(c[2]==samples[0][2] for c in samples)
    rep={};allc=collections.Counter()
    for idx,(signs,cs,col,chi) in enumerate(samples):
        A=alternating(signs)
        for j,g in enumerate(cs):
            signs2={(i,k,r):v*g[i]*g[k]*g[r] for (i,k,r),v in A.items()}
            sg=tuple(signs2[t] for t in T)
            if sg not in rep:
                for p in AUT:
                    pv=tuple(signs2[p[a],p[b],p[c]] for a,b,c in T)
                    rep[pv]=rep[tuple(-z for z in pv)]=(idx,j)
            allc[rep[sg]]+=1
    return allc

def mods(S,relabel):
    prime=10009; u=4421
    assert (u*u-4*u+2)%prime==0
    dat=json.loads(COORDINATES.read_text().splitlines()[0])
    assert dat['id']==238 and dat['eq']==['t**2 - 4*t + 2']
    Q=[tuple(value(expr(s),u) for s in r) for r in dat['pts']]
    def d(a,b,c):
        x,y,z=Q[relabel[a]]; r,s,t=Q[relabel[b]]; i,j,k=Q[relabel[c]]
        return x*(s*k-t*j)+y*(t*i-r*k)+z*(r*j-s*i)
    out=[]
    for q in S:
        v=[0]*12
        for k,j in enumerate(q):v[j]=(-1)**k*d(*(q[:k]+q[k+1:]))%prime
        out.append(v)
    return out
def independent(mats,selected):
    bas={};idx=[]
    for label in selected:
        r=mats[label].copy()
        for i in sorted(bas):
            if r[i]:r=[(v-a*r[i])%10009 for v,a in zip(r,bas[i])]
        pivot=next((i for i in range(12) if r[i]),None)
        if pivot is not None:
            q=pow(r[pivot],-1,10009)
            bas[pivot]=[(q*v)%10009 for v in r]
            idx.append(label)
            if len(idx)==9:break
    return idx

def geometries(g,chi):
    # Each row of the dependence relation has both a positive and a negative side.
    # A one-against-two or one-against-three circuit forces power signs.
    circuits=set();candidates=[]
    for q,cofactor in chi.items():
        a=sum(1<<i for i,x in zip(q,cofactor) if x*g[i]>0)
        b=sum(1<<i for i,x in zip(q,cofactor) if x*g[i]<0)
        assert a and b
        circuits.add((a,b));circuits.add((b,a))
        if a.bit_count()==b.bit_count()==2:
            candidates.append(q)
    circs=sorted(circuits)
    # For each subset of 12 labels, bitsets of all circuit sides inside that subset.
    n=len(circs)
    full=(1<<n)-1
    def subsets(j):
        omit=[sum((1<<i) for i,c in enumerate(circs) if not (c[j]>>k&1)) for k in N]
        B=[full]
        for z in omit:B+=[y&z for y in B]
        return B[::-1]
    pos=subsets(0)
    negs=subsets(1)
    caps=[];forced=[]
    for q in candidates:
        a=sum(1<<k for k in q);caps.append(a)
        p=b=0
        for x,y in circs:
            if x.bit_count()!=1:continue
            # x represents a strict convex combination of the points in y.
            if not y&~a:b|=x
            u=y&~a
            if x&a and u.bit_count()==1:p|=u
        assert not(p&b or a&(p|b))
        forced.append((p,b))
    def impossible(i,j):
        q,r=caps[i],caps[j]
        z=q&r
        if z.bit_count()>=3:return True
        pi,ni=forced[i];pj,nj=forced[j]
        plus=(pi&(r|nj))|(q&nj)
        minus=(pj&(q|ni))|(r&ni)
        # Every circuit has at least three points and at most two can be common zeros.
        return bool(pos[plus|z]&negs[minus|z])
    E=[0]*len(candidates)
    for i in range(len(E)):
        for j in range(i):
            if impossible(i,j):E[i]|=1<<j;E[j]|=1<<i
    return candidates,E

def bits(x):
    while x:
        v=x&-x;yield v.bit_length()-1;x-=v

def verify(models):
    totals=collections.Counter()
    for m in range(3):
        cases=samples(m)
        counts=classes(cases)
        assert sum(counts.values())==48*len(cases)
        for (a,j),num in counts.items():
            _,C0,col,chi=cases[a]
            S,E=geometries(C0[j],chi)
            n=len(S)
            maxmask=(1<<n)-1
            caps=[17-sum(i in h for h in col) for i in N]
            assert sorted(caps)==9*[12]+3*[13]
            if m==0:
                aut=autos(col)
                assert len(aut)==2 and tuple(N) in aut
                mats=[mods(S,perm) for perm in aut]
            through=[sum(1<<k for k,q in enumerate(S) if j in q) for j in N]
            tag=f'{m}.{a}.{j}'
            def visit(node,mask,choice,bounds):
                assert node and mask and len(choice)<36
                if isinstance(node,list):
                    cover=[0]*n
                    cost=0
                    for clique,p,w in node:
                        assert type(clique)==type(p)==type(w)==int and p>0 and w>=0
                        assert clique>=0 and not (clique&~mask)
                        if w==1:
                            for k in bits(clique):
                                assert not (clique & ~((1<<k)|E[k]))
                        else:
                            assert any(w==bounds[k] and clique==(mask&through[k]) for k in N)
                        for k in bits(clique):cover[k]+=p
                        cost+=w*p
                    z=min(cover[k] for k in bits(mask))
                    assert z>0 and cost<(36-len(choice))*z
                    totals['weighted leaves']+=1
                    totals['inequalities']+=len(node)
                    return
                if node=={'rank':9}:
                    assert m==0 and all(len(independent(mat,choice))==9 for mat in mats)
                    totals['rank leaves']+=1
                    return
                assert set(node)=={'i','yes','no'}
                i=node['i']
                assert type(i)==int and 0<=i<n and (mask>>i)&1
                out=mask^(1<<i)
                totals['splits']+=1
                visit(node['no'],out,choice,bounds)
                visit(node['yes'],out&~E[i],choice+[i],[w-int(k in S[i]) for k,w in enumerate(bounds)])
            visit(models.pop(tag),maxmask,[],caps)
            totals['classes']+=1;totals['oriented charts']+=num
        print('model',[238,488,491][m],'verified',len(counts),'representatives and',sum(counts.values()),'charts',flush=True)
    assert not models
    print('verified',dict(totals))

if __name__=='__main__':
    if not __debug__:raise SystemExit("Run with assertions enabled.")
    verify(json.loads((HERE/'bound19.json').read_text()))
