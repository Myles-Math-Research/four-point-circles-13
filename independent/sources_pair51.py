# SPDX-License-Identifier: MIT
"""Independent quadric test on records with at least 52 four-point planes.

Requires Python 3.10+, SymPy, sources_pair51.lean, compat_records.jsonl,
audit{18,19}_exact.jsonl. No imported Sage code.
Completeness of the list of records is the separate compatibility argument.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from hashlib import sha256
from pathlib import Path
import json
import re

from sympy import Poly, QQ, Symbol, oo
from sympy.polys.agca.extensions import FiniteExtension

ROOT=Path(__file__).resolve().parent
X=Symbol('x')
IDX = tuple(range(13))
INDICES = tuple(combinations_with_replacement(range(4), 2))


def require(ok,reason):
    if not ok:raise ValueError(reason)


def polynomial(text):
    """Read signed monomials in t with integer or rational coefficients."""
    s=text.replace(' ','').replace('**','^')
    require(s,text)
    if s[0] not in '+-':s='+'+s
    terms={}
    while s:
        m=re.match(r'([+-])(?:(?:(\d+(?:/\d+)?)\*)?t(?:\^([0-9]+))?|(\d+(?:/\d+)?))',s)
        require(m is not None,text)
        sign,scale,power,const=m.groups()
        a=QQ.convert(int(-1 if sign=='-' else 1))
        num,_,den=(scale or const or '1').partition('/')
        a*=QQ(int(num),int(den or '1'))
        degree=0 if const else int(power or '1')
        require(degree<=4,text)
        terms[degree]=terms.get(degree,QQ.zero)+a
        s=s[m.end():]
    return Poly.from_dict(terms,X,domain=QQ)


def determinant(rows):
    if len(rows)==1:
        return rows[0][0]
    return sum((-1)**j * a * determinant([row[:j]+row[j+1:] for row in rows[1:]])
               for j,a in enumerate(rows[0]) if a)


def normalize(pts,r,a,b,c):
    # Determinant version of coordinates in basis (a,b,r). Make the first
    # two coordinates of c equal. Then fix scale at every other point.
    def raw(p):
        v,w,z = pts[a],pts[b],pts[r]
        return determinant([p,w,z]),determinant([v,p,z]),determinant([v,w,p])
    u,v,_ = raw(pts[c])
    require(u and v,'first three pencil directions')
    out={}
    for i,p in enumerate(pts):
        if i==r:continue
        x,y,z=raw(p)
        x,y=x*v,y*u
        d=x or y
        require(d,'point at projection center')
        out[i]=(x/d,y/d,z/d)
    return out


def kernel_one_dim(D,K):
    # Row-reduce the 13 x 10 matrix of quadratic evaluations.
    T=[row[:] for row in D]
    pivots=[]
    for j in range(10):
        r=len(pivots)
        p=next((i for i in range(r,len(T)) if T[i][j]),None)
        if p is None:continue
        T[p],T[r]=T[r],T[p]
        T[r]=[x/T[r][j] for x in T[r]]
        for i in range(len(T)):
            if i!=r and T[i][j]:
                T[i]=[x-T[i][j]*y for x,y in zip(T[i],T[r])]
        pivots.append(j)
    if len(pivots)==10:return None
    require(len(pivots)==9,('unexpected rank',len(pivots)))
    free,=set(range(10))-set(pivots)
    ans=[K.zero]*10
    ans[free]=K.one
    for i,j in enumerate(pivots):
        ans[j]=-T[i][free]
    require(all(not sum(a*b for a,b in zip(row,ans)) for row in D),'kernel check')
    return ans


def free_charts():
    # Recover the free charts from the labelled pairs in the pencils.
    # A record's two internal chart numbers alone have no mathematical meaning.
    incidence={}
    atlas={}
    for n in (18,19):
        path=ROOT/f'audit{n}_exact.jsonl'
        print(path.name,sha256(path.read_bytes()).hexdigest())
        for line in path.read_text(encoding='ascii').splitlines():
            data=json.loads(line)
            if data['eq']:continue
            key=(n,data['id'])
            rows=[tuple(map(polynomial,row)) for row in data['pts']]
            triples=[t for t in combinations(range(12),3) if not
                     determinant([rows[i] for i in t])]
            require(len(triples)==n,'generic chart')
            atlas[key]=rows
            for r in range(12):
                pairs=tuple(sorted(tuple(i for i in t if i!=r)
                                   for t in triples if r in t))
                incidence.setdefault((r,pairs),[]).append(key)
    return atlas,incidence


def check(raw,num,atlas,incidence):
    count,kind,ca,cb,groups,trans,q,mp,f=raw
    require(kind=='E' and q=='0' and ca==cb,'record class')
    require(sorted(mp)==list(IDX) and mp[-1]==12,'correspondence')
    rb,=set(range(12))-{j for g in groups for j in g}
    ra=mp.index(rb)
    def key(f):
        return tuple(sorted(tuple(sorted(f(i) for i in g)) for g in groups if len(g)==2))
    (na,ia),=incidence[ra,key(mp.index)]
    (nb,ib),=incidence[rb,key(int)]
    M=polynomial(f.replace('w','t'))
    require(M.is_irreducible and M.count_roots()>0,'field polynomial')
    K=FiniteExtension(M)
    w=K.generator
    u={'w':lambda:w,'-w - 1':lambda:-w-1,'-w/(w + 1)':lambda:-w/(w+1)}[trans]()
    def specialize(key,y):
        def ev(p):
            a=K.zero
            for c in p.all_coeffs():
                a=a*y+K.convert(c)
            return a
        return [tuple(map(ev,pt)) for pt in atlas[key]]
    pa=specialize((na,ia),u)
    pb=specialize((nb,ib),w)
    require(sorted(j for g in groups for j in g)==[i for i in range(12) if i!=rb],'partition')
    b=[g[0] for g in groups[:3]]
    a=[mp.index(j) for j in b]
    A=normalize(pa,ra,*a)
    B=normalize(pb,rb,*b)
    require(all(p[:2]==B[mp[i]][:2] for i,p in A.items()),'pencil')
    z,o=K.zero,K.one
    P=[(*A[i],B[mp[i]][2]) if i!=ra else (z,z,o,z) for i in range(12)]+[(z,z,z,o)]
    # Compute all dependent four-subsets, checking collinearities, too.
    def wedge(i,j):
        x,y,s,t=P[i]
        u,v,c,d=P[j]
        return x*v-y*u,x*c-s*u,x*d-t*u,y*c-s*v,y*d-t*v,s*d-t*c
    C={(i,j):wedge(i,j) for i,j in combinations(IDX,2)}
    def dependent(i,j,k,l):
        a,b,c,d,e,g=C[i,j]
        h,s,t,x,y,z=C[k,l]
        return not (a*z-b*y+c*x+d*t-e*s+g*h)
    Z=[t for t in combinations(IDX,4) if dependent(*t)]
    counts=Counter(t for g in Z for t in combinations(g,3))
    require(max(counts.values())<10,'collinear triple')
    blocks=[g for g in Z if all(counts[t]==1 for t in combinations(g,3))]
    require(len(blocks)==count and sum(12 in g for g in blocks)==na and
            sum(ra in g for g in blocks)==nb,'tally')
    D=[[p[i]*p[j] for i,j in INDICES] for p in P]
    ker=kernel_one_dim(D,K)
    require(ker is not None,'full rank not expected in this list')
    H=[[K.zero]*4 for _ in range(4)]
    for (i,j),h in zip(INDICES,ker):
        H[i][j]=H[j][i]=2*h if i==j else h
    delta=determinant(H)
    poly=Poly(K.to_sympy(delta),X,domain=QQ)
    # Closed forms in sources_pair51.lean, checked separately from this run.
    if poly.degree()==0:
        require(poly.nth(0)>0,'rational determinant')
    else:
        expected={
            57: (X**2+3*X+1, 4935*X+12920, 4),
            58: (X**3+4*X**2+4*X+2,62*X**2+219*X+122,32),
            140:(X**2+X-1,5-8*X,20),
            141:(X**2+3*X+1,3*X+8,20),
            153:(X**2+3*X+1,-8*X-3,20),
            154:(X**2+X-1,3*X+5,20),
        }
        modulus,top,bottom=expected[num]
        require(M.as_expr()==modulus and (poly*bottom).as_expr()==top,'Lean input')
        # Cross-check sign independently. All real roots of the eliminant
        # obtained from the field generator and determinant must be > 0.
        Y=Symbol('y')
        relation=Poly(M.resultant(Poly(Y-poly.as_expr(),X)),Y)
        require(relation.count_roots(-oo,0)==0,'algebraic determinant')
    require((na,ia,ra)==(nb,ib,rb),'matching chart')
    print(f'{num:3d}  {count}  {ca}  {na}/{ia}/{ra}  {f:22s}  9   {delta}')


def lower():
    # Independent check of the coordinate table in the Lean file. We parse
    # just the integer pairs, then work in QQ[r] / (r^2-3).
    code=(ROOT/'sources_pair51.lean').read_text(encoding='utf8')
    table=code.split('def pts : List Row :=')[1].split('def pt (')[0]
    K=FiniteExtension(Poly(X**2-3,X,domain=QQ))
    r=K.generator
    pairs=[K.convert(int(a))+r*int(b) for a,b in re.findall(r'\((-?\d+),(-?\d+)\)',table)]
    require(len(pairs)==52,'table length')
    rows=[pairs[4*i:4*i+4] for i in IDX]
    D=16*r-25
    for a,b,h,z in rows:
        require(h and a**2+D*b**2==h*z,'point lifting')
    for t in combinations(IDX,3):
        require(determinant([rows[i][:3] for i in t]),'collinear triple')
    blocks=[g for g in combinations(IDX,4) if not determinant([rows[i] for i in g])]
    votes=Counter(t for g in blocks for t in combinations(g,3))
    degrees=Counter(i for g in blocks for i in g)
    require(len(blocks)==51 and max(votes.values())==1,'block count')
    require(degrees[5]==degrees[12]==18,'anchor degrees')
    print('lower: no collinear triples,', len(blocks),
          'circles, degrees', [degrees[i] for i in IDX])


def main():
    lower()
    atlas,incidence=free_charts()
    path=ROOT/'compat_records.jsonl'
    print(path.name,sha256(path.read_bytes()).hexdigest())
    print('row   t4  key  chart      parameter polynomial    rank determinant')
    tally=Counter()
    for num,line in enumerate(path.read_text(encoding='ascii').splitlines(),1):
        row=json.loads(line)
        if row[0]<52:continue
        check(row,num,atlas,incidence)
        tally[row[0]]+=1
    require(tally=={52:4,53:15},tally)


if __name__=='__main__':
    main()
