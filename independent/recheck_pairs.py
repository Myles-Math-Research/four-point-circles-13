# SPDX-License-Identifier: MIT
"""Independent recheck of all two-center gluings, retaining every marked point.
Python standard library only. No automorphism calculation, factorization,
or number field assumptions. See the accompanying proof for the reduction.
"""
from integer_poly import (Z,O,X,scale,add,sub,mul,rem,det2,det3,
    prim,cancel,parse,pgcd,sqfree,quotient,has_real,hom,compose,inverse_ratio)
from collections import Counter,defaultdict
from itertools import combinations,permutations,product,chain
from functools import lru_cache
from pathlib import Path
import json, time, sys
import quadric_filter
V=tuple(range(12))
D=Path(__file__).resolve().parent
QUADRICS=Counter()

def exclude(poly,bad):
    # Delete common roots of a square-free polynomial and a known nonzero.
    assert poly and bad
    return quotient(poly,pgcd(poly,bad))

def lcm_poly(a,b):
    return prim(mul(quotient(a,pgcd(a,b)),b))

class Chart:
    def __init__(self,data,line):
        self.id=data['n'],data['id']
        self.n=data['n']
        self.lines=[tuple(int(c,16) for c in tri) for tri in line.split()]
        assert len(self.lines)==self.n and len(data['eq'])<=1
        P=parse(data['eq'][0]) if data['eq'] else Z
        # Make even nonmonic inputs monic by taking the new variable L*t.
        L=P[-1] if P else 1
        P=tuple(P[i]*L**(len(P)-2-i) for i in range(len(P)-1))+O if P else Z
        assert not P or (P==sqfree(P) and has_real(P))
        self.P=P
        self.coords=[]
        for row in data['pts']:
            r=list(map(parse,row))
            k=max(map(len,r))-1
            self.coords.append(cancel(tuple(hom(p,X,(L,),P,k) for p in r)))
        assert len(self.coords)==12
        dets={tri:rem(det3(*(self.coords[i] for i in tri)),P)
              for tri in combinations(V,3)}
        assert all(not dets[tri] for tri in self.lines)
        # Every additional line with 4+ points needs an uncovered K4.
        covered={p for line in self.lines for p in combinations(line,2)}
        for q in combinations(V,4):
            if not any(p in covered for p in combinations(q,2)):
                assert self.id==(18,8302)
                assert all(not dets[h] for h in combinations(q,3))
                self.lines.append(q)
        zero={t for l in self.lines for t in combinations(l,3)}
        assert zero=={t for t,v in dets.items() if not v}
        # Every label pair has an independent extension. This also checks
        # that the nonvanishing conditions force distinct nonzero points.
        assert all(any((i in tri and j in tri and tri not in zero)
                       for tri in dets) for i,j in combinations(V,2))
        self.bad=O
        for p in dets.values():
            if not p: continue
            if P:assert pgcd(p,P)==O
            else:self.bad=lcm_poly(self.bad,sqfree(p))
        self.triples=zero
        self.det={}
        for (i,j,k),v in dets.items():
            for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
                self.det[a,b,c]=v
                self.det[b,a,c]=scale(v,-1)

def load_charts():
    rows=[]
    for n in (18,19):
        lines=(D/f"classify{n}.txt").read_text('ascii').splitlines()
        for row in (D/f"audit{n}_exact.jsonl").read_text('ascii').splitlines():
            a=json.loads(row)
            assert a['n']==n and 1<=a['id']<=len(lines)
            rows.append(Chart(a,lines[a['id']-1]))
    assert len(rows)==len({a.id for a in rows})==17
    return sorted(rows,key=lambda c:(bool(c.P),c.id))

@lru_cache(maxsize=8192)
def orders(shape,pattern):
    # All size-preserving bijections. Choose images from left to right.
    def rec(a,todo):
        if not todo:yield a
        else:
            for j in todo:
                if shape[j]==pattern[len(a)]:
                    yield from rec(a+(j,),tuple(i for i in todo if i!=j))
    return tuple(rec((),tuple(range(len(shape)))))

class Mark:
    def __init__(self,C,r):
        self.C=C
        self.r=r
        self.P=C.P
        self.id=(*C.id,r)
        groups=[tuple(i for i in line if i!=r) for line in C.lines if r in line]
        used={r}|set(chain.from_iterable(groups))
        groups.extend((i,) for i in V if i not in used)
        self.G=tuple(sorted(groups,key=lambda a:(len(a),a)))
        assert sorted(chain.from_iterable(self.G))==[i for i in V if i!=r]
        self.shape=tuple(map(len,self.G))
        self.size=len(self.G)
        self.idx=tuple(range(self.size))
        self.D={(i,j):C.det[r,g[0],h[0]] for i,g in enumerate(self.G)
                for j,h in enumerate(self.G) if i!=j}
        # Find three reference directions and a fourth whose coordinate
        # explicitly recovers the parameter. The finite inverse is checked
        # by polynomial congruence, even if the defining polynomial factors.
        for q in combinations(self.idx,4):
            a,b,c,d=q
            n,e=self.ratio(a,b,c,d)
            inv=inverse_ratio(n,e,self.P)
            if inv:
                self.inv=inv
                self.frame=q+tuple(i for i in self.idx if i not in q)
                self.pattern=tuple(self.shape[i] for i in self.frame)
                self.expected=self.values(self.frame)
                break
        else:raise AssertionError(('missing chart inverse',self.id))
    @lru_cache(maxsize=65536)
    def ratio(self,a,b,c,i):
        # Coordinates relative to direction a = zero, b = infinity, c = one.
        d=self.D
        return cancel((rem(mul(d[a,i],d[c,b]),self.P),
                       rem(mul(d[i,b],d[a,c]),self.P)))
    def values(self,f):
        return tuple(self.ratio(*f[:3],j) for j in f[3:])
    def normalize(self,f):
        # Local basis is (a,b,r). The common quotient has coordinates
        # [alpha : beta] with beta/alpha=ratio. Choose the affine scale
        # alpha=1, except on the second direction where beta=1.
        a,b,c=(self.G[j][0] for j in f[:3])
        r,T=self.r,self.C.det
        ab=T[r,a,b]
        rb,ar=T[r,c,b],T[r,a,c]
        def dt(i,j,k):return T[i,j,k] if len({i,j,k})==3 else Z
        out={}
        for k in f:
            for i in self.G[k]:
                u=rem(mul(dt(r,i,b),ar),self.P)
                v=rem(mul(dt(r,a,i),rb),self.P)
                z=rem(mul(dt(a,b,i),ab),self.P)
                assert v if k==f[1] else u
                out[i]=cancel((u,v,z))
        return out

def impose(g,h):
    # g=0 denotes every parameter. h is another mandatory equation.
    if not h:return g
    return pgcd(g,h)

@lru_cache(maxsize=65536)
def start(A,x,Q):
    U,V=compose(A.inv,*x,Q)
    if not V:return None
    U,V=cancel((U,V))
    g=impose(Q,hom(A.P,U,V,Q))
    if len(g)==1:return None
    # Include the pivot ratio among the comparisons. The rational inverse
    # is only a necessary reconstruction, not an assertion of sufficiency.
    return U,V,g,tuple(compose(z,U,V,Q) for z in A.expected)

@lru_cache(maxsize=131072)
def match(A,bs,Q):
    state=start(A,bs[0],Q)
    if state is None:return
    u,v,g,xs=state
    for (a,b),(c,d) in zip(xs,bs):
        g=impose(g,rem(det2(a,b,c,d),Q))
        if len(g)==1:return
    return u,v,g

@lru_cache(maxsize=32768)
def allowed(A,B,u,v,G):
    # At valid roots neither the inverse denominator nor a determinant
    # known to be nonzero in either marked model may vanish.
    P=B.P
    bad=mul(mul(v,hom(A.C.bad,u,v,P)),B.C.bad)
    if not bad:return
    if G:
        G=exclude(sqfree(G),bad)
        if not has_real(G):return
        return G,O
    return Z,sqfree(bad)

EXPECTED={'trials':1288548,'variable':735,'fixed':2471,'lifts':98916}

def glue(marks,expected=EXPECTED):
    stat=Counter()
    for i,B in enumerate(marks):
        targets=defaultdict(list)
        for A in marks[:i+1]:
            if A.shape==B.shape:targets[A.pattern].append(A)
        for pattern,As in targets.items():
            for seq in orders(B.shape,pattern):
                bs=B.values(seq)
                stat['trials']+=len(As)
                for A in As:
                    found=match(A,bs,B.P)
                    if not found:continue
                    u,v,g=found
                    check=allowed(A,B,u,v,g)
                    if check is None:continue
                    eq,bad=check
                    stat['fixed' if eq else 'variable']+=1
                    stat['lifts']+=maps_count(A.shape)
                    yield A,B,seq,u,v,eq,bad
    print('gluing summary',dict(stat),flush=True)
    if expected is not None:assert stat==expected

def maps_count(shape):
    import math
    return math.prod(map(math.factorial,shape))

def main():
    t=time.monotonic()
    charts=load_charts()
    marks=[Mark(c,r) for c in charts for r in V]
    print('charts',len(charts),'marks',len(marks),'shape',Counter(m.shape for m in marks),
          'elapsed',round(time.monotonic()-t,2),flush=True)
    pairs=list(glue(marks))
    print('matches',len(pairs),'elapsed',round(time.monotonic()-t,2),flush=True)
    if '--match' not in sys.argv:
        examine(pairs)
        print('elapsed',round(time.monotonic()-t,2),flush=True)

def pack_points(A,B,seq,U,V,g,bad=None):
    """Construct common first coordinates without division.

    A homogeneous triple (x,y,z) and its partner (X,Y,w) are each scaled so
    the first 2 coordinates agree. A ray-wide common multiplier works for
    every permutation on that ray. Reparameterize a finite g to be monic.
    """
    a=A.normalize(A.frame)
    b=B.normalize(seq)
    X1={}; W={}
    L=g[-1] if g else 1
    m=tuple(c*L**(len(g)-2-i) for i,c in enumerate(g[:-1]))+O if g else Z
    def rebase(row):
        k=max(map(len,row))-1
        if L==1:return tuple(rem(p,m) for p in row)
        return tuple(hom(p,X,(L,),m,k) for p in row)
    for h,(ga,gb) in enumerate(zip(A.frame,seq)):
        I,J=A.G[ga],B.G[gb]
        points=[]
        for i in I:
            k=max(map(len,a[i]))-1
            points.append(rebase(tuple(hom(p,U,V,B.P,k) for p in a[i])))
        points.extend(rebase(b[j]) for j in J)
        ix=int(h==1)
        for z in points:
            assert z[ix]
            if m:assert pgcd(m,z[ix])==O
            elif bad is not None:assert pgcd(bad,sqfree(z[ix]))==sqfree(z[ix])
        aligned=[]
        for pos,row in enumerate(points):
            k=O
            for j,r in enumerate(points):
                if pos!=j:k=rem(mul(k,r[ix]),m)
            aligned.append(tuple(rem(mul(s,k),m) for s in row))
        assert all(p[:2]==aligned[0][:2] for p in aligned)
        reduced=cancel(tuple(chain.from_iterable(aligned)))
        for j,i in enumerate(I):X1[i]=reduced[3*j:3*j+3]
        for j,i in enumerate(J,len(I)):W[i]=reduced[3*j+2]
    return X1,W,m

def occurrences(zeros):
    # For each independent triple, count the points completing it to
    # a coplanar 4-set. A collinear triple has all ten completions.
    occ=Counter(t for q in zeros for t in combinations(q,3))
    if 10 in occ.values():return None
    ones=sum(c==1 for c in occ.values())
    assert ones%4==0
    return ones//4

def pieces(events):
    # Partition the possible exceptional roots using gcd alone.
    # Each dictionary key is square-free and distinct keys are coprime.
    cells={}
    for p,indices in events.items():
        out={}
        for h,s in cells.items():
            d=pgcd(h,p)
            if d==O:
                out[h]=s
                continue
            out[d]=s+indices
            p=quotient(p,d)
            q=quotient(h,d)
            if q!=O:out[q]=s
        if p!=O:out[p]=indices
        cells=out
    return cells

def permutations_on_groups(A,B,seq):
    pairs=[(A.G[i],B.G[j]) for i,j in zip(A.frame,seq)]
    domain=tuple(chain.from_iterable(I for I,J in pairs))
    for images in product(*(permutations(J) for I,J in pairs)):
        yield dict(zip(domain,chain.from_iterable(images)))

def inspect_lifts(A,B,seq,U,V,g,bad,stats,peaks):
    PA,W,M=pack_points(A,B,seq,U,V,g,bad)
    domain=tuple(sorted(PA))
    triples=list(combinations(domain,3))
    quads=list(combinations(domain,4))
    H={q:rem(det3(*(PA[i] for i in q)),M) for q in triples}
    assert {q for q in triples if not H[q]}=={t for t in A.C.triples if A.r not in t}
    @lru_cache(maxsize=None)
    def event(q,im):
        i,j,k,l=q
        a,b,c,d=im
        # Expansion along the fourth column of the reconstructed points.
        z=sub(add(mul(H[i,j,k],W[d]),mul(H[i,k,l],W[b])),
              add(mul(H[i,j,l],W[c]),mul(H[j,k,l],W[a])))
        if M:z=rem(z,M)
        if not z:return Z
        r=pgcd(z,M) if M else exclude(sqfree(z),bad)
        return r if has_real(r) else O
    # Label the two centers 12 and 13. Other labels form a subset of 0..11.
    fa={t for t in A.C.triples if A.r not in t}
    fb={t for t in B.C.triples if B.r not in t}
    both={tuple(sorted(p))+(12,13) for line in A.G for p in combinations(line,2)}
    common={t for line in A.G for t in combinations(line,3)}
    head=sorted(both|{t+(12,) for t in fa})
    strength=tuple(sorted((A.C.n,B.C.n)))
    for mp in permutations_on_groups(A,B,seq):
        stats['label maps']+=1
        back={j:i for i,j in mp.items()}
        other={tuple(sorted(back[j] for j in t)) for t in fb}
        # A triple projecting to two dependent triples would span a
        # plane through both centers, hence lies on a single direction.
        if fa & other != common:
            stats['incompatible triples']+=1
            continue
        zeros=head+[t+(13,) for t in other]
        events=defaultdict(list)
        for q in quads:
            r=event(q,tuple(mp[i] for i in q))
            if not r:zeros.append(q)
            elif r!=O:events[r].append(q)
        base=occurrences(zeros)
        if base is None:
            stats['other dependent triples']+=1
            continue
        def record(value,kind,poly=Z):
            if value is None:
                stats['dependent at special value']+=1
                return
            stats[kind]+=1
            peaks[strength]=max(peaks[strength],value)
            if value>53:
                raise ValueError(('double-high upper bound failed',value,A.id,B.id,mp,g,U,V))
            if value>=52:
                # This refinement is needed only for the two-center
                # circle bound of 51, not for the overall maximum 55.
                rows=[PA[i]+(W[mp[i]],) for i in domain]
                degree=quadric_filter.check(rows,poly)
                QUADRICS[value,degree]+=1
        cells=pieces(events)
        if not M:
            record(base,'free generic')
        else:
            # M square-free. The factors in cells cover all exceptional
            # parameters, so check the remaining factor separately.
            remaining=M
            for r in cells:remaining=quotient(remaining,r)
            if has_real(remaining):record(base,'finite regular',remaining)
        for r,extra in cells.items():
            if has_real(r):
                record(occurrences(zeros+extra),'finite split' if M else 'free special',r)
    event.cache_clear()

def examine(pairs):
    t=time.monotonic()
    QUADRICS.clear()
    stats=Counter(); peaks=Counter()
    for j,pair in enumerate(pairs,1):
        inspect_lifts(*pair,stats,peaks)
        if j%250==0:print('match',j,'labels',stats['label maps'],'maxima',dict(peaks),
                            'seconds',round(time.monotonic()-t,2),flush=True)
    print('lift counts',dict(stats),'maxima',dict(peaks),flush=True)
    print('quadric exclusions by (planes,degree)',dict(sorted(QUADRICS.items())),flush=True)
    assert stats=={'label maps':98916,'incompatible triples':78431,
                   'other dependent triples':144,'free generic':3270,
                   'free special':62727,'finite regular':17071}
    assert peaks=={(18,18):53,(18,19):51,(19,19):53}
    assert QUADRICS=={(52,1):24,(53,1):285,(53,2):105,(53,3):21}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Optimized mode disables parts of this proof.')
    main()

