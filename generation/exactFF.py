# SPDX-License-Identifier: MIT
"""Generate certificate identities for pairs of free models."""
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
from functools import lru_cache
from collections import Counter
import integer_poly as I
import sources_tail as S
from sources_pairs import iter_pairs
import recheck_pairs as R

FF = [m for m in S.marks() if not m.P]
assert len(FF)==10
output = {(a.id,b.id,s):(u,v,g) for _,(a,b,s,u,v,g,bad) in iter_pairs("FF")}

def trials():
    for i,A in enumerate(FF):
        for B in FF[i:]:
            if A.shape!=B.shape:
                continue
            for sigma in R.orders(B.pattern,A.pattern):
                yield A,B,sigma,tuple(B.frame[j] for j in sigma)


def divmod_poly(p,q):
    h = [0]*max(0,len(p)-len(q)+1)
    while len(p)>=len(q):
        k = len(p)-len(q)
        h[k]=Fraction(p[-1],q[-1])
        p=I.sub(p,(0,)*k+I.scale(q,h[k]))
    return tuple(h),p


def bezout(f,g):
    a,b,c,d = I.O,I.Z,I.Z,I.O
    while g:
        q,r=divmod_poly(f,g)
        f,g=g,r
        a,b=b,I.sub(a,I.mul(q,b))
        c,d=d,I.sub(c,I.mul(q,d))
    return a,c,f


def powers(s,n):
    z=I.O
    for _ in range(n):z=I.mul(z,s)
    return z


def weights(ids,pol,goal):
    if len(ids)==1:
        a,c,f=I.O,I.Z,pol[ids[0]]
    else:
        a,c,f=bezout(pol[ids[0]],pol[ids[1]])
    q,r=divmod_poly(goal,f)
    assert not r
    w=[I.mul(q,s) for s in (a,c)[:len(ids)]]
    k=lcm(*(x.denominator for s in w for x in s))
    w=[tuple(int(x*k) for x in s) for s in w]
    z=I.Z
    for i,h in zip(ids,w):
        z=I.add(z,I.mul(h,pol[i]))
    assert z==I.scale(goal,k)
    return k,w


def choose(A,B,u,v,pol,g):
    if not g:return (1,0,0,[],[])
    choices=[]
    for k in (1,2):
        for idx in combinations([i for i,h in enumerate(pol) if h],k):
            p=I.Z
            for j in idx:p=I.pgcd(p,pol[j])
            rem=I.quotient(p,I.pgcd(p,g))
            nr=0
            while (z:=I.pgcd(rem,B.C.bad))!=I.O:
                rem=I.quotient(rem,z)
                nr+=1
            nl=0
            if rem!=I.O:
                rem=I.quotient(rem,I.pgcd(rem,I.hom(A.C.bad,u,v)))
                nl=1
            if rem!=I.O:continue
            cost=sum(len(pol[i]) for i in idx)+10*k+len(B.C.bad)*nr+32*nl
            choices.append((cost,idx,nl,nr))
    _,ids,nl,nr=min(choices)
    goal=I.mul(g,powers(B.C.bad,nr))
    if nl:goal=I.mul(goal,I.hom(A.C.bad,u,v))
    k,W=weights(ids,pol,goal)
    return k,nl,nr,ids,W


def guess(B,seq,i,r):
    a,b,c=seq[:3]
    z=seq[3+i]
    n=I.mul(B.D[z,a],B.D[c,b])
    d=I.mul(B.D[z,b],B.D[c,a])
    factor=I.quotient(d,r[1])
    assert I.mul(factor,r[0])==n and I.mul(factor,r[1])==d
    return r,factor


def certificate(A,B,seq):
    bs=B.values(seq)
    u,v=I.cancel(I.compose(A.inv,*bs[0]))
    n,d=A.expected[0]
    e,f=bs[0]
    get=lambda p,i:p[i] if len(p)>i else 0
    u0=I.sub(I.scale(e,get(d,0)),I.scale(f,get(n,0)))
    v0=I.sub(I.scale(f,get(n,1)),I.scale(e,get(d,1)))
    c,=I.quotient(u0,u) if u else I.quotient(v0,v)
    assert scheck(u,v,c,u0,v0)
    h=output.get((A.id,B.id,seq))
    if h:
        assert h[:2]==(u,v)
        g=h[2]
    else:
        g=I.O
    left=[I.compose(z,u,v) for z in A.expected]
    pol=[I.det2(a,b,c,d) for (a,b),(c,d) in zip(left,bs)]
    assert not pol[0]
    k,nl,nr,ids,W=choose(A,B,u,v,pol,g)
    terms=[(i+3,guess(B,seq,i,bs[i]),w) for i,w in zip(ids,W)]
    return (u,v,g,guess(B,seq,0,bs[0]),c,k,nl,nr,terms)


def scheck(u,v,c,u0,v0):
    return c and I.scale(u,c)==u0 and I.scale(v,c)==v0


def pp(z):
    return '['+','.join(map(str,z))+']'


def tup(*z):
    return '⟨'+','.join(z)+'⟩'


def ratio(r):
    return '('+pp(r[0])+','+pp(r[1])+')'


def gs(q):
    return tup(ratio(q[0]),pp(q[1]))


def certlit(e):
    u,v,g,pivot,c,k,nl,nr,terms=e
    ts=[tup(str(i),gs(z),pp(w)) for i,z,w in terms]
    return tup(pp(u),pp(v),pp(g),gs(pivot),str(c),str(k),str(nl),str(nr),pp(ts))


def model(M):
    return f'.c{M.C.n}_{M.C.id[1]}'


def mdl(M):
    return f'm{FF.index(M)}'


def coords(M):
    def padded(r):
        k=max(map(len,r))
        return tuple(p+(0,)*(k-len(p)) for p in r)
    return [((),())]*3 + [padded(r) for r in M.expected]


def frame(M):
    r=[pp([pp(M.D.get((a,b),I.Z)) for b in M.frame]) for a in M.frame]
    return tup(str(FF.index(M)),pp(M.C.bad),pp(r),pp([ratio(z) for z in coords(M)]))


header="""-- SPDX-License-Identifier: MIT
import exactFFDefs
namespace Circles.FreeFree
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
"""


preamble = """
abbrev Entry := List Nat × Cert
def check (A B : Data) (r : Entry) := r.2.ok A B r.1

theorem join {A B : Data} {p q : List Entry} (h : p.all (check A B) = true)
    (k : q.all (check A B) = true) : (p ++ q).all (check A B) = true := by
  rw [List.all_append,h,k]; rfl

structure Batch where
  A : Data
  B : Data
  rows : List Entry

def Batch.ok (b : Batch) := b.rows.all (check b.A b.B) = true
"""


def write(stem, lines):
    Path(stem + '.lean').write_text(
        '\n'.join(lines) + '\nend Circles.FreeFree\n', encoding='utf-8', newline='\n')


def generate():
    groups={}
    winners=[]
    for A,B,sigma,seq in trials():
        c=certificate(A,B,seq)
        if c[2]!=I.O:
            winners.append((A.id,B.id,seq))
        groups.setdefault((A,B),[]).append(f'({pp(sigma)},{certlit(c)})')
    assert winners==list(output) and len(winners)==111
    assert len(groups)==26 and sum(map(len,groups.values()))==3960
    data=[header,preamble]+[f'def {mdl(M)} : Data := {frame(M)}' for M in FF]
    write('exactFFData',data)
    stems=[]
    names=[]
    current=[]
    used=0
    for (A,B),rows in groups.items():
        if used+len(rows)>720:
            write(stems[-1],current)
            used=0
        if not used:
            stems.append(f'exactFFPart{len(stems)}')
            current=[header.replace('import exactFFDefs','import exactFFData')]
        used+=len(rows)
        base='pair'+str(FF.index(A))+str(FF.index(B))
        names.append(base)
        parts=[]
        for j in range(0,len(rows),24):
            part=f'{base}_{j}'
            parts.append(part)
            x=rows[j:j+24]
            current.append(f'def {part} : List Entry := [\n'+',\n'.join(x)+']')
            current.append(f'theorem {part}_ok : {part}.all (check {mdl(A)} {mdl(B)}) = true := by decide +kernel')
        combined=parts[0]+'_ok'
        for p in parts[1:]:
            combined=f'join ({combined}) {p}_ok'
        current.append(f'def {base} : Batch := ⟨{mdl(A)},{mdl(B)},'+' ++ '.join(parts)+'⟩')
        current.append(f'theorem {base}_ok : {base}.ok := {combined}')
        current.append(f'#print axioms {base}_ok')
    write(stems[-1],current)
    combined=[header.replace('import exactFFDefs','\n'.join('import '+s for s in stems))]
    combined.append('def groups : List Batch := '+pp(names))
    combined.append('theorem checked : ∀ b ∈ groups, b.ok := by\n  intro b hb\n  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hb\n  rcases hb with '+'|'.join(['rfl']*len(names)))
    combined.extend(f'  · exact {name}_ok' for name in names)
    combined.append('#print axioms checked')
    write('exactFFGroups',combined)
    print('Generated',stems,len(groups),len(winners))


if __name__=='__main__':
    generate()
