# SPDX-License-Identifier: MIT
"""Produce relabeling witnesses for both normalized stars. No search output is trusted."""
from classifyGenerated import emit_lean
from itertools import combinations
from pathlib import Path
from collections import Counter

V = tuple(range(12))
PAIRS = tuple(combinations(V,2))
PANEL = tuple((a,b) for a in V for b in V if a<=b)
U = tuple(combinations(V,3))+tuple((a,a,b) for a,b in PAIRS)
A = [(0,2,3),(0,4,5),(0,6,7),(0,8,9),(0,10,11)]
BS = [[(1,3,4),(1,5,6),(1,7,8),(1,9,10),(1,2,11)],
      [(1,3,4),(1,2,5),(1,7,8),(1,9,10),(1,6,11)]]

def tag(t):
    a,b,c=t
    return {(a,a),(a,c),(c,c)} if a==b else {(a,b),(a,c),(b,c)}

def paths(star):
    tags = {t:tag(t) for t in U}
    choices = {e:[t for t in U if e in tags[t]] for e in PANEL}
    def walk(i, free, acc):
        while i<len(PANEL) and PANEL[i] not in free:
            i+=1
        if i==len(PANEL):
            yield acc
            return
        for b in choices[PANEL[i]]:
            if tags[b]<=free:
                yield from walk(i+1,free-tags[b],acc+([b] if b[0]!=b[1] else []))
    yield from walk(0,set(PANEL)-set().union(*(tags[t] for t in star)),star)

def table(T):
    d = [[-1]*12 for _ in V]
    for a,b,c in T:
        d[a][b]=d[b][a]=c
        d[a][c]=d[c][a]=b
        d[b][c]=d[c][b]=a
    return d

def isomorphism(T,L):
    a=table(T)
    b=table(L)
    f=[-1]*12
    def extend(i,free):
        if i==12:
            return f.copy()
        for y in free:
            for j in range(i):
                u,v=a[i][j],b[y][f[j]]
                if u<0:
                    if v>=0:break
                elif u<i:
                    if v!=f[u]:break
                elif v<0 or v not in free:break
            else:
                f[i]=y
                h=extend(i+1,[k for k in free if k!=y])
                if h is not None:return h
    return extend(0,list(V))

def codes(reps,j):
    counter=Counter()
    values=[]
    for path in paths(A+BS[j]):
        assert len(path)==20
        for i,t in enumerate(reps):
            p=isomorphism(t,path)
            if p is not None:
                assert sorted(tuple(sorted(p[a] for a in b)) for b in t)==sorted(path)
                counter[i]+=1
                values.append(i+5*sum(d*12**k for k,d in enumerate(p)))
                break
        else: raise ValueError(path)
    print(j+1,len(values),dict(sorted(counter.items())))
    return values

def generate():
    here=Path(__file__).resolve().parent
    reps=[[tuple(int(x,16) for x in t) for t in line.split()]
          for line in (here/'classify20.txt').read_text().splitlines()]
    lines=["-- SPDX-License-Identifier: MIT","-- Produced by classify20_cases.py and verified in classifyCover.lean.",
           "namespace Classify.Twenty"]
    for j in [0,1]:
        values=codes(reps,j)
        name='witnessesA' if j==0 else 'witnessesB'
        lines.append('def '+name+' : List Nat := [')
        lines.extend('  '+','.join(str(x) for x in values[k:k+8])+(',' if k+8<len(values) else ']')
                     for k in range(0,len(values),8))
    lines.append('end Classify.Twenty')
    emit_lean((here/'classifyPerms.lean'),'\n'.join(lines)+'\n')

if __name__=='__main__':
    generate()
