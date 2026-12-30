# SPDX-License-Identifier: MIT
"""Count orbits and stabilizers of triple systems directly by vertex refinement.
No group or graph library required. Cross-check totals against orchard_aggregate.cpp.
"""
from collections import Counter
from math import factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
TOTAL = {20:1197504000,19:220234291200,18:4588249881600}
V = tuple(range(12))

def system(s,n):
    T = [tuple(int(x,16) for x in t) for t in s.split()]
    if len(T)!=n or not all(len(t)==3 and 0<=t[0]<t[1]<t[2]<12 for t in T):
        raise ValueError("invalid row or label")
    links = [[] for _ in V]
    for x,y,z in T:
        links[x].append((y,z))
        links[y].append((x,z))
        links[z].append((x,y))
    if any(len({u for e in pairs for u in e})!=2*len(pairs) for pairs in links):
        raise ValueError("reused pair")
    return T,links

def canonical(T,links):
    # Ordered equitable partitions of the vertices, individualizing one vertex
    # in a canonical cell whenever the refinement alone is insufficient.
    best=None
    ways=leaves=0
    def walk(C):
        nonlocal ways,leaves,best
        while len(C)<12:
            color=[0]*12
            for i,c in enumerate(C):
                for v in c:
                    color[v]=i
            cells=[]
            for cell in C:
                if len(cell)==1:
                    cells.append(cell)
                    continue
                group={}
                for v in cell:
                    key=tuple(sorted(min(color[u],color[w])*12+max(color[u],color[w])
                                     for u,w in links[v]))
                    group.setdefault(key,[]).append(v)
                cells.extend(tuple(group[z]) for z in sorted(group))
            if len(cells)==len(C):
                break
            C=cells
        if len(C)==12:
            leaves+=1
            rank=[0]*12
            for i,(v,) in enumerate(C):
                rank[v]=i
            a=tuple(sorted((1<<rank[x])+(1<<rank[y])+(1<<rank[z]) for x,y,z in T))
            if best is None or a<best:
                best=a
                ways=1
            elif a==best:
                ways+=1
            return
        _,i=min((len(c),j) for j,c in enumerate(C) if len(c)>1)
        cell=C[i]
        for v in cell:
            walk(C[:i]+[(v,),tuple(w for w in cell if v!=w)]+C[i+1:])
    walk([V])
    if not ways or leaves%ways:
        raise ValueError("nonintegral orbit multiplicity")
    return best,ways,leaves

def verify(rows,n):
    keys={}
    labeled=leaves=0
    orders=Counter()
    for i,line in enumerate(rows,1):
        t,e=system(line,n)
        key,aut,k=canonical(t,e)
        if key in keys: raise ValueError(f"rows {keys[key]} and {i} are isomorphic")
        keys[key]=i
        orbit,r=divmod(factorial(12),aut)
        if r: raise ValueError("nonintegral orbit")
        orders[aut]+=1
        labeled+=orbit
        leaves+=k
    if labeled!=TOTAL[n]:
        raise ValueError(f"{n}: covered {labeled} instead of {TOTAL[n]}")
    return (n,len(keys),labeled,leaves,dict(sorted(orders.items())))

if __name__=='__main__':
    for n in (map(int,sys.argv[1:]) if len(sys.argv)>1 else (20,19,18)):
        lines=(HERE/f'classify{n}.txt').read_text(encoding='ascii').splitlines()
        print(*verify(lines,n),flush=True)

