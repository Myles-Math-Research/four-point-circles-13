# SPDX-License-Identifier: MIT
"""Count the cost of canonicalizing the stars at one or two fixed vertices.
This file estimates certificate sizes. No result in it is required for soundness.
"""
from orchard_leaves import leaves
from classify_verify import adj,isos,P,T,V
from itertools import combinations
from functools import lru_cache
from collections import Counter
from sys import argv

ix = {e:i for i,e in enumerate(P)}
def edge(i,j):
    return 1<<ix[min(i,j),max(i,j)]
def tag(t):
    return sum(edge(a,b) for a,b in combinations(t,2))
ts = {t:tag(t) for t in T}
sel = [[(t,v) for t,v in ts.items() if v&(1<<i)] for i,e in enumerate(P)]
nb = [[(y,edge(x,y)) for y in V if y!=x] for x in V]

def match(x,N,R):
    if not N:
        yield ()
        return
    i,*tail=N
    for j in tail:
        if R&edge(i,j):
            for u in match(x,[k for k in tail if k!=j],R):
                yield (tuple(sorted((x,i,j))),)+u

def counts(G,depth=2):
    a = adj(G)
    R = sum(edge(u,v) for u,v in P if (u,v) not in G)
    group = list(isos(G,G))
    stats=[Counter() for _ in range(depth+1)]
    ordv=sorted(V,key=lambda i:(-len(a[i]),i))
    edges=[ix[tuple(sorted((x,y)))] for x,y in combinations(ordv,2)]
    @lru_cache(None)
    def finish(r):
        if not r: return (1,1)
        i=next(e for e in edges if r&(1<<e))
        c,n=0,1
        for _,w in sel[i]:
            if (r&w)==w:
                b,d=finish(r^w)
                c+=b
                n+=d
        return c,n

    def dfs(r,H,d):
        b,n=finish(r)
        stat=stats[d]
        stat["sets"]+=1
        stat["node"]+=n
        stat["final"]+=b
        if d==depth or not r or len(H)<2:
            for j in range(d+1,depth+1):
                stats[j]["final"]+=b
                stats[j]["node"]+=n
                stats[j]["sets"]+=1
            return
        options=[]
        for x in V:
            N=[y for y,c in nb[x] if r&c]
            if not N:continue
            k=len({p[x] for p in H})
            options.append((k,len(N),x,N))
        _,_,x,N=min(options)
        pool={sum(ts[t] for t in M):M for M in match(x,N,r)}
        stat["stars"]+=len(pool)
        while pool:
            u,M=pool.popitem()
            K=[]
            for p in H:
                w=sum(ts[tuple(sorted((p[i],p[j],p[k])))] for i,j,k in M)
                if w==u:K.append(p)
                elif w in pool: pool.pop(w)
            dfs(r^u,K,d+1)
            stat["kept"]+=1
    dfs(R,group,0)
    peak=finish.cache_info().currsize
    finish.cache_clear()
    return stats,peak

def run(n,d):
    summary=[Counter() for _ in range(d+1)]
    peak=0
    for i,G in enumerate(leaves(n)):
        s,z=counts(G,d)
        peak=max(peak,z)
        for x,y in zip(s,summary):y.update(x)
        if n==19 or '--all' in argv:
            print(n,i,[(w['stars'],w['kept'],w["final"],w['node']) for w in s],flush=True)
    print('Summary',n,summary,'peak',peak,flush=True)
if __name__=='__main__':
    for n in (19,18):
        run(n,3)

