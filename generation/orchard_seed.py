# SPDX-License-Identifier: MIT
"""Generate star-prefix certificates and terminal seed states."""
from orchard_stars import adj,isos,P,T,V,edge,ts,nb,match,leaves

def anchors(g,depth=3):
    R=sum(edge(u,v) for u,v in P if (u,v) not in g)
    H=list(isos(g,g))
    rounds=[]
    tails=[]
    def visit(r,H,d,A):
        if d==depth or not r or len(H)<2:
            tails.append(A)
            return
        options=[]
        for x in V:
            N=[y for y,c in nb[x] if r&c]
            if not N:continue
            options.append((len({p[x] for p in H}),len(N),x,N))
        _,_,x,N=min(options)
        sols=[(sum(ts[t] for t in S),S) for S in match(x,N,r)]
        pool=dict(sols)
        reached={}
        kids=[]
        while pool:
            u,S=pool.popitem()
            K=[]
            i=len(kids)
            for p in H:
                w=sum(ts[tuple(sorted((p[a],p[b],p[c])))] for a,b,c in S)
                if w==u:
                    K.append(p)
                    reached[w]=(i,p)
                elif w in pool:
                    pool.pop(w)
                    reached[w]=(i,p)
            B=tuple(reversed(S))+A
            kids.append(B)
            visit(r^u,K,d+1,B)
        rounds.append((x,A,kids,[reached[u] for u,_ in sols]))
    visit(R,H,0,())
    return rounds,tails

def triples(t):
    return '['+','.join(f'({x},{y},{z})' for x,y,z in t)+']'

