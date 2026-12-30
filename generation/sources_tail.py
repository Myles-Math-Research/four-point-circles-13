# SPDX-License-Identifier: MIT
"""Estimate proof sizes for the tail after the checked orbit reduction.
Run python -B sources_tail.py in this directory. No writes to other files.
All counts are conservative. Nonreal parameters are retained throughout.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
import time

from integer_poly import O, Z, add, sub, mul, rem, det3, pgcd, prim, sqfree
import recheck_pairs as R
from exactTestPairs import keep_complex
from search_orbit import certificate


def marks():
    R.has_real=keep_complex
    chosen={(*map(int,m.split('_')),r) for m,rs,_ in certificate() for r in rs}
    ms=[R.Mark(c,r) for c in R.load_charts() for r in R.V if (*c.id,r) in chosen]
    assert len(ms)==113
    return ms


def cases(pair,counters,peaks,use_cache=False,raw=None):
    A,B,seq,U,V,g,bad=pair
    P,W,M=R.pack_points(*pair)
    mode='finite' if M else 'free'
    ct=counters[mode]
    ct['dirs']+=1
    tr=tuple(combinations(sorted(P),3))
    links={q:frozenset(combinations(q,3)) for q in combinations(sorted(P),4)}
    D={t:rem(det3(*(P[i] for i in t)),M) for t in tr}
    fa={t for t in A.C.triples if A.r not in t}
    fb={t for t in B.C.triples if B.r not in t}
    common={t for line in A.G for t in combinations(line,3)}
    n=tuple(sorted((A.C.n,B.C.n)))
    anchor=sum(n)-sum(len(t)==2 for t in A.G)
    assert fa=={q for q in tr if not D[q]}
    work=[q for q in links if fa.isdisjoint(links[q])]
    @lru_cache(None)
    def event(q,im):
        i,j,k,l=q
        a,b,c,d=im
        z=sub(add(mul(D[i,j,k],W[d]),mul(D[i,k,l],W[b])),
              add(mul(D[i,j,l],W[c]),mul(D[j,k,l],W[a])))
        if M: z=rem(z,M)
        if raw is not None: raw[q,im]=prim(z)
        ct['cached']+=1
        if not z:
            ct['cached_zero']+=1
            return Z
        if M:
            h=pgcd(z,M)
            ct['cached_exception']+=(h!=O)
            return h
        h=R.exclude(sqfree(z),bad)
        if h!=O:
            ct['cached_exception']+=1
        return h
    bypass=True
    for mp in R.permutations_on_groups(A,B,seq):
        ct['maps']+=1
        back={j:i for i,j in mp.items()}
        other={tuple(sorted(back[j] for j in t)) for t in fb}
        if fa & other != common:
            ct['impossible']+=1
            continue
        bypass=False
        eligible={q:tuple(map(mp.get,q)) for q in work if other.isdisjoint(links[q])}
        E={q:event(q,im) for q,im in eligible.items()}
        generic=[q for q,h in E.items() if not h]
        possible={q:h for q,h in E.items() if h and h!=O}
        touched=Counter(t for q in generic for t in links[q])
        generic_exact=[q for q in generic if all(touched[t]==1 for t in links[q])]
        residual={q:h for q,h in possible.items() if touched.keys().isdisjoint(links[q])}
        ct['admissible']+=1
        for key,Q in [('eligible',eligible),('generic',generic),('possible',possible),('generic_exact',generic_exact),('residual',residual)]:
            ct[key]+=len(Q)
        for key,score in [('raw',anchor+len(generic)+len(possible)),('nonzero',anchor+len(generic_exact)+len(possible)),('base',anchor+len(generic_exact)),('coarse',anchor+len(generic_exact)+len(residual))]:
            ct[key+'>55']+=score>55
            peaks[mode,n,key]=max(peaks[mode,n,key],score)
        if use_cache:yield (pair,mp,links,anchor,E,generic,generic_exact,possible,residual,eligible)
    if not bypass:ct['used_dirs']+=1
    event.cache_clear()


def main():
    t=time.monotonic()
    counters=defaultdict(Counter)
    peaks=Counter()
    ms=marks()
    for i,pair in enumerate(R.glue(ms,expected=None),1):
        list(cases(pair,counters,peaks))
        if i%500==0:print(i,round(time.monotonic()-t,2),flush=True)
    for mode,ct in counters.items(): print(mode,dict(ct))
    for k,v in sorted(peaks.items()):print(*k,v)
    print('elapsed',round(time.monotonic()-t,2))


if __name__=='__main__':main()
