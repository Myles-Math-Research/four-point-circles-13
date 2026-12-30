# SPDX-License-Identifier: MIT
"""Enumerate matched projections and exactly count four-point planes.

Use all 715 determinants and 286 triplets. Rebuild all exceptional profiles,
including those which cannot raise the objective. All matchings are rebuilt.
"""
import argparse,collections,itertools as it, json,time
from functools import lru_cache
from compat_match import R,default_data,roots,value,matches
from compat_planes import all_maps,normalize,clearing,collinear

VERTS=tuple(range(13))
CELLS=tuple(it.combinations(VERTS,4))
TRIPLES={s:tuple(it.combinations(s,3)) for s in CELLS}
def counts(Z):
    occ=collections.Counter(t for s in Z for t in TRIPLES[s])
    if 10 in occ.values(): return None
    return [s for s in Z if all(occ[t]==1 for t in TRIPLES[s])]

@lru_cache(maxsize=8192)
def realfactors(p):
    return tuple(sorted(g.monic() for g,_ in p.factor() if g.number_of_real_roots()))

def rows(A,B,k,t,q):
    a,b=normalize(A,B,k,t,q)
    a,b=clearing(a,b,q,A.order,k)
    zero,one=R.zero(),R.one()
    a[A.r]=(zero,zero,one); a[12]=(zero,zero,zero)
    b[B.r]=zero; b[12]=one
    X={i:(a[i][0],a[i][1]) for i in VERTS}
    Z={i:a[i][2] for i in VERTS}
    return X,Z,b

def full(A,B,k,t,q,stats,records,profiles,export=None):
    X,Z,W=rows(A,B,k,t,q)
    ban=R.one() if q else B.ban*t.denominator()*value(A.ban,t).numerator()
    @lru_cache(None)
    def xy(i,j):return X[i][0]*X[j][1]-X[j][0]*X[i][1]
    @lru_cache(None)
    def zw(i,j,u,v):return Z[i]*W[v]-Z[j]*W[u]
    @lru_cache(None)
    def events(S,images):
        i,j,k,l=S
        a,b,c,d=images
        det=(xy(i,j)*zw(k,l,c,d)-xy(i,k)*zw(j,l,b,d)+xy(i,l)*zw(j,k,b,c)
             +xy(j,k)*zw(i,l,a,d)-xy(j,l)*zw(i,k,a,c)+xy(k,l)*zw(i,j,a,b))
        if q:return None if det%q==0 else ()
        if not det:return None
        return tuple(g for g in realfactors(det) if ban%g)
    key=tuple(sorted([A.cid[0],B.cid[0]]))
    af,bf=collinear(A),collinear(B)
    shared={h for h in A.order if len(h)==3}
    for mp in all_maps(A,B,k):
        stats['maps']+=1
        mp[A.r]=B.r
        mp[12]=12
        generic=[]
        extras=collections.defaultdict(list)
        for S in CELLS:
            f=events(S,tuple(map(mp.get,S)))
            if f is None:generic.append(S)
            else:
                for g in f:extras[g].append(S)
        profiles[key,'pairings']+=1
        common={h for h in af if tuple(sorted(mp[i] for i in h)) in bf}
        if counts(generic) is None:
            if common==shared:
                assert A.cid==B.cid==(18,8302) and shared
                stats['same_direction_collinear']+=1
            stats['collinear']+=1
            profiles[key,'collinear']+=1
            continue
        assert common==shared
        def report(g,Zs,kind):
            single=counts(Zs)
            assert single is not None
            anchors=[sum(i in s for s in single) for i in (12,A.r)]
            assert anchors==[A.cid[0],B.cid[0]],(A.cid,B.cid,t,g,mp,anchors)
            n=len(single)
            if export is not None:export(Zs,n)
            profiles[key,kind]+=1
            profiles[key,'max']=max(profiles[key,'max'],n)
            stats[kind,n]+=1
            if n>=49:
                records.append([n,kind,A.j,B.j,k,str(t),str(q),list(map(mp.get,VERTS)),str(g)])
        report(q,generic,'D' if q else 'F')
        if not q:
            for g,Zs in extras.items():report(g,generic+Zs,'E')

def run():
    start=time.monotonic()
    L=roots(default_data())
    stats=collections.Counter()
    profiles=collections.Counter()
    records=[]
    assert len(L)==113
    gen=matches(L)
    logs=[]
    masks={}
    indices={h:i for i,h in enumerate(CELLS)}
    def emit(S,n):
        bits=sum(1<<indices[h] for h in S)
        assert masks.setdefault(bits,n)==n
    for i,H in enumerate(gen):
        before=stats.copy()
        full(*H,stats,records,profiles,emit)
        A,B,k,t,q=H
        delta=stats-before
        totals={kind:sum(v for e,v in delta.items() if type(e)==tuple and e[0]==kind)
                for kind in ['D','F','E']}
        assert delta['maps']==delta['collinear']+totals['D']+totals['F']
        logs.append(dict(index=i,A=[*A.cid,A.r],B=[*B.cid,B.r],A_order=A.order,B_order=k,
                         A_parameter=str(t),B_polynomial=str(q),maps=delta['maps'],
                         collinear=delta['collinear'],**totals,
                         maximum=max((e[1] for e in delta if type(e)==tuple),default=None)))
        if i%50==49:print(i+1,stats['maps'],'time',round(time.monotonic()-start,2))
    assert len(logs)==302
    assert sum(row['B_polynomial']=='0' for row in logs)==37
    assert stats['maps']==8740 and stats['collinear']==6913
    assert stats['same_direction_collinear']==48
    assert max(row['maximum'] or 0 for row in logs)==53
    assert [sum(row[k] for row in logs) for k in ['D','F','E']]==[1727,100,1759]
    assert [profiles[k,'max'] for k in [(18,18),(18,19),(19,19)]]==[53,51,53]
    with open('compat_profiles.jsonl','w') as f:
        for row in logs:print(json.dumps(row),file=f)
    assert len(masks)==2053
    with open('compat_masks.jsonl','w') as f:
        for bits,n in sorted(masks.items()):print(json.dumps([bits,n]),file=f)
    print('distinct bitmaps',len(masks))
    print('counts',stats)
    print('profiles',profiles)
    print('elapsed',time.monotonic()-start,'largest',max(z[0] for z in records))
    print('maximal examples',sorted(records,reverse=True)[:3])
    with open('compat_records.jsonl','w') as f:
        for row in records:print(json.dumps(row),file=f)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--fresh',action='store_true',
                    help='accepted for compatibility, the replay always starts from the charts')
    ap.parse_args()
    run()

