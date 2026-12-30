# SPDX-License-Identifier: MIT
from compat_cost import *
@lru_cache(None)
def jmin(z,P):
    a,b=z
    r=rem(mul(a,a),P)
    s=rem(mul(a,b),P)
    t=rem(mul(b,b),P)
    M=add(sub(r,s),t)
    N=rem(mul(s,sub(a,b)),P)
    return sig((rem(mul(mul(M,M),M),P),rem(mul(N,N),P)),P)
def inv(A,q):return jmin(canon(A.ratio(*q),A.P),A.P)
def main():
    marks=[m for m in rep if m.P]
    ids={A:{q:inv(A,q) for q in combinations(A.idx,4)} for A in marks}
    print('subsets',sum(len(L) for L in ids.values()),'unique',len({p for L in ids.values() for p in L.values()}))
    freqs=Counter(tuple(sorted(ids[A].values())) for A in marks)
    print('histograms',len(freqs),'max',max(freqs.values()),'multiplicities',Counter(freqs.values()))
    res=Counter()
    J={A:Counter((tuple(sorted(A.shape[i] for i in q)),f) for q,f in L.items()) for A,L in ids.items()}
    for i,B in enumerate(marks):
        for A in marks[:i+1]:
            if B.shape!=A.shape:continue
            U=orders(B.shape,A.pattern)
            res['prior marks']+=1
            res['before']+=len(U)
            if J[A]!=J[B]:continue
            res['compatible marks']+=1
            res['after']+=len(U)
            for f in U:
                p=dict(zip(A.frame,f))
                if any(ids[B][tuple(sorted(p[i] for i in q))]!=v for q,v in ids[A].items()):continue
                res['preserve all']+=1
                x=B.values(f)
                if match(A,x,B.P):res['true matches']+=1
    print(res)
    print('group counts',Counter(A.shape for A in marks))
if __name__=='__main__':main()
