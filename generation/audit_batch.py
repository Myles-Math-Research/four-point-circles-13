# SPDX-License-Identifier: MIT
"""Generate encoded integer polynomial identities for Lean's Audit.Cert.batch."""
from audit_cert import tables,build,chart,plan,cross,dot,V
from pathlib import Path
import argparse

def digits(data):
    return int(''.join(format(i,'x') for i in data),16)
def groups(L):
    return digits(i for t in reversed(L) for i in t)
def pack(H,cert):
    target,D,w=cert
    s,base,moves=plan(H)
    a,b,c,d=base
    o=next(j for j in V if tuple(sorted((a,b,j))) in H and tuple(sorted((c,d,j))) in H)
    codes=[]
    for i,rr in moves:
        if len(rr)==1:
            j,l=rr[0]
            outside=next(w for w in V if w not in (i,j,l))
            codes.append((15,i,j,l,outside))
        else:codes.append((i,*rr[0],*rr[1]))
    frame=groups([(*base,o)]+codes)
    coeff,e,f=D
    assert e<64 and f<64
    bits=max([abs(z).bit_length() for p in w for z in p.values()]+[1])
    data=(bits<<29)|(f<<23)|(e<<17)|int(s==2)<<16|(digits(target) if target else 0)
    _,P,E=chart(H)
    used={tuple(sorted((i,*r))) for i,rr in moves for r in rr[:2]}
    L=[(u,v,t) for u,v,t in sorted(set(H)-used) if dot(P[u],cross(P[v],P[t]))]
    assert len(L)==len(w)
    weights=[]
    for t,p in zip(L,w):
        if not p:continue
        assert len(p)<1024
        payload=0
        for (i,j),z in p.items():
            assert 0<=min(i,j) and max(i,j)<64
            h=(abs(z)<<13)|(int(z<0)<<12)|(i<<6)|j
            payload=(payload<<(bits+13))|h
        weights.append('0x'+format((payload<<22)|(len(p)<<12)|digits(t),'x'))
    return f'  (0x{groups(H):x},0x{frame:x},0x{data:x},{coeff},['+','.join(weights)+'])'
def records(n,allcases):
    for k,H in tables(n,allcases):
        cert=build(H)
        if cert is None:continue
        yield k,pack(H,cert)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=18)
    p.add_argument('--limit',type=int,default=4)
    p.add_argument('--offset',type=int,default=0)
    p.add_argument('--all',action='store_true')
    p.add_argument('--native',action='store_true')
    args=p.parse_args()
    n=args.n
    out=['-- SPDX-License-Identifier: MIT','import auditBatch','namespace Audit.Cert',
         'set_option maxHeartbeats 6000000','set_option maxRecDepth 8192','def records : List Record := [']
    cases=[]
    for j,(k,r) in enumerate(records(n,args.all)):
        if j<args.offset:continue
        cases.append(f'  -- index {k}\n{r}')
        if len(cases)==args.limit:break
    out.append(',\n'.join(cases)+']')
    tactic='native_decide' if args.native else 'decide +kernel'
    out.append(f'theorem good : records.all (valid {n}) = true := by {tactic}')
    out.append(f'theorem banned : ∀ k ∈ records.map Prod.fst, Reject {n} k := batch good')
    out.append('#print axioms banned\nend Audit.Cert')
    Path('auditTrial.lean').write_text('\n'.join(out)+'\n',encoding='utf8',newline='\n')
    print(f'{len(cases)} cases')
if __name__=='__main__':main()
