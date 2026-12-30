# SPDX-License-Identifier: MIT
"""Check necessary sign identities of the rank-three determinant.
Applies even when there are unselected lines with four or more points.
"""
from collections import Counter
from itertools import combinations, permutations
from sys import argv
from orchard_xor import D,V,read,data

def atoms():
    for i,t in enumerate(combinations(V,3),1):
        for a,b,c in permutations(t):
            z = int(a>b) ^ int(b>c) ^ int(a>c)
            yield (a,b,c),(1<<i)^z
A=dict(atoms())

def relations(ts):
    for a,b,c in ts:
        rest = [i for i in V if i not in (a,b,c)]
        i=rest[0]
        for u,v,w in ((a,b,c),(b,a,c)):
            x=A[u,v,i]^A[u,w,i]
            for j in rest[1:]:
                yield (u,v,w,i,j), x^A[u,v,j]^A[u,w,j]

def proof(ts):
    piv,rels={},[]
    for t,r in relations(ts):
        u=1<<len(rels)
        rels.append(t)
        while r>1:
            k=r.bit_length()
            if k not in piv:
                piv[k]=(r,u)
                break
            s,v=piv[k]
            r^=s
            u^=v
        if r==1:
            return [x for j,x in enumerate(rels) if u>>j&1]
    return None

def replay(ts,pr):
    count=Counter()
    sign=0
    for a,b,c,i,j in pr:
        if tuple(sorted((a,b,c))) not in ts or len({a,b,c,i,j})!=5:
            return False
        for u in (b,c):
            for v in (i,j):
                k=tuple(sorted((a,u,v)))
                count[k]+=1
                sign+=int((a,u,v) in [(k[0],k[2],k[1]),(k[1],k[0],k[2]),(k[2],k[1],k[0])])
    return sign%2==1 and all(v%2==0 for v in count.values())

def run(n):
    every=(D/f'classify{n}.txt').read_text('ascii').splitlines()
    reject=[]
    keep=[]
    lengths=Counter()
    for i,line in enumerate(every,1):
        ts=read(line)
        data(ts)
        pr=proof(ts)
        if pr:
            if not replay(ts,pr): raise ValueError(i)
            lengths[len(pr)]+=1
            reject.append(str(i)+' '+' '.join(''.join(format(x,'x') for x in e) for e in pr))
        else:
            keep.append(str(i))
    print(f'level {n}: excluded {len(reject)}, kept {len(keep)}. Sizes {lengths}',flush=True)
    for title,rows in [('drop',reject),('keep',keep)]:
        (D/f'orchard{n}.orientation.{title}').write_text(''.join(s+'\n' for s in rows),encoding='ascii')

if __name__=='__main__':
    for n in (map(int,argv[1:]) if len(argv)>1 else (20,19,18)):
        run(n)

