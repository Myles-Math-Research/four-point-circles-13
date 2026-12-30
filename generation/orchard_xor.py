# SPDX-License-Identifier: MIT
"""Necessary projection-sign test for *selected* exact three-point lines.
No assumption that other lines are ordinary. Standard Python 3.10+.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from sys import argv

D = Path(__file__).resolve().parent
V = range(12)
EDGES = list(combinations(V, 2))
LABELS = '0123456789ab'

def read(line):
    raw = [tuple(LABELS.index(x) for x in t) for t in line.split()]
    if not all(len(t)==3 and t[0]<t[1]<t[2] for t in raw):
        raise ValueError(line)
    return raw

def data(raw):
    third = [[-1]*12 for _ in V]
    for t in raw:
        for x,y in combinations(t,2):
            if third[x][y] != -1:
                raise ValueError("repeated pair")
            third[x][y] = third[y][x] = sum(t)-x-y
    return third

def ordinary(M,p,q):
    # Every point collinear with p,q would form a leave triangle with them.
    return M[p][q] < 0 and all(x in (p,q) or M[p][x]>=0 or M[q][x]>=0 for x in V)

def signs(M,p,q):
    # The label of a coordinate is the smaller of its two known indices,
    # or the sole known index. Distinct labels with equal coordinate can
    # occur on an unrecorded line. Only strictly unequal coordinates are read.
    X,Y = ([min(i,c) if c>=0 else i for i,c in enumerate(M[u])] for u in (p,q))
    def code(a,b,s):
        if a==b:
            raise ValueError("coincident labels for a selected skew pair")
        if a>b: return code(b,a,s)^1
        return 1 << (1+s+((b*(b-1))>>1)+a)
    def bit(i,j):
        return code(X[i],X[j],0) ^ code(Y[i],Y[j],66)
    return X,Y,bit

def contradiction(raw,M,p,q):
    X,Y,B = signs(M,p,q)
    piv = {}
    for i,t in enumerate(raw):
        if p in t or q in t:
            continue
        a,b,c=t
        ab,ac,bc = B(a,b),B(a,c),B(b,c)
        for j,v in enumerate((ab^ac,ab^bc)):
            dep=1<<(2*i+j)
            while v>1:
                k=v.bit_length()
                if k not in piv:
                    piv[k]=(v,dep)
                    break
                e,z=piv[k]
                v ^= e
                dep ^= z
            if v==1:
                return dep
    return 0

def replay(raw,p,q,dep):
    # Independent check. No bit arithmetic for the sign equations.
    through = {u:[] for u in (p,q)}
    for t in raw:
        if p in t and q in t: return False
        for u in (p,q):
            if u in t: through[u].append(tuple(x for x in t if x!=u))
    labels = [{x:min(e) for e in through[u] for x in e} for u in (p,q)]
    if any(i not in (p,q) and all(i not in a for a in labels) for i in V):
        return False
    if dep >> (2*len(raw)): return False
    sign=0
    terms=Counter()
    for i,(a,b,c) in enumerate(raw):
        for j,pair in enumerate([(a,c),(b,c)]):
            if not dep >> (2*i+j)&1: continue
            if p in (a,b,c) or q in (a,b,c): return False
            for u,v in [(a,b),pair]:
                for d,L in enumerate(labels):
                    x,y = L.get(u,u),L.get(v,v)
                    if x==y: return False
                    sign += int(x>y)
                    terms[d,min(x,y),max(x,y)] += 1
    return sign%2==1 and all(x%2==0 for x in terms.values())

def exclude(raw):
    M=data(raw)
    for p,q in EDGES:
        if not ordinary(M,p,q): continue
        dep=contradiction(raw,M,p,q)
        if dep:
            if not replay(raw,p,q,dep): raise ValueError((raw,p,q,dep))
            return p,q,dep
    return None

def run(n):
    selected=(D/f'classify{n}.txt').read_text(encoding='ascii').splitlines()
    certs,passed=[],[]
    for i,line in enumerate(selected,1):
        raw=read(line)
        if len(raw)!=n: raise ValueError(i)
        w=exclude(raw)
        if w:
            p,q,z=w
            certs.append(f'{i} {p} {q} {z}')
        else:
            passed.append(str(i))
    for title,rows in [('drop',certs),('keep',passed)]:
        (D/f'orchard{n}.{title}').write_text(''.join(s+'\n' for s in rows),encoding='ascii')
    print(f'{n}: excluded {len(certs)}, kept {len(passed)}, total {len(selected)}',flush=True)

if __name__=='__main__':
    for n in (map(int,argv[1:]) if len(argv)>1 else (20,19,18)):
        run(n)

