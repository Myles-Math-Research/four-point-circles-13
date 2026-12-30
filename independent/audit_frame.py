# SPDX-License-Identifier: MIT
"""Construct a guaranteed projective frame and recover the remaining points."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys
V=tuple(range(12))
FULL=(1<<12)-1
bit=[1<<i for i in V]
def load(n):
    for k,line in enumerate(Path(f'classify{n}.txt').read_text().splitlines(),1):
        yield k,[tuple(int(c,16) for c in x) for x in line.split()]
def prepare(ht):
    pp=[[] for i in V]
    for a,b,c in ht:
        for i,j,k in [(a,b,c),(b,c,a),(c,a,b)]:
            pp[i].append((bit[j]|bit[k],j,k))
    # frame candidates that already determine a fifth point
    bases=[]
    for i in V:
        for (_,a,b),(_,c,d) in combinations(pp[i],2):
            # a,b through i and c,d through i. Every triple of this frame
            # is certified non-collinear by one of these two exact lines.
            bases.append((a,b,c,d))
    return pp,bases
def plan(ht):
    pp,bases=prepare(ht)
    def available(mask):
        op=[]
        for i in V:
            if mask&bit[i]: continue
            lines=[(a,b) for m,a,b in pp[i] if m&mask==m]
            if len(lines)>=2:
                return [(i,lines)]
            if lines: op.append((i,lines))
        return op
    memo=set()
    def rec(mask,budget):
        if mask==FULL: return []
        if (mask,budget) in memo:return None
        memo.add((mask,budget))
        for i,lines in available(mask):
            free=len(lines)==1
            if free>budget: break
            sub=rec(mask|bit[i],budget-free)
            if sub is not None:
                return [(i,lines)]+sub
        return None
    for budget in range(4):
        for base in bases:
            sol=rec(sum(bit[i] for i in base),budget)
            if sol is not None:
                return budget,base,sol
    raise ValueError(ht)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        c=Counter()
        for k,ht in load(n):
            sol=plan(ht)
            if c[sol[0]]==0:print('first',n,k,sol)
            c[sol[0]]+=1
        print(n,c)
