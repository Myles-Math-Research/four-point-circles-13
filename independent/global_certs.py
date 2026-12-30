# SPDX-License-Identifier: MIT
"""Construct certificates for every distinct residual packing problem, without relabelling.
Run in a directory containing a dump from global_upper.cpp built with GLOBAL_PACK_DUMP.
"""
from pathlib import Path
from collections import Counter
import sys
import re

def bits(m):
    while m:
        b=m & -m
        yield b.bit_length()-1
        m ^= b

def certificate(k,C):
    assert all(q.bit_count()==4 and 0<q<4096 for q in C)
    assert len(C)==len(set(C))
    adj=[sum(1<<j for j,y in enumerate(C) if (x&y).bit_count()>=3) for x in C]
    def search(m,k):
        left=m
        classes=[]
        while left and len(classes)<k:
            eligible=left
            cl=[]
            while eligible:
                i=min(bits(eligible),key=lambda a:(adj[a]&left).bit_count())
                v=1<<i
                cl.append(C[i])
                left ^= v
                eligible=(eligible^v)&adj[i]
            classes.append(cl)
        if not left:
            yield 0
            yield len(classes)
            for cl in classes:
                yield len(cl)
                yield from cl
        else:
            if k==0:raise ValueError("packing found")
            x=max(bits(m),key=lambda i:(m&adj[i]).bit_count())
            yield C[x]
            yield from search(m^(1<<x),k)
            yield from search(m&~adj[x],k-1)
    return list(search((1<<len(C))-1,k))

def produce(raw,dst):
    rows = Counter(Path(raw).read_text('ascii').splitlines())
    assert sum(rows.values())==51664 and len(rows)==12763
    ordered = sorted(rows)
    samples = Path('globalSamples.lean').read_text('utf8')
    for name,idx in [('tight',1421), ('split',12283)]:
        family = re.search(rf'def {name}Input : Family := \[([0-9, ]+)\]', samples).group(1)
        k = re.search(rf'theorem {name}Upper : Bounded {name}Input ([0-9]+)', samples).group(1)
        if k+' '+family.replace(',','') != ordered[idx-1]:
            raise ValueError(f"Sample {idx} differs from {name}Input")
    print('Kernel sample inputs match rows 1421 and 12283')
    total=0
    longest=0
    with open(dst,'w',encoding='ascii',newline='\n') as out:
        for row in ordered:
            k,*C=map(int,row.split())
            code=certificate(k,C)
            total+=len(code)
            longest=max(longest,len(code))
            print(row+'|'+' '.join(map(str,code)),file=out)
    print("unique rows",len(rows),"certificate words",total,"maximum row",longest)
if __name__=="__main__":produce(sys.argv[1],sys.argv[2])


