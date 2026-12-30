# SPDX-License-Identifier: MIT
"""Count mixed directions using only the homogeneous cross-ratio rules."""
from collections import Counter
import json
from pathlib import Path
from integer_poly import Z,O,compose,cancel,det2,rem,pgcd
import recheck_pairs as R
from sources_tail import marks

def main():
    M=marks()
    rows=[e for e in map(json.loads,Path("sources_pairs.jsonl").read_text('ascii').splitlines())
          if e['kind']=='FD']
    expected={(r['i'],r['j'],tuple(r['sigma'])):r for r in rows}
    assert len(expected)==len(rows)==85
    found=set()
    counters=Counter()
    for i,A in enumerate(M):
        if A.P:continue
        rules=[cancel(compose(z,*A.inv,Z)) for z in A.expected]
        for j,B in enumerate(M):
            if not B.P or B.shape!=A.shape:continue
            for seq in R.orders(B.shape,A.pattern):
                counters['total']+=1
                p=B.values(seq)
                for k in range(1,len(p)):
                    a,b=compose(rules[k],*p[0],B.P)
                    c,d=p[k]
                    e=rem(det2(a,b,c,d),B.P)
                    if e:
                        assert pgcd(e,B.P)==O
                        counters['obstruction_at_'+str(k+3)]+=1
                        break
                else:
                    key=i,j,tuple(B.frame.index(x) for x in seq)
                    assert key not in found
                    found.add(key)
                    entry=expected[key]
                    U,V=compose(A.inv,*p[0],B.P)
                    assert pgcd(V,B.P)==O and pgcd(tuple(entry['V']),B.P)==O
                    assert tuple(entry['g'])==B.P
                    assert not rem(det2(U,V,tuple(entry['U']),tuple(entry['V'])),B.P)
                    counters['survive']+=1
    assert found==expected.keys() and counters['total']==59592
    print(dict(counters))

if __name__=='__main__':main()

