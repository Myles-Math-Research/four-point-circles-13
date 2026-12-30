# SPDX-License-Identifier: MIT
"""Audit the surviving projective charts against all 220 collinearity tests."""
from audit_algebra import *
from sympy import sympify
def points(d):
    return [[R1.from_expr(sympify(v)) for v in row] for row in d['pts']]
def rows(n):
    for kind in ('uni','bi'):
        with open(f'audit{n}_{kind}.jsonl') as f:
            for line in f:yield json.loads(line)
def exact_chart(d,ht):
    P=points(d)
    h=R1.from_expr(sympify(d['eq'][0])) if d['eq'] else None
    def nz(v):
        return v.prem(h) if h else v
    assert len(d['eq'])<=1
    if h:
        assert Poly(h.as_expr()).is_irreducible and Poly(h.as_expr()).count_roots()
    assert lines_ok(ht,P,nz)
    dets={(i,j,k):dot(cross(P[i],P[j]),P[k]) for i,j,k in combinations(V,3)}
    actual={v for v,e in dets.items() if not nz(e)}
    assert not set(ht)-actual
    extra=actual-set(ht)
    if not extra:
        return True, 'generic' if h is None else 'finite'
    covered={p for t in ht for p in combinations(t,2)}
    K4=[v for v in combinations(V,4) if not set(combinations(v,2))&covered]
    if len(extra)==4:
        assert len(K4)==1 and extra==set(combinations(K4[0],3)) and h
        return True,'four'
    assert len(extra)==1 and d['n']==18
    for v in K4:
        if set(next(iter(extra)))<=set(v):
            eq=[dets[T] for T in combinations(v,3) if dets[T]]
            if h: assert any(nz(e) for e in eq)
            else: assert not list(one_case(ht,P,eq))
    return False,'nineteenth'
def main():
    for n in [20,19,18]:
        H=dict(load(n))
        summary=Counter()
        labels=[]
        with open(f'audit{n}_exact.jsonl','w') as f:
            for d in sorted(rows(n),key=lambda d:d['id']):
                ok,tag=exact_chart(d,H[d['id']])
                summary[tag]+=1
                if ok:
                    labels.append(d['id'])
                    print(json.dumps(d),file=f)
        print(n,summary,labels)
if __name__=='__main__': main()
