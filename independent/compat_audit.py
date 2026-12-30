# SPDX-License-Identifier: MIT
"""Cross-check the reconstruction orders and the final projective charts.

This supplementary test uses audit_frame.plan to obtain the orders, but
checks their geometry and all table incidences independently. It does not
establish completeness of the polynomial elimination.
"""
import ast, itertools, json
from collections import Counter
from pathlib import Path
from audit_frame import plan

V = set(range(12))

def check_order(H):
    lines = set(map(frozenset,H))
    assert len(lines)==len(H)
    assert all(len(t)==3 and t<=V for t in lines)
    assert all(len(t&u)<=1 for t,u in itertools.combinations(lines,2))
    budget,frame,order=plan(H)
    used=set(frame)
    assert len(used)==4 and used<=V
    for triangle in itertools.combinations(frame,3):
        # An outside point cannot join an exact three-point line.
        assert any(len(t.intersection(triangle))==2 for t in lines)
    singles=0
    for i,determiners in order:
        assert i in V-used and determiners
        builders=[]
        for a,b in determiners[:2]:
            assert a in used and b in used
            triple=frozenset((i,a,b))
            assert triple in lines and triple not in builders
            builders.append(triple)
        if len(builders)==1:singles+=1
        else:assert len(builders)==2 and builders[0]&builders[1]=={i}
        used.add(i)
    assert used==V and singles==budget and 1<=singles<=2
    return singles

def polynomial(s,t):
    # Parse the printed coordinates over the exact ring provided by t.
    def rec(n):
        if isinstance(n,ast.Constant) and type(n.value)==int:return t*0+n.value
        if isinstance(n,ast.Name) and n.id=='t':return t
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return -rec(n.operand)
        if isinstance(n,ast.BinOp):
            a=rec(n.left)
            if isinstance(n.op,ast.Pow):
                assert type(n.right.value)==int and n.right.value>=0
                return a**n.right.value
            b=rec(n.right)
            if isinstance(n.op,ast.Add):return a+b
            if isinstance(n.op,ast.Sub):return a-b
            if isinstance(n.op,ast.Mult):return a*b
        raise ValueError(s)
    return rec(ast.parse(s,mode='eval').body)

def det(a,b,c):
    x,y,z=a
    s,t,u=b
    l,m,n=c
    return x*t*n+s*m*z+l*y*u-x*m*u-s*y*n-l*t*z

def check_chart(H,row):
    from sympy import symbols,Poly
    from sympy.polys.rings import ring
    from sympy.polys.domains import QQ
    R,t=ring('T',QQ)
    points=[tuple(polynomial(x,t) for x in p) for p in row['pts']]
    assert len(points)==12 and all(len(p)==3 for p in points)
    assert len(row['eq'])<=1
    p=polynomial(row['eq'][0],t) if row['eq'] else None
    if p:
        f=Poly(p.as_expr())
        assert f.is_irreducible and f.count_roots()>0 and f.eval(0)!=0
    zeros=set()
    more=Counter()
    expr={}
    for tr in itertools.combinations(sorted(V),3):
        value=det(*(points[i] for i in tr))
        if p:value%=p
        expr[tr]=value
        if not value:
            zeros.add(frozenset(tr))
            more.update(itertools.combinations(tr,2))
    exact={q for q in zeros if all(more[pair]==1 for pair in itertools.combinations(sorted(q),2))}
    assert exact==set(map(frozenset,H))
    extra=zeros-exact
    if extra:
        assert row['n']==18 and row['id']==8302
        assert extra==set(map(frozenset,itertools.combinations((0,7,10,11),3)))
    if p:return f.count_roots()
    # Any additional four-point line must use six pairs not covered in H.
    # Such a line cannot occur when H has its specified exact degree.
    covered=set(pair for line in H for pair in itertools.combinations(line,2))
    for col in itertools.combinations(sorted(V),4):
        if covered.intersection(itertools.combinations(col,2)):continue
        g=R.zero
        for tr in itertools.combinations(col,3):g=g.gcd(expr[tr])
        if g.is_ground:continue
        for h,_ in g.factor_list()[1]:
            if not Poly(h.as_expr()).count_roots():continue
            assert any(not expr[tr].rem(h) and tr not in H and
                       covered.intersection(itertools.combinations(tr,2)) for tr in expr)
    return 'free'

def main():
    for n in (20,19,18):
        arrays=Path(f'classify{n}.txt').read_text().splitlines()
        charts=Path(f'audit{n}_exact.jsonl').read_text().splitlines()
        d={row['id']:row for row in map(json.loads,charts)}
        assert len(d)==len(charts)=={18:14,19:3,20:0}[n]
        tally=Counter()
        powers=Counter()
        for k,line in enumerate(arrays,1):
            H=[tuple(int(x,16) for x in entry) for entry in line.split()]
            assert len(H)==n and all(tuple(sorted(t))==t for t in H)
            tally[check_order(H)]+=1
            if k in d:
                assert d[k]['n']==n
                powers[check_chart(H,d[k])]+=1
        assert sum(powers.values())==len(charts)
        print(n,'frame parameters',tally,'chart real root counts',powers)

if __name__=='__main__':main()

