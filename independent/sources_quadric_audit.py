# SPDX-License-Identifier: MIT
"""Optional regression tests of the Sturm query and seven-row quadric test.

Run with python -B sources_quadric_audit.py, SymPy 1.14.0. This file
imports integer_poly.py and quadric_filter.py without modifying either.
It is an additional implementation check, not a completeness argument.
"""
from itertools import product
from random import Random
import sympy as sp
import quadric_filter as q
from integer_poly import X, O, add, scale, mul, sqfree

x = sp.symbols("x")


def poly(a):
    return sp.Poly.from_list(list(reversed(a or [0])),x,domain=sp.QQ)


def check_queries():
    rng = Random(513)
    pos = neg = common = 0
    for _ in range(220):
        degree = rng.randrange(1,7)
        raw = tuple(rng.randint(-10,10) for _ in range(degree))+(1,)
        f = sqfree(raw)
        r = tuple(rng.randint(-3,3) for _ in range(rng.randint(1,6)))
        r += (rng.choice([-3,-2,-1,1,2,3]),)
        F,D = poly(f),poly(r)
        assert F == poly(raw).sqf_part()
        if F.gcd(D).degree()>0:
            # Shared factors are conservatively rejected, even when nonreal.
            assert not q.positive_at_roots(f,r)
            common += 1
            continue
        # Isolate roots of the square-free product over QQ. An interval
        # containing a root of F but no root of D has constant D-sign.
        expected = True
        num = 0
        for (a,b),_ in (F*D).sqf_part().intervals(eps=sp.Rational(1,100)):
            if not F.count_roots(a,b):
                continue
            assert not D.count_roots(a,b)
            value = D.eval((a+b)/2)
            assert value
            expected &= bool(value>0)
            num += 1
        assert num == F.count_roots(-sp.oo,sp.oo)
        assert q.positive_at_roots(f,r)==expected, (f,r,expected)
        if expected:
            pos += 1
        else:
            neg += 1
    print("Monic Sturm checks with coprime polynomials",pos+neg)
    print("Positive at all real roots",pos)
    print("Negative at some real root",neg)
    print("Conservative shared-factor rejections",common)


def check_quadrics():
    # Nine rows plus the two coordinate centers on
    # x^2 + (shift+t)y^2 = z w, with a^2 t^2 = 2.
    # The determinant of twice this form is -4(shift+t).
    # Exclusion is sound exactly when both roots make it positive.
    for a,shift in product((1,2,3),(-4,0,4)):
        h = sqfree((-2,0,a*a))
        t = add((shift,),X) if shift else X
        rows = []
        for i,j in product(range(-1,2),repeat=2):
            I,J = scale(O,i),scale(O,j)
            value = add(mul(I,I),mul(t,mul(J,J)))
            rows.append((I,J,O,value))
        try:
            q.check(rows,h)
            excluded = True
        except ValueError as e:
            assert e.args[0][0]=='unresolved quadric'
            excluded = False
        assert excluded==(shift<0)
        print(f"a={a} shift={shift} excluded={excluded}")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    q.regression()
    check_queries()
    check_quadrics()
