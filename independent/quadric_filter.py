# SPDX-License-Identifier: MIT
"""Rule out every paraboloid lift in a high-degree stratum with 52+ planes.

The rows include the two coordinate centers e3,e4. A quadric containing them
has just eight coefficients. Seven independent equations give a cofactor
vector. It suffices to rule out negative determinant on that line.
"""
from itertools import combinations, permutations
from integer_poly import (O,Z,X,scale,add,mul,rem,hom,sqfree,pgcd,derivative,
                          prem,has_real,quotient)

def variation_index(p,q):
    """Difference V(-infty)-V(+infty) in the signed remainder sequence."""
    minus=[]; plus=[]
    while p:
        plus.append(p[-1]>0)
        minus.append(plus[-1] if len(p)%2 else not plus[-1])
        p,q=q,scale(prem(p,q),-1) if q else Z
    def variations(a):
        return sum(x!=y for x,y in zip(a,a[1:]))
    return variations(minus)-variations(plus)

def positive_at_roots(f,r):
    """Sturm query. At a simple root a of f the first sign change drops
    by sign(r(a)), because the next polynomial has sign(f'(a) r(a)).
    At roots of interior terms the two neighbors have opposite signs.
    """
    assert len(f)>1 and f[-1]==1 and f==sqfree(f)
    if pgcd(f,r)!=O:return False
    d=derivative(f)
    count=variation_index(f,d)
    signed=variation_index(f,rem(mul(d,r),f))
    return count==signed

def wedge(basis,row,f):
    # Coefficients of the exterior product, indexed by column masks.
    # Inserting a last column j requires moving it past the larger ones.
    out={}
    for mask,c in basis.items():
        for j,z in enumerate(row):
            if (mask>>j)&1 or not z:continue
            code=mask|(1<<j)
            s=-1 if (mask>>(j+1)).bit_count()%2 else 1
            out[code]=add(out.get(code,Z),scale(rem(mul(c,z),f),s))
    return {k:v for k,v in out.items() if v}

def cofactor(rows,f):
    """Try rows greedily, requiring a nonzero minor on the entire stratum.
    A failed search is an error. There is no pruning based on this heuristic.
    """
    a={0:O}
    used=0
    for row in rows:
        b=wedge(a,row,f)
        if any(pgcd(x,f)==O for x in b.values()):
            a=b
            used+=1
        if used==7:
            return [scale(a.get(255^(1<<i),Z),(-1)**i) for i in range(8)]
    raise ArithmeticError(('could not certify rank seven',f))

def det4(Q,f):
    t=Z
    for u in permutations(range(4)):
        inv=sum(i>j for i,j in combinations(u,2))
        x=((-1)**inv,)
        for i,j in enumerate(u):x=rem(mul(x,Q[i][j]),f)
        t=add(t,x)
    return t

def check(rows,h):
    """The polynomial h describes the retained cell in the current variable."""
    assert len(h)>1 and h==sqfree(h) and has_real(h)
    L=h[-1]
    f=tuple(x*L**(len(h)-2-i) for i,x in enumerate(h[:-1]))+O
    eq=[]
    for pt in rows:
        d=max(map(len,pt))-1
        x,y,z,w=[hom(p,X,(L,),f,d) for p in pt]
        eq.append([rem(mul(a,b),f) for a,b in
                   [(x,x),(x,y),(x,z),(x,w),(y,y),(y,z),(y,w),(z,w)]])
    a,b,c,d,e,g,i,j=cofactor(eq,f)
    Q=((scale(a,2),b,c,d),(b,scale(e,2),g,i),(c,g,Z,j),(d,i,j,Z))
    # If some remaining equations fail, the seven already suffice.
    det=det4(Q,f)
    if not positive_at_roots(f,det):
        raise ValueError(('unresolved quadric',h,det,rows))
    return len(h)-1

def regression():
    f=(-2,0,1)
    assert not positive_at_roots(f,X) and positive_at_roots(f,(2,1))
    assert not positive_at_roots(f,(-2,1)) and not positive_at_roots(f,f)
    # An elliptic paraboloid gives negative determinant. Scaling by 2
    # clears the off-diagonal denominators in x^2+y^2-zw.
    Q=(((2,),Z,Z,Z),(Z,(2,),Z,Z),(Z,Z,Z,(-1,)),(Z,Z,(-1,),Z))
    assert det4(Q,f)==(-4,)
    rows=[((1,),(k,),O,(1+k*k,)) for k in range(-3,4)]
    rows+= [((k,),(1,),O,(1+k*k,)) for k in range(-2,3)]
    try:check(rows,f)
    except ValueError as e:assert e.args[0][0]=='unresolved quadric'
    else:raise AssertionError('failed to retain a paraboloid')
    print('Quadric sign controls passed.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use default Python assertions.')
    regression()
