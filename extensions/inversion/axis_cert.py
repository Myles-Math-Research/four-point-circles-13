"""Check the incidence counts for inversions of stretched 13-gons. Python 3.10+."""
from itertools import combinations
from fractions import Fraction as Q

# Laurent identity 1 + sum_{j=1}^6 (z^j+z^-j) = p(z+z^-1).
P = (-1, 3, 6, -4, -5, 1, 1)
DEN = 10**12
LEFT, RIGHT = 1770912051306, 1770912051307


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def reduce_poly(a):
    v = list(a) + [0]*max(0,6-len(a))
    for i in range(len(v)-1,5,-1):
        if v[i]:
            b = v[i]
            for j,p in enumerate(P):
                v[i-6+j] -= b*p
    return tuple(v[:6])


def add(*args):
    return tuple(map(sum,zip(*args,strict=True)))


def scale(n,a):
    return tuple(n*x for x in a)


def sub(a,b):
    return add(a,scale(-1,b))


def mul(a,b):
    v = [0]*11
    for i,x in enumerate(a):
        if not x:
            continue
        for j,y in enumerate(b):
            v[i+j] += x*y
    return reduce_poly(v)


Z, ONE, W = map(reduce_poly,([0],[1],[0,1]))
C = [scale(2,ONE),W]
S = [Z,ONE]
for j in range(2,15):
    C.append(sub(mul(W,C[-1]),C[-2]))
    S.append(sub(mul(W,S[-1]),S[-2]))

ALL = [t for t in combinations(range(13),4) if sum(t)%13==0]


def data(t):
    n = add(scale(4,ONE),*(C[(i+j)%13] for i,j in combinations(t,2)))
    d = scale(2,add(*(C[i] for i in t)))
    return n,d


N,D = zip(*map(data,ALL))
i,j = ALL.index((0,1,5,7)),ALL.index((1,6,9,10))
U,V = sub(N[i],N[j]),sub(D[i],D[j])
A = [sub(mul(n,V),mul(d,U)) for n,d in zip(N,D)]


def bounds(p):
    # Input and output include integer endpoints. The divisor is DEN**degree.
    lo = hi = p[-1]
    power = 1
    for c in p[-2::-1]:
        power *= DEN
        lo,hi = c*power+min(lo*LEFT,lo*RIGHT), c*power+max(hi*LEFT,hi*RIGHT)
    return lo,hi


def sign(p):
    if p == Z:
        return 0
    lo,hi = bounds(p)
    require(lo>0 or hi<0,'interval does not separate zero')
    return 1 if lo>0 else -1


def evaluate(p,t):
    a = 0
    for c in reversed(p):
        a = a*t+c
    return a


def setup():
    require(evaluate(P,Q(LEFT,DEN)) < 0 < evaluate(P,Q(RIGHT,DEN)), 'no sign change')
    require(0 < LEFT < RIGHT < 2*DEN,'invalid interval')
    require(add(ONE,*C[1:7]) == Z, 'root-of-unity identity')
    require(C[13:]==C[:2] and S[13:]==S[:2], 'periodicity')
    require(len(ALL)==55,'wrong number of four-sets')
    require(sign(V)==1 and sign(add(U,V))==-1,'X must be less than -1')


def check():
    setup()
    cases = [
        [(1,2,11,12)],
        [(0,1,2,10),(0,3,11,12)],
        [(1,6,7,12),(2,6,8,10),(3,5,7,11)],
        [(0,1,5,7),(0,6,8,12),(1,6,9,10),(3,4,7,12)],
    ]
    for k,want in enumerate(cases,1):
        a = A[ALL.index(want[0])]
        require(sign(a)==1,'nonpositive axis correction')
        got = [t for t,b in zip(ALL,A) if sign(sub(b,a))==0]
        require(got==want and len(got)==k,'wrong fiber')
        print('k =',k,'circles =',55-k,'incidences',got)
        print('  B_T =',a)
    print('U =',U,'V =',V)
    print('All polynomial identities and signs passed.')


if __name__ == '__main__':
    check()
