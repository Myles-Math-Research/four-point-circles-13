"""Screen four matched circles through a fixed pair of projected labels.
All indices are zero-based within charts, and chart IDs are one-based.
All modular arithmetic here is ordinary incidence verification.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import gcd,isqrt
from functools import reduce
import ast,json,sys
ROOT=Path(__file__).resolve().parents[2]/'independent'
TABLE={r["id"]:r for r in map(json.loads,(ROOT/"audit18_exact.jsonl").read_text().splitlines())}
LINES=(ROOT/'classify18.txt').read_text().splitlines()
V=range(12)
def poly(s,t,p):
    def val(n):
        if isinstance(n,ast.Constant) and type(n.value)==int:return n.value
        if isinstance(n,ast.Name) and n.id=='t':return t
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return -val(n.operand)
        if isinstance(n,ast.BinOp):
            a,b=val(n.left),val(n.right)
            if isinstance(n.op,ast.Add):return a+b
            if isinstance(n.op,ast.Sub):return a-b
            if isinstance(n.op,ast.Mult):return a*b
            if isinstance(n.op,ast.Pow) and 0<=b<=12:return a**b
        raise ValueError(s)
    return val(ast.parse(s,mode='eval').body)%p
def det(x,y,z):
    a,b,c=x;d,e,f=y;g,h,i=z
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def triples(chart):
    return [tuple(int(x,16) for x in t) for t in LINES[chart-1].split()]
def modpoints(chart,p,t):
    row=TABLE[chart]
    if row['eq']:assert all(poly(k,t,p)==0 for k in row['eq'])
    pts=[tuple(poly(s,t,p) for s in R) for R in row['pts']]
    expected=set(triples(chart))
    if chart==8302:expected.update(combinations([0,7,10,11],3))
    actual={abc for abc in combinations(V,3) if det(*(pts[i] for i in abc))%p==0}
    assert actual==expected,(chart,p,t,actual^expected)
    return pts
def pairpoints(pts,a,b,p):
    I,J=pts[a],pts[b]
    K=next(x for x in pts if det(I,J,x)%p)
    out=[]
    for Z in pts:
        x,y,z=det(Z,J,K)%p,det(I,Z,K)%p,det(I,J,Z)%p
        inv=pow(z or x or y,-1,p)
        out.append((x*inv%p,y*inv%p,z*inv%p))
    return out
def matches(P):
    ids=[k for k,(x,y,z) in enumerate(P) if z]
    assert len(ids)==9
    def perfect(a):
        if not a:yield ();return
        i=a[0];x,y,_=P[i]
        for n,j in enumerate(a[1:],1):
            if x!=P[j][0] and y!=P[j][1]:
                for M in perfect(a[1:n]+a[n+1:]):yield ((i,j),)+M
    for k in range(9):yield from perfect(ids[:k]+ids[k+1:])
A=1; B=1
O=(0,0);I=(1,0)
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def neg(x):return (-x[0],-x[1])
def mul(x,y):
    a,b=x;c,d=y
    return a*c+B*b*d,a*d+b*c+A*b*d
def big(*q):return reduce(mul,q,I)
def dot(x,y):return reduce(add,(mul(a,b) for a,b in zip(x,y)),O)
def primitive(row):
    g=gcd(*(x for k in row for x in k))
    return row if g<2 else tuple((x//g,y//g) for x,y in row)
def eqeval(s):
    def at(n):
        if isinstance(n,ast.Constant) and type(n.value)==int:return (n.value,0)
        if isinstance(n,ast.Name) and n.id=='t':return (0,1)
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return neg(at(n.operand))
        if isinstance(n,ast.BinOp):
            x=at(n.left);y=at(n.right)
            if isinstance(n.op,ast.Add):return add(x,y)
            if isinstance(n.op,ast.Sub):return sub(x,y)
            if isinstance(n.op,ast.Mult):return mul(x,y)
            if isinstance(n.op,ast.Pow) and y[1]==0 and 0<=y[0]<=7:return big(*([x]*y[0]))
        raise ValueError(s)
    return at(ast.parse(s,mode='eval').body)
def det3(x,y,z):
    a,b,c=x;d,e,f=y;g,h,i=z
    return sub(add(big(a,e,i),add(big(b,f,g),big(c,d,h))),add(big(a,f,h),add(big(b,d,i),big(c,e,g))))
def affine(pts,a,b):
    D,E=pts[a],pts[b]
    F=next(P for P in pts if det3(D,E,P)!=O)
    Q=[]
    for w in pts:
        r=(det3(w,E,F),det3(D,w,F),det3(D,E,w))
        x,y=next(c for c in reversed(r) if c!=O)
        Q.append(primitive(tuple(mul(k,(x+A*y,-y)) for k in r)))
    return Q
def six(P,i,j):
    x,y,r=P[i];X,Y,s=P[j]
    return (sub(big(X,Y,r,r),big(x,y,s,s)),big(x,X,sub(mul(Y,r),mul(y,s))),
        big(r,s,sub(mul(y,s),mul(Y,r))),big(r,s,sub(mul(X,y),mul(x,Y))),
        big(r,s,sub(mul(x,s),mul(X,r))),big(sub(mul(x,s),mul(X,r)),Y,y))
def kernel(rows):
    basis={}
    for row in rows:
        for k,e in basis.items():
            if row[k]!=O:
                row=primitive(tuple(sub(mul(e[k],x),mul(row[k],y)) for x,y in zip(row,e)))
        if any(z!=O for z in row):
            idx=next(i for i,x in enumerate(row) if x!=O)
            basis[idx]=row
    pivots=list(basis)
    out=[]
    for j in range(6):
        if j in pivots:continue
        v=[O]*6;v[j]=I
        for k in pivots[::-1]:
            e=basis[k]
            c=neg(dot(v,e))
            v=[mul(x,e[k]) for x in v]
            v[k]=c
            v=primitive(tuple(v))
        out.append(tuple(v))
    return out
def equationQ(x):
    u,v,w,z,t,h=x
    return sub(sub(mul(u,z),mul(v,w)),mul(t,h))
def eq_pair(U,D):
    a,b=U;c,d=D
    return mul(a,c),add(mul(a,d),mul(b,c)),mul(b,d)
def sums(*polys):return tuple(reduce(add,q) for q in zip(*polys))
def klein2(x,y):
    q=equationQ(x);r=equationQ(y)
    return q,sub(sub(equationQ(tuple(map(add,x,y))),q),r),r
def eval2(q,x,y):
    return add(add(big(q[0],x,x),big(q[1],x,y)),big(q[2],y,y))
def clean(q,forbid):
    if (O,O) in forbid:return False
    if q==(O,O,O):return None
    a,b,c=q
    for u,v in forbid:
        if eval2(q,v,neg(u))==O:
            m,n=(mul(a,u),sub(mul(b,u),mul(a,v))) if u!=O else (b,c)
            if any(mul(j,m)==mul(i,n) for i,j in forbid):return False
            return eq_pair((m,n),(m,n))
    return q

def valid(q,consider,p,t):
    # A common zero of the two homogeneous quadratics forces this
    # element of the coefficient field to vanish. Its nonzero image
    # modulo a prime at one root rules out a common zero.
    def mod(x):return (x[0]+t*x[1])%p
    a,b,c=map(mod,q)
    if not(a or b or c):return len(consider)
    hits=0
    for C in consider:
        d,e,f=map(mod,C)
        if ((a*f-c*d)**2-(a*e-b*d)*(b*f-c*e))%p==0:hits+=1
    return hits
def total_bound(q,K,P,p,t):
    """Bound nonanchor four-sets through all twelve points, keeping multiplicities."""
    def mod(x):return (x[0]+t*x[1])%p
    a,b,c=map(mod,q)
    if not(a or b or c):return 495
    pts=[tuple(map(mod,p0)) for p0 in P]
    X,Y=(tuple(map(mod,d)) for d in K)
    if not a:X,Y=Y,X;a,c=c,a
    if not a:
        X=tuple((x+y)%p for x,y in zip(X,Y))
        a=b
    inv=pow(a,-1,p)
    chart=(-b*inv%p,-c*inv%p)
    r0,r1=chart
    def vmul(a,b):
        m,n=a;d,e=b
        return ((m*e+n*d+r0*m*d)%p,(n*e+r1*m*d)%p)
    def weights(row):
        u,v,w,z,r,h=row
        return ([(y*h-u*d-v*x)%p for x,y,d in pts],
                [(x*y*h-w*d*d-z*x*d)%p for x,y,d in pts])
    (Ax,Bx),(Ay,By)=weights(X),weights(Y)
    A=list(zip(Ax,Ay));B=list(zip(Bx,By))
    minors={}
    for i,j,k in combinations(V,3):
        scalar=det(pts[i],pts[j],pts[k])%p
        if scalar:minors[i,j,k]=vmul(vmul(A[i],A[j]),(A[k][0]*scalar,A[k][1]*scalar))
    same=0;once=Counter()
    for i,j,k,l in combinations(V,4):
        if not ((i,j,k) in minors and (i,j,l) in minors and (i,k,l) in minors and (j,k,l) in minors):continue
        m,n=vmul(minors[i,j,k],B[l]);s,d=vmul(minors[i,j,l],B[k])
        g,h=vmul(minors[i,k,l],B[j]);a1,b1=vmul(minors[j,k,l],B[i])
        M=(m-s+g-a1)%p;N=(n-d+h-b1)%p
        if M==0:
            same+=not N
        elif (a*N*N-b*M*N+c*M*M)%p==0:
            once[(-N*pow(M,-1,p))%p]+=1
    return same+max(once.values(),default=0)
def onepair(a,b,Z,pts,p,t):
    P=affine(pts,a,b)
    Pmod=pairpoints(Z,a,b,p)
    for v,z in zip(P,Pmod):
        d=tuple((r+t*s)%p for r,s in v)
        assert any(d) and all((d[i]*z[j]-d[j]*z[i])%p==0 for i,j in combinations(range(3),2))
    rest=[k for k in V if k!=a and k!=b]
    pairs={(i,j):six(P,i,j) for i in rest for j in rest if i!=j}
    sel={e:f for e,f in pairs.items() if e[0]<e[1] and all(Pmod[k][2] for k in e)
         and Pmod[e[0]][0]!=Pmod[e[1]][0] and Pmod[e[0]][1]!=Pmod[e[1]][1]}
    avail=[]
    for tri in combinations(rest,3):
        if all(det(*(Pmod[z] for z in three))%p for three in combinations((a,*tri),3)):
            avail.append(tri)
    count=Counter()
    minima=[]
    exceptions=[]
    for M in matches(Pmod):
        K=kernel([sel[e] for e in M])
        if len(K)>2:
            count['low_rank']+=1;exceptions.append((M,'low_rank'));continue
        x,y=K
        assert x!=y and all(dot(sel[e],v)==O for v in K for e in M)
        assert any(mul(x[i],y[j])!=mul(y[i],x[j]) for i,j in combinations(range(6),2))
        def linear(V):
            u,v,w,z,r,h=V
            return [sub(sub(mul(Y,h),mul(u,S)),mul(v,X)) for X,Y,S in P]
        LA=list(zip(linear(x),linear(y)))
        DS={(i,j):(dot(d,x),dot(d,y)) for (i,j),d in pairs.items() if i<j}
        for i,j in list(DS):
            DS[j,i]=tuple(map(neg,DS[i,j]))
        forbidden=LA+[D for (i,j),D in DS.items() if i<j and (i,j) not in M]
        q=clean(klein2(x,y),forbidden)
        if q==False:
            count['excluded']+=1;continue
        Ys=[tuple(mul(Y,z) for z in L) for (_,Y,_),L in zip(P,LA)]
        U=[]
        def cond(i,j,k):return eq_pair(Ys[i],DS[j,k])
        for i,j,k in avail:
            if (i,j) not in M and (i,k) not in M and (j,k) not in M:
                U.append(sums(cond(i,j,k),cond(j,k,i),cond(k,i,j)))
        if q is not None:
            hits=valid(q,U,p,t)
            if hits>=8:
                whole=total_bound(q,K,P,p,t)
                if whole<37:
                    count['residual'+str(whole)]+=1;continue
            if hits<8:
                count['bounded']+=1;minima.append(hits);continue
            count['finite']+=1;exceptions.append((M,'finite',hits));continue
        if U.count((O,O,O))>=8:
            count['generic']+=1;exceptions.append((M,'generic',U.count((O,O,O))));continue
        bound=max((valid(v,U,p,t) for v in (clean(q2,forbidden) for q2 in U) if v),default=0)
        if bound<8:count['bounded_line']+=1
        else:count['open']+=1;exceptions.append((M,'open',bound))
    return count,exceptions,Counter(minima)
def main():
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    chart=8302
    assert TABLE[chart]['eq']==['t**2 - t - 1']
    pts=[tuple(eqeval(s) for s in row) for row in TABLE[chart]['pts']]
    edges=set(triples(chart))
    assert len(edges)==18
    assert {tri for tri in combinations(V,3) if det3(*(pts[j] for j in tri))==O} == (
        edges|set(combinations((0,7,10,11),3)))
    orbit=(0,2,8,5,6,4,3,7,9,1,11,10)
    assert sorted(orbit)==list(V) and {tuple(sorted(orbit[j] for j in tri)) for tri in edges}==edges
    assert [orbit[j] for j in (1,2,8,9)]==[2,8,9,1]
    a=1
    neighbours=sorted({k for L in edges if a in L for k in L}-{a})
    assert len(neighbours)==10 and sum(a in e for e in edges)==5
    p=1009
    assert all(p%k for k in range(2,isqrt(p)+1))
    t=next(t for t in range(p) if (t*t-t-1)%p==0)
    Z=modpoints(chart,p,t)
    total=Counter();scores=[]
    for b in neighbours:
        count,exc,bb=onepair(a,b,Z,pts,p,t)
        assert not exc,(a,b,exc)
        assert all(k in ('excluded','bounded','bounded_line') or
                   (k.startswith('residual') and int(k[8:])<37) for k in count)
        total.update(count)
        scores.append(sum(count.values()))
        print('label',b,'matchings',sum(count.values()),dict(sorted(count.items())),flush=True)
    # Independent count via inclusion-exclusion on equal-coordinate pairs.
    expected=[]
    for b in neighbours:
        Q=pairpoints(Z,a,b,p)
        bad=[(i,j) for i,j in combinations(V,2) if Q[i][2] and Q[j][2]
             and (Q[i][0]==Q[j][0] or Q[i][1]==Q[j][1])]
        number=0
        for n in range(5):
            for exclude in combinations(bad,n):
                if len({w for e in exclude for w in e})==2*n:
                    number+=(-1)**n * (945,105,15,3,1)[n]
        expected.append(number)
    assert scores==expected and sum(scores)==3324,scores
    print('prime and image',p,t)
    print('total',sum(scores),dict(sorted(total.items())))
    print('No chart 18/8302 under the equality and degree assumptions.')
if __name__=='__main__':main()
