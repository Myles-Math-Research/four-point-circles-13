# Four-point circles with a prescribed number of four-point lines

For a set of thirteen distinct real planar points let $c$ count the circles
and $k$ count the lines containing **exactly** four points of the set.
For each $0\le k\le4$ the maximum of $c$ at fixed $k$ is
$$
55-k.
$$
The upper bound follows from the combined circle-and-line bound $c+k\le55$.
We prove sharpness by changing the stretch of a regular thirteen-gon and
using one common center of inversion. We also prove a limitation of this
construction, without assuming that all maximizers arise this way.

## The circles before inversion

Use any root $w$ of
$$
p(W)=W^6+W^5-5W^4-4W^3+6W^2+3W-1
$$
in $(1.770912051306,1.770912051307)$. Direct rational evaluation gives
opposite signs at the two endpoints. Put
$s=\sqrt{4-w^2}/2$, $\zeta=w/2+is$ and write
$\zeta^j=x_j+i v_j$. Then
$1+\sum_{j=1}^6(\zeta^j+\zeta^{-j})=p(w)=0$ by the recurrence
$C_0=2$, $C_1=w$, $C_{j+1}=w C_j-C_{j-1}$ for $C_j=2x_j$.
Multiplying by $\zeta^6$ gives the sum of all powers from zero through
twelve. Hence $\zeta$ has order thirteen.

Fix $b>0$, $b\ne1$. The starting points are
$P_j=(x_j,bv_j)$, $0\le j<13$. A line meets this ellipse in at most
two points. Let $\mathcal T$ consist of the four-element index sets
$T$ with sum zero modulo thirteen. Translation of all indices by $j$
changes the sum by $4j$, so
$|\mathcal T|=\binom{13}{4}/13=55$.

For $T\in\mathcal T$ define
$$
N_T=4+\sum_{\{i,j\}\subset T} C_{i+j},\qquad
D_T=2\sum_{i\in T} C_i,\qquad
L_T(x,v)=\frac{N_T-D_Tx+4v\sum_{i\in T}v_i}{8}.
$$
The sum in $N_T$ uses all six unordered pairs. Indices are read modulo
thirteen. For $z=x+iv$ with $|z|=1$,
$$
-4z^2\big(v^2-L_T(x,v)\big)=\prod_{j\in T}(z-\zeta^j).
$$
Indeed the product of the four roots is one. Its two middle symmetric
sums of degrees one and three are complex conjugates, and the symmetric
sum of degree two is real by pairing complementary pairs. Substituting
$x=(z+z^{-1})/2$ and $v=(z-z^{-1})/(2i)$ gives the displayed identity.

In physical coordinates $(x,bv)$ the equation
$$
x^2+b^2v^2-1-(b^2-1)L_T(x,v)=0 \tag{1}
$$
defines an ordinary circle, since the quadratic part is the squared
Euclidean norm and the equation contains four distinct points.
Its restriction to the ellipse is $(b^2-1)(v^2-L_T)=0$, so it contains
exactly the four indexed points of $T$. These are all the four-point
circles by the combined bound. Alternatively, the restriction of any
circle to the ellipse, multiplied by $-4z^2/(b^2-1)$, is a monic quartic
with constant term one, so four distinct roots must have product one.

## A single center giving four examples

Write $I=\{0,1,5,7\}$ and $J=\{1,6,9,10\}$. Define
$$
U=N_I-N_J,\quad V=D_I-D_J,\quad X=U/V,\quad B_T=VN_T-UD_T .
$$
Here $V>0$ and $U+V<0$, so $X<-1$. For each row take $T$ to be the
**first** entry. The row lists every $T'$ such that $B_{T'}=B_T$.

| $k$ | Index sets in the row | $c$ |
|---:|---|---:|
| 1 | $(1,2,11,12)$ | 54 |
| 2 | $(0,1,2,10)$, $(0,3,11,12)$ | 53 |
| 3 | $(1,6,7,12)$, $(2,6,8,10)$, $(3,5,7,11)$ | 52 |
| 4 | $(0,1,5,7)$, $(0,6,8,12)$, $(1,6,9,10)$, $(3,4,7,12)$ | 51 |

Each listed $B_T$ is positive. Choose
$$
b^2=1+\frac{8V(X^2-1)}{B_T},\quad O=(X,0),\qquad
Q_j=\frac{P_j-O}{\|P_j-O\|^2}.
$$
This is a positive stretch with $b>1$, and $O$ lies outside the ellipse.
At $O$, the left side of (1) for $T'$ equals
$(X^2-1)(1-B_{T'}/B_T)$. Thus exactly $k$ circles contain $O$.

The map to $Q_j$ is translation followed by unit inversion, an involution
after the translation is removed. In translated coordinates an equation
$\alpha\|p\|^2+\ell\cdot p+\gamma=0$ becomes
$\gamma\|q\|^2+\ell\cdot q+\alpha=0$ on substituting
$p=q/\|q\|^2$. Every resulting equation under consideration contains at
least four points, so no degenerate locus occurs. This substitution
preserves incidence in both directions and maps distinct equations up to
scale to distinct equations up to scale. A circle through $O$ maps to a
line. Every other circle maps to a circle. The points $Q_j$ therefore
have the stated counts. For $k=0$ keep the original $P_j$ with $b=2$.

The integer arithmetic in [axis_cert.py](axis_cert.py) verifies the table.
All polynomial products are reduced modulo $p$. A zero remainder proves
equality. Every nonzero difference used in a comparison has a strictly
signed interval on the rational interval for $w$, checked by Horner
evaluation with integer endpoints. No test presumes irreducibility of $p$.

## Why this family stops at four

A stronger statement about these examples is that **no** inversion center
off the thirteen starting points lies on five of their four-point circles,
for any $b>0$, $b\ne1$. The following finite argument includes centers
off the symmetry axis.

Write the center as $(x,bs y)$, and put $R=4-w^2$,
$S_j=v_j/s$, $G_T=R\sum_{i\in T}S_i$. The $S_j$ obey the recurrence of
the $C_j$ with $S_0=0$, $S_1=1$. The circles through this center have
a common value $q=N_T-D_Tx+G_Ty$. Subtracting two equations for $q$
gives $(D_j-D_i)x+(G_i-G_j)y=N_j-N_i$, where $i,j$ now denote
four-sets.

If five circles passed through such a center, each two of their index
sets would share at most one index, since distinct circles meet in at
most two points. Some triple must give two independent difference
equations. Otherwise all five equations (1) differ from the first by
multiples of a single affine linear form. The form is nonconstant
because the circles are distinct and share the center. Any starting
point on two circles then lies on all five. If no point is shared the
five sets require 20 distinct points. A single shared point still
requires $1+5\cdot3=16$. Both are impossible.

For a triple giving independent differences, let $h$ be its nonzero
determinant and $a,c$ the Cramer numerators for $x,y$. Write $e=hq$.
Equation (1) implies
$$
b^2\big(2Rc^2-eh\big)=8(h^2-a^2)-eh .
$$
If both factors on the two sides vanish, $x^2+s^2y^2=1$ and the center
is on the ellipse and a four-point circle. The quartic identity forces
it to be a starting point. Otherwise both factors must have the same
strict sign. For each surviving triple, count the four-sets satisfying
$hN_T-aD_T+cG_T=e$. The exact result from
[axis_limit.py](axis_limit.py) is below.

| Triple classification | Count |
|---|---:|
| Two sets share at least two indices | 19,976 |
| Remaining triples with zero determinant | 15 |
| Excluded by the strict sign test | 4,560 |
| Exactly three incident circles | 1,592 |
| Exactly four incident circles | 92 |
| Total | 26,235 |

The entries count triples, so repeated descriptions of a center are
harmless. This rules out a fifth circle through the center in this
family. The argument gives no additional upper bound for arbitrary
thirteen-point sets with $k\ge5$.

## Reproduction

Run `python -B axis_cert.py` and `python -B axis_limit.py` with Python
3.10 or later. Both scripts use only the standard library. The
geometric argument above and the finite integer checks are separate
from the Lean proof of the combined bound.
