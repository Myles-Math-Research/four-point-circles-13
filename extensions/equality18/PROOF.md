# Equality at 55, exclusion of the projection with a four-point line

**Scope.** Conditional on the original paper's chart coverage and the proved pair bound, an equality configuration of 13 real plane points cannot have a center of degree 18 whose inversion is type 18/8302. This excludes the only level-18 type with a further line of size four. It says nothing by itself about the other thirteen level-18 types or the all-low-degree case.

Run `python -B extensions/equality18/verify8302.py` from the project root, with assertions enabled. This uses only the Python standard library and the existing `audit18_exact.jsonl` and `classify18.txt` in [the independent checks](../../independent). The recorded run is in `replay8302.txt`. The source SHA-256 is `8bf9bcb0e6fc4b7f7d59cf2fc63d8063f8a193cb291ef204f726cdc48bb5c4a7`. No Lean verification of this extension has been attempted.

## Counting

Count exact four-point circles and exact four-point lines together. An extremizer for circles remains an extremizer for this larger count by the original upper bound. A second center of degree at least 18 would force at most 53 blocks by the original pair result. With one center of degree 18, the deficits of the other twelve degrees from 17 therefore sum to
$12\cdot17-(4\cdot55-18)=2$.
Invert at the center. There are 18 exact three-point lines and 37 four-point circles. The four labels $1,2,8,9$ on five three-point lines lie in one orbit of the three-line table, verified by the explicit permutation in the script. Some label in this orbit has degree 17. Relabel it as 1 before applying chart coverage. No symmetry of one chosen real affine drawing is required.

Write $i=1$. The 12 residual circles at $i$ give 36 incidences with other labels. Ten labels share an anchor triple with $i$. If each of those ten belonged to at most three residual circles with $i$, even five incidences for the last label would give only 35. Choose a triple-neighbor $j$ with four incidences. The third point on $ij$ cannot occur on such a circle. The other nine labels therefore give four disjoint matched pairs and one unused label. Two pairs cannot overlap because the two circles would share three points. No matching edge may form a collinear triple with $i$ or $j$.

## Four linear equations and one quadratic

Use homogeneous coordinates with $i=(1,0,0)$, $j=(0,1,0)$. The Euclidean circular points are a conjugate pair. Neither belongs to the new line $Z=0$ through two finite real labels. Thus one is $(r,s,1)$, where neither coordinate can be real, since a real line through a circular point would be the original line at infinity. Write $s=u+vr,\ rs=w+zr$ with real coefficients and set $t=uz-vw$. Here $t$ is unrelated to the chart parameter. The original line at infinity has equation $A=Y-uZ-vX=0$ and contains no input point. Put $B=XY-wZ^2-zXZ$. The conics through the circular points have basis $XA,YA,ZA,B$. Indeed the first three span the multiples of $A$, and $B$ does not vanish identically on $A$ since $v\ne0$.

Homogenize the coefficients as $(u,v,w,z,t,h)$ with $h\ne0$, using $A=hY-uZ-vX$, $B=hXY-wZ^2-zXZ$, $q=uz-vw-th=0$. For labels $k,l$, the expression
$$
D_{kl}=(B_k Z_l A_l-B_l Z_k A_k)/h
$$
is linear in the six coordinates after replacing $uz-vw$ by $th$. Its coefficients are given by `six`. Imposing incidence with $i,j$ leaves precisely the pencil spanned by $ZA,B$. At a matched endpoint $ZA$ is nonzero, so it determines a unique member of this pencil. A matched pair gives $D_{kl}=0$. For every other pair among the ten remaining labels this quantity must be nonzero. A pair containing the third point at infinity has nonzero determinant directly. Every other unmatched pair would contain a matched endpoint and give a fifth point on one of the four required circles.

The script enumerates all 3324 matches. A second count uses inclusion-exclusion on the disallowed edges. A disjoint set of $r$ fixed edges lies in $(9-2r)!!$ matchings. All four-row systems have rank four over $\mathbb Q[\alpha]$, $\alpha^2=\alpha+1$. Elimination uses integral operations and removes only nonzero common integer factors. Both basis vectors of each nullspace are tested independently for membership and independence. This leaves a binary homogeneous quadratic $q$. All nonzero linear requirements are checked by `clean`. If $L=us+vr$ divides $q=as^2+bsr+cr^2$, the other factor is proportional to $au s+(bu-av)r$ for $u\ne0$, or $bs+cr$ for $u=0$. Only that second factor, squared, remains. Both roots are excluded if it too is forbidden.

## Independent necessary incidence tests

For a circle through $i$ avoiding $j$ the other labels $k,l,m$ must satisfy
$$
Y_k A_k D_{lm}+Y_l A_l D_{mk}+Y_m A_m D_{kl}=0
$$
by expanding the determinant on $YA,ZA,B$. Thus at least eight of these binary quadratics vanish at the same projective parameter. Reject candidates containing collinear triples or a matched pair. For a nonzero quadratic $q$, every successful test must have zero homogeneous resultant with $q$. For $q$ identically zero, either eight tests are identities or a successful nonidentity can be used in place of $q$. Both alternatives are checked.

The chart polynomial is irreducible over the rationals. All zero identities used as necessary conditions persist under reduction $\alpha\mapsto383\bmod1009$, checked in the script. No real solution is specialized directly. For the last 16 possibilities consider all four-subsets with no collinear triple and take the determinant of the rows $XA,YA,ZA,B$. These are homogeneous quartics. Choose a parameter chart for which the leading coefficient of the binary quadratic is nonzero modulo 1009. It is therefore also nonzero in characteristic zero, so no solution is lost at infinity. Reduce the quartics to linear remainders modulo the quadratic. If a family vanishes at one root in characteristic zero, the coefficient rows of all its remainders have rank at most one. This rank bound survives reduction, since the only divisions use a leading coefficient nonzero modulo the prime. Any nonzero reduced linear remainder must still have a root of the quadratic as its zero by the resultant identity. Thus one may count all identically zero remainders and add the largest class vanishing at a single residue root. This gives an upper bound even when reduction produces extra zeros or several points lie on one circle. The script checks every projected homogeneous row is proportional by a nonzero factor to its normalized reduction and that no additional collinear triple arises.

## Result and remaining work

The four matching equations exclude 1114 cases by forbidden linear conditions. Insufficient extra circles through $i$ exclude 2192 cases with a nonzero quadratic and two with an identity. The other 16 have residual upper bounds $21,23,25,26,28,32$ twice each and $36$ four times. None reaches 37.

Further work could extend the field arithmetic to the other finite charts, handle matches of rank below four and treat the two free charts separately. These tasks have not been carried out here. This calculation does not form part of the frozen proof of $a(13)=55$.
