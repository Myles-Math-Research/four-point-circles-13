# A continuum of geometrically distinct 55-circle examples

This note concerns the uniqueness of the coordinates. **The four-subset pattern in every example is the same cyclic design.** The group-law construction on smooth real complete intersections of two quadrics is classical. See [Lin and Swanepoel, §3.2](https://arxiv.org/pdf/1808.10847v3#page=12). Below is a direct proof with explicit real coordinates, including a way to distinguish the configurations. No claim of priority is intended.

## The family and its parameter

Take $5/2<\lambda<3$. In real projective three-space consider the two quadrics

$$
 F=X^2+Y^2+Z^2-W^2,\qquad
 G=X^2+2Y^2+3Z^2-\lambda W^2 .
$$

Their common points in the upper open hemisphere of $W=1$ form the curve
$$
 P(\theta)=(a\cos\theta,b\sin\theta,z(\theta),1),\qquad
 a^2=(3-\lambda)/2,\quad b^2=3-\lambda,\quad
 z(\theta)=\sqrt{1-a^2\cos^2\theta-b^2\sin^2\theta},
$$
where $a,b>0$. Indeed, $3F-G=0$ gives $X^2/a^2+Y^2/b^2=W^2$. We have $0<a<b<1$. Set
$$
 T=\int_0^{2\pi}\frac{dt}{z(t)},\qquad
 \phi(\theta)=\frac{1}{T}\int_0^\theta \frac{dt}{z(t)}.
$$
Then $\phi$ is strictly increasing, $\phi(\theta+2\pi)=\phi(\theta)+1$, $\phi(-\theta)=-\phi(\theta)$ and $\phi(\theta+\pi)=\phi(\theta)+1/2$. Take the thirteen distinct points $P(\theta_j)$ with $\phi(\theta_j)=j/13$ for $0\le j<13$.

## Plane section criterion

Four distinct points on the upper curve are coplanar exactly when the sum of their $\phi$ coordinates is zero modulo 1.

To see this, start with any three distinct points. Their projections onto the $XY$ plane lie on an ellipse and are noncollinear. There is a unique plane through the three, written on the curve as
$$
 z(\theta)=L(\theta)=A+B\cos\theta+C\sin\theta.
$$
The coefficients are smooth functions of the three angles while these angles remain distinct modulo $2\pi$. Put $R=L^2-z^2$. This trigonometric polynomial of degree at most two cannot vanish identically. Indeed, $L^2=z^2>0$ would force $A\ne0$, since a pure first harmonic vanishes somewhere. Comparison of first harmonics would then give $B=C=0$, inconsistent with $a<b$.

A trigonometric polynomial of degree $m$ has at most $2m$ zeros per period, counting multiplicities, unless identically zero. Multiply by $w^m$ for $w=e^{\mathrm i\theta}$ to see this. In particular $R$, with at least three distinct zeros, has degree exactly two. The upper equation $L-z=0$ has an even total number of zeros counted with multiplicities on the circle, since each zero of odd multiplicity reverses the sign. It follows that it has exactly four, and these account for all zeros of $R$. The two equations $L=\pm z$ do not share a root. The fourth upper point is allowed to coincide with one of the chosen three.

Write $q(w)=w^2 R(\theta)$ as an ordinary quartic. Its leading and constant coefficients are nonzero, being conjugates of one another. The fourth root is the constant coefficient divided by the leading coefficient and by the three chosen roots. Hence the fourth angle is a smooth circle-valued function of the first three, even at tangency.

At four simple roots, vary the three angles smoothly, using a dot for differentiation with respect to this variation and a prime for differentiation with respect to $\theta$. With $M=\dot A+\dot B\cos\theta+\dot C\sin\theta$,
$$
 \dot\theta_j=-\frac{2z(\theta_j)M(\theta_j)}{R'(\theta_j)},\qquad
 \frac{d}{dt}\sum_{j=1}^4\phi(\theta_j)=-\frac{2}{T}\sum_{j=1}^4\frac{M(\theta_j)}{R'(\theta_j)}=0 .
$$
Indeed, $R'(\theta_j)=\mathrm i q'(w_j)/w_j$ and $wM(\theta)$ is a polynomial of degree at most two in $w$. The sum vanishes by comparing the cubic coefficients in its interpolation at the four roots of $q$.

The simple-root case is dense even at a repeated fourth root. There are then two simple zeros and one double zero of $L-z$. A sufficiently small change of the constant $A$ in the appropriate direction splits the double zero into two distinct nearby zeros while preserving the two simple zeros. All four must be simple by the degree bound. Select one of the split zeros and both surviving zeros to approximate the original triple. The differential of the sum modulo 1 is continuous by the formula for the fourth root, so it vanishes everywhere. The space of ordered triples of distinct angles on the circle has two components given by cyclic order. Swapping the first two angles leaves the sum unchanged and interchanges the components. Thus the sum is constant. The horizontal plane $Z=z(\pi/4)W$ cuts at the angles $\pm\pi/4,\pi\pm\pi/4$, giving sum zero modulo 1 by symmetry. Conversely, since $\phi$ is injective modulo a period, any proposed fourth point with sum zero is the point just constructed.

## Passing to circles

The selected labels give precisely the blocks $i+j+k+l=0$ in $\mathbb Z/13$. Each value of the sum occurs equally often by translating labels. This yields $\binom{13}4/13=55$ planes, each meeting the curve in exactly those four points on the upper arc. In particular, none contains a fifth selected point.

Choose a pole on the unit sphere outside the finitely many planes spanned by triples of selected points. This is possible since each such plane cuts the sphere in a circle with empty interior. Stereographic projection from that pole takes every selected triple to a noncollinear triple. Circles in the image correspond to plane sections avoiding the pole. Consequently the projected set has exactly 55 four-point circles, with point-degree multiset $16,17^{12}$ as in the ellipse construction. Indeed a block through zero is a triple of distinct nonzero labels summing to zero. For each nonzero first label $a$, the second label must avoid $0,a,-a,-2a,-a/2$. This gives $12(11-3)/6=16$ such triples. Multiplication by nonzero residues acts transitively on the remaining labels, so their degrees are all $(220-16)/12=17$.

## Why the examples differ geometrically

The vector space of homogeneous quadratics through the thirteen points is exactly the span of $F,G$. Here is an elementary verification. Upon substitution in any quadratic, use $F$ to remove $z^2$. The result is $H_2+zH_1$, with trigonometric polynomials of degrees at most two and one. If the original quadratic vanishes at the thirteen points, then $H_2^2-z^2 H_1^2$ has thirteen distinct zeros, exceeding its bound of eight, and vanishes identically. In the variable $w=e^{\mathrm i\theta}$ we have
$$
 z^2=D+E(w^2+w^{-2}),\qquad D=1-(a^2+b^2)/2,\qquad E=(b^2-a^2)/4 .
$$
Here $D>2E>0$, so $Ew^4+Dw^2+E$ has four simple nonzero complex roots. A rational square cannot have a simple zero. This forces $H_1=0$ and then $H_2=0$. The three coefficients of the affine linear term multiplying $z$ therefore vanish. Comparison of $1,\cos\theta,\sin\theta,\cos 2\theta,\sin 2\theta$ leaves only a multiple of the ellipse equation, already in the span of $F,G$.

No nonzero quadric of this pencil is singular at a common point of $F,G$. In fact, the four singular members $G-rF$ have parameters $r=1,2,3,\lambda$, and their vertices are the four coordinate points, all off $F$. If the stereographic image lay on any plane conic, the cone over it from the pole would be a nonzero quadric through all thirteen points singular at the pole. The pole lies on $F$ and would then lie on $G$ as well, since the singular quadric cannot be proportional to $F$. This contradicts the preceding observation. In particular the projected points do not lie on an ellipse. The same argument applies to any choice of projection pole avoiding the selected points.

Finally any projectivity sending one lifted unordered set onto another must carry its pencil and the four singular members to the corresponding objects of the other set. An ordered cross-ratio of $1,2,3,\lambda$ is
$$
 \frac{(3-1)(\lambda-2)}{(3-2)(\lambda-1)}
 =\frac{2(\lambda-2)}{\lambda-1}\in(2/3,1).
$$
Of the six values obtained by reordering, only this value lies in $(1/2,1)$. It is strictly increasing in $\lambda$. Hence different parameters give projectively inequivalent lifted sets. In particular their planar images are inequivalent under Möbius transformations, which act projectively on the sphere model. For a direct verification, in the paraboloid model $(x,y,x^2+y^2,1)$ similarities act by invertible linear maps and inversion in the unit circle swaps the last two coordinates. The sphere and paraboloid models are projectively equivalent by inverse stereographic projection.

This mathematical argument has not been formalized in full. It leaves open whether a different four-subset design can attain 55.
