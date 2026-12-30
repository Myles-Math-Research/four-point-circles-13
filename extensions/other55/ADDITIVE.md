# Rigidity of additive labels at equality

## Statement and scope

Let $S$ be a set of 13 different points in real projective three-space with no three collinear. Suppose its family $\mathcal B$ of exact four-point planes has size 55, identifying each plane with its four labels. We use the following two results of the main proof. Each point has degree at most 19, and at most one point has degree at least 18. The second assertion follows because having two such points gives at most 53 planes. Consequently every $k$-subset has total degree at most $17k+2$.

**Claim.** The differences of the incidence vectors of the blocks span the entire even-weight subspace of $\mathbf F_2^{13}$. If the points have *distinct* labels in any abelian group such that every block has the same sum, then the design is isomorphic to
$$
  \mathcal C=\{\{i,j,k,l\}\subseteq\mathbf Z/13:\ i,j,k,l\text{ distinct},\ i+j+k+l=0\}.
$$
Conversely this design has such labels.

This applies to 13-point sets in the real plane with 55 four-point circles, since lifting gives at least 55 four-point planes and the main theorem gives at most 55, including the lifts of four-point lines. The ambient abelian group can have any size. After deleting a point from a larger geometric configuration, the claim applies only if the remaining thirteen points meet the stated hypotheses and every exact four-point plane of the remaining set has the same label sum, including any that became exact after the deletion. The existence of injective additive labels for *every* extremal configuration is not assumed or proved here.

## Binary labelings

Two exact blocks cannot share a triple. Indeed the triple is noncollinear, hence spans a unique plane. In what follows, all numbers of blocks inside smaller subsets refer only to blocks already present in $\mathcal B$.

A family of triples with no pair repeated on $n$ vertices has at most $T(n)=\lfloor n\lfloor(n-1)/2\rfloor/3\rfloor$ triples, by summing degrees. A family of our blocks contained in $n$ vertices has size at most
$$
 F(n)=\min\left(\left\lfloor\binom n2\lfloor(n-2)/2\rfloor/6\right\rfloor,
                   \left\lfloor(17n+2)/4\right\rfloor\right).
$$
The first bound counts at pairs, the second at vertices. Use $F(0)=F(1)=0$. We improve $F(6),F(7),F(8)$ to $3,6,13$ respectively. On six vertices the complementary pairs of blocks must be disjoint. For eight vertices, fourteen blocks would leave at least seven after deleting a vertex of degree at most seven, by averaging. The remaining assertion on seven vertices follows next.

**Seven vertices.** Seven blocks would give seven complementary triples. No pair lies in two of those triples, since the original blocks would share at least three vertices. They therefore cover the 21 pairs once. Choose one triple $123$ and a vertex $4$ outside it. Naming the completions of $14,24,34$ as $5,6,7$ gives $145,246,347$. The remaining triples are forced to be $167,257,356$ by the uncovered pairs at $1,2,3$. Thus the blocks are
$$
 4567,\quad2367,\quad1357,\quad1256,\quad2345,\quad1346,\quad1247 .
$$
The first four vertices are independent since $1247$ excludes $3$. Put them at the four coordinate points. The last three blocks force
$$
 P_5=(0,b,c,1),\quad P_6=(a,0,w,1),\quad P_7=(u,v,0,1).
$$
Each displayed variable and each last coordinate before scaling must be nonzero, since otherwise the point lies on a coordinate line through two of the first four vertices. The blocks $1357,1256,2367$ give $v=b,w=c,u=a$. The determinant of $4567$ is then $-2abc$, impossible.

**All two-color splits.** Suppose a nonconstant binary labeling makes all sums equal. Exchanging colors preserves parity because blocks have even size. Let $1\le k\le6$ be the size of the smaller class $A$, and let the other class $B$ have size $l=13-k$.

* Even blocks consist of four points from one class or two from each. For the latter, fixing a pair from $A$ leaves disjoint pairs in $B$, and conversely. Thus their total, including monochromatic blocks, is at most
$$
 F(k)+F(l)+\min\left(\binom k2\lfloor l/2\rfloor,\binom l2\lfloor k/2\rfloor\right).
$$
* For odd blocks let $r$ count those with three vertices from $A$, $s$ those with three from $B$. Then $r\le M(k,l)$ and $s\le M(l,k)$ for $M(k,l)=\min(\binom k3,lT(k))$, by counting triples and then fixing the singleton. Also $r+3s\le17l+2$ by total degree in $B$.

| Smaller class size | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Even bound | 51 | 41 | 45 | 43 | 54 | 54 |
| Odd bound before degree sum | 20 | 36 | 40 | 52 | 50 | 55 |

At $k=6$ the odd case needs $r=20,s=35$, contradicting $r+3s\le121$. This exhausts all nonconstant colorings. A vector annihilates all block differences over $\mathbf F_2$ exactly when all block sums are equal under its coloring. The annihilator therefore has dimension one and the span has dimension 12, as claimed.

## Arbitrary abelian groups

Translate one point label to zero and work in the subgroup $G$ generated by the thirteen labels. Denote the common sum after translation by $g$. No restriction on the original group is necessary. In particular that group may be infinite or have nontrivial 2-torsion. In a block difference delete the column at the zero label. Deletion is injective on the even-weight subspace. Hence twelve of the resulting integer rows make a square matrix of odd determinant $d$. This matrix kills the column of the twelve remaining labels in $G$, so its adjugate gives $dG=0$. Every element of $G$ is a sum of the generators with coefficients reduced modulo $|d|$. Thus $G$ is finite and doubling is injective.

Write $A\subseteq G$ for the label set and $Q$ for the number of all four-subsets of $A$ of sum $g$. Every actual block contributes so $Q\ge55$. Define
$$
 n(s)=|A\cap(s-A)|,\quad c_{ab}=13-n(g-a-b),\quad
 \delta_{ab}=13-|A\cap(A+a-b)|.
$$
Set $E=\sum_{a,b\in A}c_{ab}$, $H=\sum_{a\in A}c_{aa}$ and $D=\sum_{a,b\in A}\delta_{ab}$. Using half the cardinality of symmetric difference as distance among sets of size 13, apply the triangle inequality to $A,g-a-b-A,g-2a-A$. The last two differ by a translate of size deficit $\delta_{ab}$, giving $13H\le E+D$. Also
$$
 13^3-D=\sum_{s\in G} n(s)^2
 \ \ge\ \sum_{s\in G} n(s)n(g-s)=13^3-E .
$$
The first identity counts $a+x=b+y$ with all four entries in $A$. The inequality follows by squaring the differences $n(s)-n(g-s)$ and summing. In particular $D\le E$.

Let $J$ count ordered pairs satisfying $2a+2b=g$, $U$ those satisfying $3a+b=g$, and $W$ the labels with $4a=g$. The counts $J,U$ are each at most 13, by fixing $a$ and using injectivity of doubling for $J$. For ordered quadruples of sum $g$ we obtain
$$
 24Q=13^3-E-6(13^2-H)+3J+8U-6W .
$$
Indeed the six possible equalities of two coordinates each give $\sum_a n(g-2a)=13^2-H$. Add one copy for each of the three partitions into two pairs and two copies for each of the four triples of equal coordinates. Subtract six for the all-equal tuple. The net indicator for multiplicities $211,22,31,4$ is respectively $1-1$, $1-2+1$, $1-3+2$, $1-6+3+8-6$, all zero.

Since $Q\ge55$, it follows that $E-6H\le6$. But $13H\le2E$, so $D\le E\le78$. Without a nonzero translation preserving $A$, every ordered pair of different labels would contribute at least one to $D$, giving $D\ge156$. Hence the translation stabilizer of $A$ is nontrivial. Its cosets partition $A$ and have size dividing the prime 13. Thus $A$ itself is a coset of a cyclic group of order 13. It contains zero, so it is that group. Translate labels once more to make $g=0$, possible since multiplication by four is invertible. The 715 four-subsets split evenly by sum under translation, giving $Q=55$. Consequently no allowed subset is missing and $\mathcal B$ is exactly $\mathcal C$.

## Distinguishing designs

In $\mathcal C$ the degrees are $16,17^{12}$. Each label pair has codegree 4 or 5, with 60 and 18 pairs respectively. Indeed there are six disjoint pairs summing to $-a-b$ and one unmatched label solving $2x=-a-b$. Deleting $a,b$ removes one pair exactly when $b=-a,-3a,-a/3$ and removes two otherwise. The graph of codegree 5 consists of one isolated vertex and two copies of $K_{3,3}$, since $-3$ has order six modulo 13 and its cube is $-1$.

For a full isomorphism test, solve the linear equations requiring common block sum over $\mathbf F_{13}$. If a solution has pairwise distinct coordinates, the design is cyclic by the count above. Conversely for the cyclic design every abelian common-sum labeling $x_i$ satisfies $x_i+x_{i+3}=x_{i+1}+x_{i+2}$ for all $i$. The two pairs have the same sum of indices. Among the six possible complementary pairs at least two avoid all four indices. Subtract the two block equations using any such common pair. Thus the increments $x_{i+1}-x_i$ have period two on $\mathbf Z/13$, hence are constant. Over $\mathbf F_{13}$ the solution space consists exactly of the affine functions and has dimension two. An automorphism of $\mathcal C$ must have translation term zero since it preserves the sum zero. Its automorphism group consists precisely of the twelve nonzero scalings.

## Verification scope

[EqualityCore.lean](EqualityCore.lean) checks the normalized determinant obstruction, all six integer parity bounds and their degree-sum consequence, the pointwise collision identity and the final deficit inequalities. It does not yet derive all geometric and group counting hypotheses. The main project supplies the degree bounds. The argument uses those bounds and real projective realizability. In particular it uses the obstruction on seven vertices. The group-label hypothesis is essential to the second conclusion as proved here.
