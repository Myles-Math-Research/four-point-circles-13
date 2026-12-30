# Excluding a point of degree 19 at the maximum

**Claim.** Among thirteen distinct points in the real plane, count circles and straight lines containing exactly four of the points. The degree of a point is the number of counted objects through it. If some point has degree 19, then the total is **at most 54**.

In particular, a configuration with 55 four-point circles has no point of degree 19. The main theorem bounds the combined count by 55, so such a configuration has no four-point line. This argument uses the Euclidean plane and makes no corresponding claim for arbitrary projective three-space.

## Scope and replay

The mathematical inputs are the spatial two-center bound of 53 and the three coordinate models for twelve points with 19 exact three-point lines. These come from the main paper, §§3–4. The coordinate file is the same [table](audit19_exact.jsonl) used in the main verification. This additional result has a Python certificate. The deduction below and the new certificate have not been formalized in Lean.

Run the [checker](verify19.py) with [bound19.json](bound19.json) and the coordinate file in the same directory.

~~~sh
python3 -B verify19.py
~~~

Use Python 3.10 or later with assertions enabled. The checker uses only the standard library and integer or rational arithmetic. Linear programming helped find weights. Replay needs neither an optimizer nor a numerical tolerance.

## Reduction to twelve points

Suppose the total is at least 55. The paraboloid lift and the two-center bound imply that every point other than the nominated point has degree at most 17. Invert at the nominated point and delete it. The 19 objects through it become 19 lines containing exactly three of the remaining points. A line through the center maps to itself. Objects avoiding the center become circles containing exactly four points. In particular a line avoiding the center gives a circle through the deleted center, which is allowed.

At least 36 distinct four-point circles are now required. If point $i$ is incident with $r_i$ of the 19 lines, it can occur in at most $17-r_i$ such circles. The twelve capacities are nine copies of 12 and three copies of 13.

## Covering the affine configurations

The projective models have IDs 238, 488 and 491. Model 238 has $t=2\pm\sqrt 2$. The checker reduces its three-row determinants modulo $t^2-4t+2$ and computes their signs by squaring rational quantities when needed. For the free models, polynomial division verifies that the only possible real sign changes are at $-2,-1,0$ for 488 and $-2,-1,-1/2,0,1$ for 491. The residual quadratic factors have negative discriminant. At each breakpoint an additional zero determinant occurs. This is impossible for a valid model with the prescribed 19 exact lines. An additional three-point line would exceed 19. A line with at least four points would require at least four labels of valence at most four in the three-point lines, since each such label has at most eight other partners outside the longer line. Only three labels have that valence.

Write $P_i$ for projective row representatives. The signs of the denominators of an affine chart give twelve signs $g_i$, defined up to simultaneous reversal. On any four rows the signed cofactors give a dependence. After affine normalization its coefficient signs are the cofactor signs multiplied by $g_i$, up to common reversal. Zero coefficients are omitted. Both signs must occur, since the normalized coefficients sum to zero. Testing this necessary condition on all four-subsets leaves 48 possible sign choices for each parameter sample. Testing one point per open interval suffices because all determinant signs are constant there.

The checker groups the resulting oriented triple signs under label permutations and overall orientation reversal. The 96, 192 and 288 charts reduce respectively to 48, 16 and 8 representatives. The later rank check is needed only for model 238. Its two roots give 24 representatives each. The checker tests each rank leaf under both permutations of model 238 used for these comparisons, including the identity. This avoids assuming that an orientation match preserves metric or projective data.

## Circle conflicts

A candidate circle must have its four points in convex position. Its affine dependence therefore has two positive and two negative coefficients. A dependence with one point on one side and two or three points on the other expresses the lone point as a strict convex combination of the others. For a circle with center $o$ and radius $R$, the power $p(x)=\|x-o\|^2-R^2$ is strictly convex. If the other points are on the circle, the lone point has negative power. If the lone point and all but one of the others lie on the circle, the remaining point has positive power.

Two different candidates sharing three labels cannot both occur. For pairs sharing at most two labels, the difference of their powers is affine linear. It vanishes on shared labels. At any label where the two known power signs differ, the sign of the difference is forced. An affine dependence rules out the pair if its positive side has only positive or zero differences and its negative side has only negative or zero differences, or conversely. At least one difference is strict because a dependence here has at least three labels and at most two are shared. The checker uses only these necessary conditions to build a conflict graph.

## Reading the certificate

Candidate indices follow the lexicographic order of the convex four-subsets. A split on candidate $i$ covers exclusion and inclusion. Inclusion removes all conflicts, decreases the target by one and deducts one unit from each involved capacity.

At a weighted leaf, each record $[S,p,w]$ gives a bit mask $S$, an integer weight $p$ and an upper bound $w$ on the number of chosen vertices in $S$. The checker verifies a clique when $w=1$, and a point-capacity constraint otherwise. If every remaining vertex receives weight at least $z>0$, then any choice of $k$ vertices requires $kz\le\sum pw$. The stored weights give a strict contradiction for the remaining target.

For a rank leaf, a circle on four labels requires the corresponding four rows of $[P\mid h]$ to have determinant zero. Here $h_i$ is the squared affine norm of point $i$ multiplied by the denominator of its chart. Expanding the last column gives a linear equation in the twelve heights. If nine equations are independent, their common kernel has dimension three and equals the column space of $P$. Then all squared norms agree with one affine function. All twelve points would lie on one circle, contradicting the presence of three collinear points. Reduction at $t=4421$ modulo 10009 witnesses rank at least nine, since $4421^2-4\cdot4421+2$ vanishes modulo 10009. A minor nonzero under that specialization is nonzero in the quadratic field and at both real embeddings.

The certificate has 177 splits, 231 weighted leaves with 17,985 inequalities, and 18 rank leaves. A [second checker](../check19/README.md) verifies the certificate from the original tables, with a different rank test and nine negative controls.
