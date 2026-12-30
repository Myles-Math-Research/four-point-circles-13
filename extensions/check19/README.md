# A second replay of the degree-19 exclusion

This checker reads the same geometric data and the same branch certificate
as the main degree-19 calculation. It runs independently of its generator
and verifier. It uses Python 3.10 or later with only the standard library.

From the folder containing these two scripts, with the certificate in the sibling folder `equality19`, run

~~~sh
python3 -B independent19.py ../../independent ../equality19/bound19.json
python3 -B negative19.py ../../independent ../equality19/bound19.json
~~~

The input files from the main tables are `classify19.txt` and `audit19_exact.jsonl`.

## What this verifies

The geometric inputs are the classification of twelve points with nineteen
exact three-point lines by the three indicated charts, and the two-center
bound from the main work. The replay verifies the additional finite exclusion
under those inputs. The certificate and geometric argument below use
ordinary exact mathematics outside the Lean proof.

For thirteen distinct real planar points, count circles and lines containing
exactly four points, and let the degree of a point count those through it.
If one degree is 19 then the total is at most 54. Indeed, suppose there are
at least 55. The paraboloid lift preserves these exact incidences. The
two-center theorem would give at most 53 if another degree reached 18.
Inverting about the degree-19 point and deleting it now gives twelve points.
The 19 supports through the center become exact three-point lines.
Each other support becomes an exact four-point circle, even when its
preimage is a straight line avoiding the center. Hence at least 36 such
circles are necessary. A label on $r_i$ of the 19 lines has capacity
$17-r_i$ for these circles.

For an extremizer with 55 proper circles the combined upper bound 55
precludes any exact four-point line. Thus the same degree-19 exclusion
applies to the proper-circle count. The argument relies on the planar
inversion and does not apply to arbitrary projective three-space.

## Verifying chart coverage

Each coordinate has degree at most four, so a three-row determinant has
degree at most twelve. The checker reconstructs its integer coefficients
from thirteen consecutive integer evaluations using forward differences.
It evaluates the two roots of chart 238 in the ring of integer pairs
representing $a+b\sqrt{2}$. For charts 488 and 491, the proposed breakpoints
are respectively $-2,-1,0$ and $-2,-1,-1/2,0,1$. Each open interval is the
image of $u>0$ under a fractional linear substitution with positive
denominator. After clearing that denominator, every nonzero transformed
minor has all nonzero coefficients of the same sign. At every breakpoint
a further zero triple shares two labels with a prescribed exact line.
The line would therefore contain a fourth point, or the labels would fail
to be distinct. The checker compares the zero triples on every retained
interval and at each fixed root to the original triple lists.

To use a projective chart as affine coordinates, multiply each original
row by the reciprocal of a nonzero denominator, in addition to a common
invertible change of basis. A sign for each denominator determines all
oriented triple signs up to an overall reversal. The last denominator sign
may be fixed. For each quadruple, the alternating complementary minors
give its unique dependence up to scale, allowing some zero coefficients.
In affine coordinates the coefficients sum to zero. Reorientations in
which the nonzero coefficients have just one sign can be discarded.
The test only requires necessary sign conditions, so any extra reorientations
are harmless.

The checker tries angular orderings about supporting vertices to group
the surviving tables. Independently of how an order was found, it tests
the bijection on all 220 signed triples up to one global reversal.
This transports the signs and the capacities. Every rank test below uses
the specific transported labels in each original chart.

## Geometric tests for conflicts

For a prospective circle $C$ use its power function
$p_C(x)=\|x-o_C\|^2-R_C^2$. In a dependence with a singleton negative
side, that point is a strict convex combination of the positive side.
The positive side contains at least two distinct points. Strict
convexity makes the weighted sum of powers with these signed coefficients
strictly positive. Thus if every term but one vanishes, the remaining
power has the sign of its coefficient. Such a dependence cannot be
contained in a circle. In particular only balanced two-against-two
dependences remain as candidate quadruples.

Distinct circles share at most two points. The difference of their
powers is affine linear. The signs just proved, together with zero
powers on the two circles, force the sign of this difference wherever
the two known signs differ. The difference is zero at common labels.
The checker proves a conflict by finding an oriented dependence whose
positive coefficients occur only at forced positive differences or
common labels, and similarly for negative coefficients. Its support has
at least three elements, so at least one product is strictly positive.
This contradicts the vanishing of the sum against an affine function.
No sign is assigned at an unknown label.

## Branches and terminal checks

At a split on a candidate, the omission branch deletes it. The inclusion
branch also deletes all proven conflicts, reduces four capacities by one
and reduces the remaining target by one.

A weighted terminal node supplies integer triples $(S,p,w)$. A bit set
$S$ is either a clique of conflicts with $w=1$, or the current star of a
label with remaining capacity $w$. For a selection of $k$ candidates the
sum of assigned weights is at most $\sum p w$. If the smallest coverage
of a remaining candidate is $z$, that sum is at least $kz$. The checker
requires $\sum p w$ strictly smaller than the remaining target times $z$.
Thus these nodes need no numerical optimizer.

The rank nodes occur only in the quadratic chart. For the original
homogeneous row $P_i$ let $d_i$ be its affine denominator and $x_i$ its
affine point after the common change of basis. Set $h_i=d_i\|x_i\|^2$.
A circle through four labels gives a zero four-row determinant in
$[P\mid h]$. The corresponding linear equations in $h$ already annihilate
all three columns of $P$, which are independent. Rank at least nine therefore
forces $h$ into their span, so squared norm would be affine on all twelve
points. This contradicts strict convexity on any one of the collinear triples.

For each transported list of selected blocks, the checker obtains rank
nine by reduction modulo 257. A nonzero minor modulo this prime at a
root of $t^2-4t+2$ certifies a nonzero minor at both real roots.
Indeed, a polynomial vanishing at one of the real roots must be divisible
over the integers by this monic irreducible polynomial. Its modular
specialization would vanish as well.

## Results

The input certificate digest is
`bc2b4ff03910cfc35bc8154f447627d12193d61cfd89fd0e9cda86ac85953139`.
There are 576 retained sign choices before grouping, with 48, 16 and 8
representatives in the three charts. The replay checks 177 splits,
231 weighted leaves containing 17,985 inequalities and 18 rank leaves
with 36 transported rank tests. It confirms 114,304 distinct conflicts
across the representative graphs on demand. Nine negative controls reject
unfinished cases, premature rank claims, incorrect weights, capacities,
splits, conflicts, relabelings and duplicate JSON keys.
