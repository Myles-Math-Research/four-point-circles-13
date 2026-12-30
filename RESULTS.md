# Four-point circles on thirteen points

**Thirteen distinct points in the real plane determine at most 55 circles containing exactly four of them.** The maximum stays 55 if we also count straight lines containing exactly four points. Collinearities are allowed. A circle through five or more points contributes zero.

The [paper](manuscript/paper.tex) states the three sharp bounds in §1. The distinction between 53 and 51 arises when two points each belong to at least 18 of the objects being counted.

## Attaining 55

Following [Lin et al., §4.1](https://arxiv.org/pdf/1607.06597v4#page=13), stretch a regular thirteen-gon vertically by a factor of two. In cyclic order its vertices are

$$
p_k = (\cos(2\pi k/13),\,2\sin(2\pi k/13)),\qquad 0\le k<13.
$$

Four distinct vertices lie on a circle precisely when their labels sum to zero modulo 13. Translating all four labels by one adds four to the sum, so each residue occurs equally often. This gives $\binom{13}{4}/13=55$ circles. None can contain a fifth vertex, since substituting the ellipse parametrization into a circle equation gives a quartic (§2).

## Why two projections give 53

Lift each point to $(x,y,x^2+y^2)$. The lifted set has no three collinear points. Circles and lines correspond to plane sections. More generally, take any thirteen points in real projective three-space with no three collinear. Count planes through exactly four of them, and call the number through a point its degree.

Projection from a point turns its degree into the number of lines containing exactly three of the twelve projected points. This number is at most 19. With at most one point of degree 18 or higher, the total degree is at most $19+12\cdot17=223$. Each plane contributes four, giving the bound 55.

With two such points, the sharp bound drops to **53 planes**. Sections 3–4 classify the seventeen possible incidence patterns for these projections, match the two pencils of lines and test which further planes can occur. The [emathgroup archive](https://github.com/emathgroup/selectedTopics/blob/9a13e1ff94a6dc3ff6f7567c047f6f1aa9d927e2/content/attached/files/data.tgz) already contains representatives of all seventeen patterns. Section 5.1 gives an example with both degrees 19. The [integer determinant checks](independent/compatWitness.lean) also cover an example with both degrees 18.

## Why the planar bound drops to 51

With two points each incident to at least 18 four-point circles or lines in total, the sharp planar maximum is **51**. Every lifted configuration lies on the quadric $X^2+Y^2-ZW=0$. Its symmetric matrix has negative determinant, and a projective change of coordinates preserves that sign. The [exact sign test](independent/quadric_filter.py) excludes all 24 cases with 52 planes and all 411 with 53, counted before identifying equivalent reconstructions (§5.2). The example in §5.3 has no three points collinear, so the same sharp bound holds when only circles count in both the hypothesis and the conclusion.

## What Lean verifies

Section 6.4 describes the formal proof. In [CirclesProof.lean](src/CirclesProof.lean), `Circles.Proof.answer` and `Circles.Proof.space` prove the maxima of 55 for circles and planes respectively. `Circles.Proof.pair53` proves the conditional spatial upper bound of 53. [CircleAndLineSets.exactMaximum](real/CirclesAndLines.lean) proves the combined planar maximum. [Sources.Pair51.sharp](independent/sources_pair51.lean) checks the incidence data for the 51 example. The upper bound of 51 under the two-point hypothesis uses the separate exact computation and is not fully formalized.

## Related proof

MOAI-cloud submitted the first complete proof of 55 that Left to Solve merged, [the direct Lean proof in #408070](https://github.com/lefttosolve2/open-math-agents/pull/408070). Its [opening comments](https://github.com/lefttosolve2/open-math-agents/blob/663f6853abb2c1ce8dc504665ebde0673262415a/proofs/maximum-four-point-circles-in-the-plane.lean#L22-L27) credit the [2022 emath discussion](https://bbs.emath.ac.cn/forum.php?mod=viewthread&tid=18664&page=2#pid93655) and the two-projection plan in [Myles-Li’s reduction #404297](https://github.com/lefttosolve2/open-math-agents/pull/404297).
