# Prior work on four-point circles

[D. Kamenetsky’s OEIS entry A337747](https://oeis.org/A337747) records the maximum number of distinct circles containing exactly four of a given set of points in the real plane. The [Left to Solve problem](https://lefttosolve.com/p/maximum-four-point-circles-in-the-plane) asks for the maximum at 13 points. A fifth point on a circle disqualifies it. The problem allows collinear points and excludes straight lines from the count.

## Sources and scope

| Topic | What earlier work establishes |
| --- | --- |
| The 55-circle construction | Lin, Makhul, Nassajian Mojarrad, Schicho, Swanepoel and de Zeeuw give the [ellipse criterion and construction](https://arxiv.org/pdf/1607.06597v4#page=12) in Proposition 3.3 and §4.1. Stretch a regular 13-gon vertically by a factor of two, with vertex 0 on the positive horizontal axis through its center. Number the vertices cyclically. Four distinct vertices are concyclic precisely when their labels sum to zero modulo 13. This gives 55 circles. See also [the 2022 discussion of the formula](https://bbs.emath.ac.cn/forum.php?mod=viewthread&tid=18664&page=5#pid93903) and Z. H. Du’s comment in [A337747](https://oeis.org/A337747). |
| Large sets | The [circle theorem of Lin et al.](https://arxiv.org/pdf/1607.06597v4#page=4) and the [four-point plane theorem of Lin and Swanepoel](https://arxiv.org/pdf/1808.10847v3#page=3) require sufficiently many points. Their odd-order formulas evaluate to 55 at 13, but neither theorem supplies that finite upper bound. |
| The orchard problem on 12 points | [Burr, Grünbaum and Sloane](https://neilsloane.com/doc/Me34.pdf#page=16) exclude 20 three-point lines and [credit an earlier proof by J. Novák](https://neilsloane.com/doc/Me34.pdf#page=26). [Kühne, Szemberg and Tutaj-Gasińska](https://arxiv.org/pdf/2401.14766#page=2) give the dual bound over arbitrary fields. The three real types attaining 19 correspond to C2, C6 and C7 of [Bokowski and Pokora](https://arxiv.org/pdf/1607.05864v4#page=7). |
| Two projections | Stachel explains projective correspondence and reconstruction in [Theorems 1 and 3](https://www.geometrie.tuwien.ac.at/stachel/j10h2stac.pdf#page=6). The [2022 emath discussion](https://bbs.emath.ac.cn/forum.php?mod=viewthread&tid=18664&page=2#pid93655) and [search program](https://github.com/emathgroup/selectedTopics/blob/9a13e1ff94a6dc3ff6f7567c047f6f1aa9d927e2/content/attached/files/scfgd.cpp#L323-L367) already use two high-degree points in circle searches. |
| Candidate configurations | The [emath archive](https://github.com/emathgroup/selectedTopics/blob/9a13e1ff94a6dc3ff6f7567c047f6f1aa9d927e2/content/attached/files/data.tgz) contains representatives of all 17 incidence types used here in `data/ta12/all12n`, up to relabeling. Our 51-circle example also contains the [earlier 12-point pattern of 45 circles](https://bbs.emath.ac.cn/forum.php?mod=viewthread&tid=18664&page=3#pid93755). |

## This proof and the public record

We prove a sharp bound of 55 four-point planes for 13 points in real projective three-space with no three collinear. The proof covers all real realizations of the relevant projection types, including an extra four-point line, all identifications of the two projections and exceptional parameter values. The planar bound remains 55 when four-point lines count too.

If two points each lie on at least 18 counted objects, the sharp bounds are 53 planes in space and 51 circles and lines combined in the plane. The planar refinement uses a separate exact computation. Its upper bound has not been fully formalized in Lean.

[Left to Solve PR #408070](https://github.com/lefttosolve2/open-math-agents/pull/408070) merged a [Lean proof of the 13-point circle result](https://github.com/lefttosolve2/open-math-agents/blob/0536dd7f78f32f0cdc3e142ab8033bacba2c37e9/proofs/maximum-four-point-circles-in-the-plane.lean) on 30 December 2026. Our literature search found no earlier publication establishing the two degree-constrained bounds. We make no priority claim.
