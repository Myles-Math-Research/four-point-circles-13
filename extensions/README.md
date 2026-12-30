# When can thirteen points attain the maximum?

[Main result](../README.md) · [Proof of 55](../manuscript/paper.pdf) · [Source checks](../REPRODUCE.md)

The number 55 is sharp. A different question is what all sets attaining it have in common. These notes give some restrictions, constructions and open cases. They are separate from the proof of the main theorem.

## Counting circles through one point

Write the degree of a point for the number of four-point circles through it. The 55 circles give 220 incidences. Every point has degree at most 19. If two points each had degree at least 18, the two-center theorem would bound the total by 53 even in space.

Compare each degree with 17. Thirteen copies of 17 give 221, only one more than 220. If nobody exceeds 17, one point has degree 16 and all the rest have degree 17. If one point has degree 18, the others must fall short by two in total. If one has degree 19, the deficit is three. The partitions of these deficits give [six possibilities checked in Lean](profiles/README.md).

An [additional geometric argument and exact calculation](equality19/README.md) rules out degree 19 in the plane. Invert about such a point. The other twelve points would have to support nineteen three-point lines and at least thirty-six four-point circles. The certificate shows that these requirements are incompatible with the remaining degrees. A [second implementation](check19/README.md) checks the same certificate independently.

Consequently **each point lies on 15 to 18 circles and at least ten points lie on exactly 17**. Only three degree distributions remain for 55 circles in the plane.

| Points on 15 | On 16 | On 17 | On 18 | Geometric status |
| ---: | ---: | ---: | ---: | --- |
| 0 | 1 | 12 | 0 | Realized by the ellipse and other examples |
| 1 | 0 | 11 | 1 | Unresolved here |
| 0 | 2 | 10 | 1 | Unresolved here |

The reduction from six to three uses the additional calculation outside Lean. The degree-19 argument also covers the combined planar count of four-point circles and four-point lines. The spatial problem still has the six necessary alternatives. For degree 18, a [separate calculation](equality18/PROOF.md) excludes one of the fourteen projection types, the one containing a four-point line among the twelve projected points.

## Geometry versus incidence

- In the [ellipse example](ellipse55/README.md) label 0 is on 16 circles, and all other labels are on 17. Of the 78 label pairs, 60 lie on four circles and 18 lie on five. The pairs on five circles form two disjoint complete bipartite graphs $K_{3,3}$ and one isolated point. Lean verifies these counts for the actual construction.
- [A continuous family](other55/SMOOTH.md) gives examples lying on no conic. Their lifts are pairwise projectively inequivalent, so their planar images are inequivalent under Möbius transformations. Nevertheless the same sets of four labels give circles in every example.
- [An additive criterion](other55/ADDITIVE.md) shows that, under the real geometric hypotheses, any assignment of **distinct** labels in an abelian group making all 55 block sums equal forces the cyclic pattern after relabeling. It also proves a binary rank constraint without the labeling hypothesis. [Three Lean modules](other55/README.md) check selected algebraic and counting steps of these two notes. The full arguments are supplied in mathematical prose.

## Prescribing four-point lines

Let $k$ be the number of lines containing exactly four points. The [combined bound](../real/CirclesAndLines.lean) implies that the number of four-point circles is at most $55-k$. The [formal corollaries](Extremal.lean) also work if only a subset of these lines is known.

| Exactly $k$ four-point lines | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Maximum number of four-point circles | 55 | 54 | 53 | 52 | 51 |

The [constructions by inversion](inversion/INVERSION.md) attain all five entries. An inversion turns precisely the circles through its center into lines. Varying the stretch of the regular thirteen-gon allows the same center to lie on one, two, three or four of the 55 circles. A separate argument shows why this family cannot give five lines. These constructions use integer certificates with a geometric proof outside Lean.

## What remains to be determined

1. Can either of the two remaining degree distributions with an 18 occur? The thirteen other degree-18 projection types are the next finite cases to examine.
2. Even if the degrees are $16,17,\ldots,17$, is every incidence pattern cyclic? One route would be to derive injective common-sum labels from geometry. Equal degrees alone do not establish that property.
3. For which $k\ge5$ can a thirteen-point set attain $55-k$ circles? The obstruction for stretched polygons only applies to the stated construction.
4. Finish formalizing the planar bound of 51 under the two-point hypothesis, and the separate refinements above.

## Checking the computations

From the repository root, use Python 3.10 or later with assertions enabled. These scripts use only the standard library. They verify the finite calculations under the geometric hypotheses in the respective notes.

~~~sh
python3 -B extensions/inversion/axis_cert.py
python3 -B extensions/inversion/axis_limit.py
python3 -B extensions/equality19/verify19.py
python3 -B extensions/check19/independent19.py independent extensions/equality19/bound19.json
python3 -B extensions/check19/negative19.py independent extensions/equality19/bound19.json
python3 -B extensions/equality18/verify8302.py
~~~

The [degree](profiles/README.md), [ellipse](ellipse55/README.md) and [uniqueness](other55/README.md) notes give their own Lean commands and recorded axiom reports. To check the three four-point-line corollaries, first follow the [geometry build](../REPRODUCE.md) with its retained output directories and Mathlib search path. Then run, from the root in the same shell,

~~~sh
LEAN_PATH="../new-geometry:../new-kernel-artifacts:$MATHLIB_PATH" lean -j1 extensions/Extremal.lean
~~~
