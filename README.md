# Four-point circles on thirteen points

[Paper (PDF)](manuscript/paper.pdf) · [Lean theorem](real/CirclesRealProof.lean) · [Reproduce the proof](REPRODUCE.md) · [Further results](extensions/README.md) · [中文](README.zh.md)

**The maximum is 55.** Place thirteen distinct points anywhere in the real plane. Count each circle that contains exactly four of them once. A fifth point on the same circle removes it from the count. Collinearities are allowed.

## How to draw all 55

Stretch a regular thirteen-gon vertically by a factor of two. Label its vertices from 0 to 12 in cyclic order, starting at the point on the positive horizontal axis.

$$
p_k=(\cos(2\pi k/13),\ 2\sin(2\pi k/13)).
$$

Four **different** labels give a circle exactly when they sum to a multiple of 13. In the left drawing, 0, 2, 5 and 6 work. On the right, 0, 1 and 6 would need another 6. The circle touches the ellipse at 6 and passes through only three distinct vertices.

![A circle through four distinct labels and one through only three because the last label repeats](figures/ellipse.svg)

Translating every label by one adds four to the sum modulo 13. That cycles through all residues, so exactly one thirteenth of the 715 four-element subsets work.

The construction is due to [Lin and coauthors, §4.1](https://arxiv.org/pdf/1607.06597v4#page=13). The question at thirteen points is whether any other arrangement can do better.

## Why a 56th circle is impossible

Lifting the points to the paraboloid turns the circles into planes. At most 19 qualifying planes pass through any one point. A configuration with 56 planes would have 224 incidences. If at most one point reached degree 18, the total could reach only $19+12\cdot17=223$.

The proof therefore studies two projection centers at once. It classifies their possible views of the other points and checks which pairs fit a single spatial configuration. The two-center bound below rules out 56.

| What we count | Extra hypothesis | Sharp maximum |
| --- | --- | ---: |
| Four-point circles, also valid if four-point lines count | None | **55** |
| Four-point planes in real projective three-space, no three points collinear | Two points each on at least 18 such planes | **53** |
| Four-point circles and lines in the plane | Two points each on at least 18 such circles or lines | **51** |

The last bound also holds for circles alone with the degree condition on circles alone. The [results](RESULTS.md) explain the sharp examples and the scope of each proof.


## What has been checked

The [Lean 4.36.0 development](REPRODUCE.md) proves the exact maximum of 55 and the conditional spatial upper bound of 53. The [kernel audit](evidence/lean-audit.md) covers 901 local modules. The real-plane theorem uses Mathlib. The proof of the conditional planar upper bound of 51 uses a separate exact computation. The [Lean 4.33.1 archive](ports/lean433/README.md) preserves a different port with 16 proof leaves still unconfirmed in its recorded run.

To check the core source inventory without installing Lean, run `python3 -B build.py check`. To verify all distributed file hashes, run `python3 -B verify_release.py`. The [replay guide](REPRODUCE.md) gives the commands for rebuilding the proof.

## What do all arrangements with 55 circles have in common?

Every point belongs to **15 to 18 circles**, and at least ten of the thirteen points belong to exactly 17. [Lean gives six possible degree distributions](extensions/profiles/README.md). A [geometric proof with an exact certificate](extensions/equality19/README.md) eliminates three of them in the plane. The latter step is outside Lean.

The [further results](extensions/README.md) also give examples on no conic, a condition that forces the modular pattern, and the exact maximum of $55-k$ circles if there are exactly $k$ four-point lines for $0\le k\le4$. We leave open whether every set attaining 55 circles has the same pattern of four-element subsets after relabeling.

## Credits and reuse

This is a personal research project by [Myles Li](https://github.com/Myles-Li), who directed the work and pointed out why the fourth label must be new. OpenAI Codex agents developed the arguments, software and text, with additional GPT-6.3 Astra assistance. The [paper](manuscript/paper.pdf) describes the methods and tools. The [prior work notes](PRIOR_WORK.md) credit the ellipse construction, the orchard problem literature and the 2022 emath discussion.

[MOAI-cloud](https://github.com/MOAI-cloud) contributed the [first complete Lean proof of this problem merged by Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/408070). Its [opening comments](https://github.com/lefttosolve2/open-math-agents/blob/39f1562473065f41c1853348af6eb210b3105030/proofs/maximum-four-point-circles-in-the-plane.lean#L22-L27) credit the emath discussion and [Myles-Li’s two-projection plan](https://github.com/lefttosolve2/open-math-agents/pull/404297). This repository publishes our own proof and associated computations.

Original code and Lean sources use the [MIT license](LICENSE). Original prose and figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [third-party notices](THIRD_PARTY.md) for exceptions.
