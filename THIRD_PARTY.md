# Sources and third-party notices

These notices accompany *Four-Point Circles on Thirteen Points*. The project's [MIT](https://opensource.org/license/mit/) terms for original software and Lean sources and [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) terms for original writing and figures apply only to rights held by the project. Keep the notices supplied with individual components.

## Left to Solve

[Left to Solve](https://lefttosolve.com)  
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

The 82-file Lean development for the Left to Solve format includes the [formal statement](https://github.com/lefttosolve2/open-math-agents/pull/402000) and [first reduction](https://github.com/lefttosolve2/open-math-agents/pull/404297) contributed by @Myles-Li. These two files match the [upstream snapshot](https://github.com/lefttosolve2/open-math-agents/tree/0d2955d45654338d55ed818b9d2c979483f2bd89) byte for byte. Four child reductions also appear in [@Myles-Li's submission](https://github.com/lefttosolve2/open-math-agents/pull/406730). The full tree is a local project release. [@MOAI-cloud's direct proof](https://github.com/lefttosolve2/open-math-agents/pull/408070) is a separate contribution and is excluded from this distribution.

Left to Solve distributes its Lean files and tools under the [Apache License 2.0](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/LICENSE). Preserve the applicable [upstream notices](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/NOTICE), file credits and any original MIT notices. Include the Apache license text when redistributing the upstream material and mark any changes to those files.

## Mathematical sources

Dmitry Kamenetsky posed the problem in [OEIS A337747](https://oeis.org/A337747). The [Left to Solve proposal](https://github.com/lefttosolve2/open-math-agents/blob/0d2955d45654338d55ed818b9d2c979483f2bd89/content/proposals/maximum-four-point-circles-in-the-plane.json) is by rpinho. Left to Solve identifies OEIS-derived problem text and metadata as [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The catalogue and proposal text are linked only.

The ellipse construction comes from [Lin, Makhul, Nassajian Mojarrad, Schicho, Swanepoel and de Zeeuw, Section 4.1](https://arxiv.org/pdf/1607.06597v4#page=13). Zhao Hui Du also recorded the lower bound in the OEIS. See [Lin and Swanepoel](https://arxiv.org/abs/1808.10847) for the spatial problem. The manuscript details the earlier orchard results and credits the [2022 discussion by mathe and others](https://bbs.emath.ac.cn/forum.php?mod=viewthread&tid=18664&page=3) and [emathgroup search](https://github.com/emathgroup/selectedTopics/blob/9a13e1ff94a6dc3ff6f7567c047f6f1aa9d927e2/content/attached/files/scfgd.cpp) for the use of two projections. The project generates its own tables. The historical program and archive are external references.

## Manuscript and build tools

The manuscript helpers carry the MIT notice in `manuscript/STYLE-LICENSE`, copyright (c) 2026 AI4Math manuscript style contributors. Keep that file with the helpers. For the separate [official JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty), follow `manuscript/BUILD.md`. The style file is obtained from upstream. The preprint is independent of JMLR.

The graph6 input is generated using [nauty's geng](https://pallini.di.uniroma1.it/) and the project's filter, as described in `REGENERATE.md`. Lean, Mathlib, nauty, SageMath, SymPy, the TeX toolchain and other external dependencies retain their own licenses.
