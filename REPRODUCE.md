# Thirteen points and four-point circles

This source distribution studies the largest number of Euclidean circles incident to exactly four of thirteen distinct points in the real plane. Its answer is **55**. Collinearities are allowed. A straight line contributes nothing to the original count. A fifth point on a circle removes that circle from the count.

## Where the answer comes from

Label the vertices of a regular thirteen-gon by 0 through 12 in cyclic order. Double every vertical coordinate. Four distinct labels now lie on a circle precisely when their sum is divisible by 13. For instance 0, 1, 2 and 10 work. The triple 0, 1 and 11 would require 1 again, so it cannot be completed. A triple has at most one completion. No circle in the count can acquire a fifth point. Adding one to every label changes the sum by four modulo 13 and permutes the 715 four-element subsets. All thirteen residues occur equally often, giving 55 circles.

The upper bound starts by lifting each point to the paraboloid. Every circle gives a plane, and the lifted points have no collinear triple. A projection from one of these points can have at most 19 lines through exactly three of the other twelve points. If there were 56 qualifying planes, the 224 point-plane incidences would force two points to have degree at least 18, since 19 + 12 × 17 = 223. The difficult part is checking that the two projections can come from the same configuration. The proof covers every realizable projection and identification, and bounds the number of planes in that case by 53. The separate bound 51 for lifted planar configurations under this same two-point condition is unnecessary for the conclusion 55.

## Rebuild the proof

Use Python 3.10 or later with assertions enabled and Lean **4.36.0** on PATH. The two core targets use Lean's bundled libraries. For a clean checkout, preserve case, UTF-8, original line endings (including mixed line endings) and empty data files. Run these commands from the directory containing this file.

```sh
python3 -B build.py check
python3 -B build.py kernel
```

The first command compares the indexed source hashes, checks local import graphs, looks for conflicting module names and checks the script and table inventory. The second compiles the kernel proof in a fresh workspace with one Lean thread, checks the final declarations and runs the trust scanner. It can take substantial time. Set `--lean FULL_PATH_TO_LEAN` to choose a binary. Add `--out ../new-kernel-artifacts` to retain fresh build logs and objects outside this distribution. The default removes temporary outputs at completion. If you plan to check the real or projective statements, use the explicit output directory on the first run and reuse it below.

For a quick inventory without starting Lean, use `python3 -B build.py kernel --plan` or `python3 -B build.py fast --plan`. To rebuild the faster proof run `python3 -B build.py fast`. Keep the two import graphs in separate Lean sessions.

| Target | Entry | Local modules | Computational trust |
|---|---|---:|---|
| kernel | CirclesProof.lean | 901 | ordinary kernel checks |
| fast | CirclesProofFast.lean | 238 | permits 186 native evaluations |

The two graphs share 193 modules. The source union contains 946 Lean files. The kernel target checks `Circles.Proof.answer`, `Circles.Proof.pair53`, `Circles.Proof.upper`, `Circles.Proof.space` and `Circles.Proof.residual`. The fast target checks `Circles.Fast.answer` and `Circles.Fast.pair53`. A matching source hash establishes byte identity only. A successful fresh replay and trust scan provide separate evidence.

### Minimal source tree

The `src` directory alone suffices for both targets. In this directory run each command separately.

```sh
python3 -B Rebuild.py --audit --out ../../minimal-kernel-artifacts CirclesProof
python3 -B CirclesReplay.py --target CirclesProofFast --check Circles.Fast.answer --check Circles.Fast.pair53 --native-table --fast-classification --trust-scan
```

Use a new output directory for an independent replay. The low-level Rebuild driver also supports resuming a local build using its own records. The high-level build command always starts fresh.

### Interpretation

The core theorem uses an ordered field of characteristic zero. The attainment proof uses the least-upper-bound condition `Circles.Ellipse.Complete`. The real adapter discharges this condition via Mathlib's completeness theorem for the real numbers.

## Real numbers, circles and projective planes

The optional `real` command proves the maximum for labeled real points. Each circle is specified by its center and a positive squared radius. The pairs must be distinct, so concentric circles of different radii are allowed. The `loci` command includes that proof and then checks both geometric statements of Theorem 1.

```lean
CircleSets.exactMaximum : CircleSets.ExactGeometricMaximum 55
CircleAndLineSets.exactMaximum : CircleAndLineSets.Maximum 55
```

Here a configuration is an unordered set of thirteen points. Each circle is the entire circumference as a subset of the real plane, specified using a positive ordinary radius. The theorem says that one configuration has a complete family of exactly 55 qualifying circumferences, and that every configuration has a complete finite family of at most 55. The equivalence with the parameter formulation, including uniqueness of the represented circumference, is proved in `CirclesLoci.lean`.

The planar module `CirclesAndLines.lean` adds all affine lines containing exactly four points to the count. It proves that the combined maximum is also 55. Both families consist of subsets of the real plane, so equivalent equations of a line describe one object.

The same `loci` command then checks two formulations of the projective-space result in a separate Lean session.

```lean
Circles.RealProjective.answer : IsGreatest {m : ℕ | Circles.RealProjective.Attainable m} 55
Circles.RealProjective.answer_sets : IsGreatest {m : ℕ | Circles.RealProjective.Loci m} 55
```

This result concerns thirteen distinct points of real projective three-space with no three collinear. It counts distinct planes through exactly four of the points. The first version represents points and planes by classes of nonzero homogeneous vectors under rescaling. The second counts each plane as the set of all projective points on it. The `loci_iff` theorem identifies the two formulations for every family size. The maximum is 55. The no-three-collinear assumption belongs to the spatial theorem. The planar problem allows collinearities.

### Prerequisites

* Use the same Lean **4.36.0** toolchain for all steps. The reference binary reports commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
* Supply a local Mathlib build compatible with Lean 4.36.0 and all its compiled dependencies. Use [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, as the reproduction pin. This matches the recorded dependency for the development environment. Its compiled objects alone do not certify the source revision. The distribution contains no Mathlib objects or source mirror.
* The `real` command directly imports `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Data.Fintype.Fin` and `Mathlib.Algebra.BigOperators.Fin`. The `loci` command also requires `Mathlib.Data.Fintype.EquivFin` for the projective proof. Supply the object search directories containing these modules and their dependencies. Use absolute paths with the platform search-path separator. The driver prints the SHA-256 hash of every required direct import. Use the pinned dependency manifest for a new Mathlib checkout. The reference cache was a subset of the full dependency tree.
* First run the kernel target with a fresh explicit output directory. Keep the resulting `records.json`, logs and compiled modules together. Use your own fresh build. The record checks detect mismatches, and cannot establish trust in externally supplied binaries.

The plan commands need only Python and the indexed files. They do not invoke Lean or inspect a Mathlib installation.

```sh
python3 -B build.py real --plan
python3 -B build.py loci --plan
```

The following POSIX shell example assumes an already built Mathlib checkout, a matching Lean binary on PATH and Python 3.10 or later. Set `MATHLIB_DIR` to that checkout. The Lake environment is used only to locate existing compiled library directories. Skip the first command if the same release already has a successful local kernel build in the indicated directory.

```sh
python3 -B build.py kernel --out ../new-kernel-artifacts
MATHLIB_PATH=$(cd "$MATHLIB_DIR" && lake env python3 -c '
import os
from pathlib import Path
dirs = [Path(s).resolve() for s in os.environ["LEAN_PATH"].split(os.pathsep) if s]
print(os.pathsep.join(str(d) for d in dict.fromkeys(dirs) if d.is_dir()))')
python3 -B build.py loci --kernel-dir ../new-kernel-artifacts --mathlib-path "$MATHLIB_PATH" --out ../new-geometry
```

Replace `loci` by `real` to stop after the real-number statement. When selecting both commands, use separate new output directories. The geometry command rebuilds the two adapters before the geometry modules. It does not repeat the 901 core compilations. It checks each core source, dependency key, toolchain string, object and log against the retained build records.

After validating the core records, the driver performs the following checks in order.

1. Both commands compile `CirclesReal` and `CirclesRealProof`. The `real` command imports `CirclesRealProof` in a fresh session, checks the planar and spatial statements over the real numbers, and stops.
2. The `loci` command continues with `CirclesLoci`, `CirclesLociProof` and `CirclesAndLines`. A fresh session imports `CirclesAndLines`, checks the two real-number statements and both planar geometric statements, and records the results in `endpoint.log`.
3. The `loci` command then compiles `CirclesProjectiveProof` directly from `CirclesProof` and the four Mathlib imports. It next compiles `CirclesProjectiveAudit`, which imports only that proof and includes negative checks at 54 and 56. A fresh session imports only `CirclesProjectiveAudit` and checks both projective statements. The results are in `projective.log`.

Each endpoint is checked against its specified type. The driver accepts only reported axioms in `propext`, `Classical.choice` and `Quot.sound`. These checks do not scan the internals of Mathlib or replace the kernel proof's object audit. Use `--out` to keep the logs.

The alternative `CirclesRealFast` adapter has the same declaration names as `CirclesRealProof`, and must stay in a separate import graph. Its separate spatial theorem additionally imports `CirclesSpace`, which is available in the core source union but outside the 238-module fast target. The geometry command selects the kernel path.

### Separate conditional bounds

The separate spatial bound 53 applies to thirteen projective points with no three collinear and two distinct points each incident to at least eighteen four-point planes. The sharper bound 51 for lifted planar configurations under the analogous two-point condition uses an additional exact calculation. That stronger universal claim is outside the two core Lean endpoints.

## Independent checks

The `independent` directory holds additional computations. The driver stages copies of these files with the shared Lean texts in a temporary directory. Python's standard library suffices for the main, quick and complex stages.

```sh
python3 -B build.py verify quick
python3 -B build.py verify main
python3 -B build.py verify complex
```

The quick and main stages require an indexed `manuscript/paper.tex` supplement to cross-check the printed examples. If this file is absent, the kernel and fast targets, the complex stage and the table-based calculation below are still available. To rerun the full real-root calculation independently of the paper, select a fresh directory and use the files there.

```sh
python3 -B build.py stage --out ../circle-work
cd ../circle-work/src
python3 -B classify_verify.py
python3 -B audit_replay.py --negative
python3 -B audit_replay.py
python3 -B recheck_pairs.py
```

The following optional stages use the indicated external dependencies. The signs check compiles and runs a temporary executable. On systems with a non-executable temporary filesystem, set `TMPDIR` to an executable scratch directory outside the release first. Invoke them from the original distribution root.

| Command | Additional dependencies | Purpose |
|---|---|---|
| `python3 -B build.py verify signs` | Linux, g++ with C++17, Lean 4.36.0 | sign constraints and certificate checks under the chart assumption |
| `python3 -B build.py verify sympy` | SymPy | chart-based cross-checks, including the planar example |
| `python3 -B build.py verify sage` | SageMath plus SymPy in the regular Python environment | recompute projection matches and compare the ledger |

The Sage route regenerates its records in a temporary directory. Several routes use the same chart data. Agreement of their totals must be interpreted with that dependence in mind. The real-root route uses all 204 marked charts. The kernel proof uses 113 orbit representatives and can retain nonreal parameters.

## Rebuild the paper

Releases with the manuscript supplement include `manuscript/paper.tex` and its TikZ figure `ellipse.tex`. In that directory follow [BUILD.md](manuscript/BUILD.md) to obtain the pinned, unmodified official `jmlr2e.sty`. The archive omits the external style and the compiled PDF. The manuscript's `build.py` verifies the style hash before compiling. Use Python 3.11 or newer, Tectonic 0.17.0 and the packages in `requirements.txt` for `check_pdf.py`.

The original paper and figure use CC BY 4.0. [STYLE-LICENSE](manuscript/STYLE-LICENSE) preserves the MIT notice for the manuscript helpers. The official JMLR style retains its own notices and terms.

## Contents

* `FILES.json` lists each release file except itself, its size and SHA-256 digest. K and F identify membership in the two local import graphs.
* `src` contains the Lean proof and the three Python replay drivers.
* `controls` holds separate Lean checks, including deliberately altered examples.
* `independent` contains the independent verification scripts and data.
* `generation` contains optional scripts and intermediate inputs for regenerating source tables. See [REGENERATE.md](REGENERATE.md).
* `real` contains the optional Mathlib specialization, the planar geometric statements and the independent projective-space statements.

The portable write-only emitter contains the same four emission functions as its development source. Host-specific execution and monitoring code has been removed. The signs driver invokes Linux tools directly. No prebuilt Lean objects or private caches are included.

## Attribution and scope

* The problem was posed by Dmitry Kamenetsky in [OEIS A337747](https://oeis.org/A337747) and proposed for [LeftToSolve](https://lefttosolve.com/p/maximum-four-point-circles-in-the-plane) by rpinho. The ellipse construction is due to [Lin et al., Section 4.1](https://arxiv.org/pdf/1607.06597v4#page=13). Zhao Hui Du also recorded the lower bound on OEIS. [Lin and Swanepoel](https://arxiv.org/abs/1808.10847) studied the spatial problem. Their general extremal result is for sufficiently large sets.
* For the twelve-point orchard problem see [Burr, Grünbaum and Sloane](https://neilsloane.com/doc/Me34.pdf#page=16), including their [credit to J. Novák](https://neilsloane.com/doc/Me34.pdf#page=26), and [Bokowski and Pokora](https://arxiv.org/abs/1607.05864). A [2022 discussion](https://bbs.emath.ac.cn/forum.php?mod=viewthread&tid=18664&page=3) and [corresponding search archive](https://github.com/emathgroup/selectedTopics/blob/9a13e1ff94a6dc3ff6f7567c047f6f1aa9d927e2/content/attached/files/scfgd.cpp) anticipated the idea of matching two projections. Their candidates include all seventeen incidence types that survive here. The proof uses an enumeration checked within this project.
* This work gives the universal upper bound at thirteen, including degeneracies. The first complete proof merged by Left to Solve was [the direct proof by MOAI-cloud](https://github.com/lefttosolve2/open-math-agents/pull/408070). Its opening comments credit the [two-projection plan](https://github.com/lefttosolve2/open-math-agents/pull/404297) and the earlier emath discussion.
* A reader's question prompted the example of a repeated label. OpenAI Codex agents developed the proofs, software and text. Additional GPT-6.3 Astra queries explored alternative arguments and independent checks. The mathematical claims rest on the stated verification procedures. Local verification and upstream acceptance are separate.

## Licenses

The project's original source code and Lean files, including generated certificate sources, are made available under the [MIT License](https://opensource.org/license/mit/). The original documentation, paper and figures are made available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Attribute these materials to *Four-Point Circles on Thirteen Points* and its contributors, identify the version by its source manifest, preserve notices and indicate changes. The generated tables report mathematical data from the computations described here.

These terms cover only original material to the extent that rights are held. Cited works, external archives, Lean, Mathlib, other dependencies and the JMLR style retain their own terms. The upstream collaboration uses its own repository terms. This package includes neither the historical third-party archive nor any external build cache.
