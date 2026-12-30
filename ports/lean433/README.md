# Four-point circles on thirteen points

This snapshot contains a proposed Lean proof that the maximum number of distinct circles through **exactly four** of thirteen distinct real planar points is **55**. The [problem](https://lefttosolve.com/p/maximum-four-point-circles-in-the-plane) is OEIS A337747. The construction follows [Lin et al., Section 4.1](https://arxiv.org/abs/1607.06597).

**Full verification with Lean 4.33.1 remains incomplete.** The local run recorded in the index covers the statement template, all 21 reductions and 44 of 60 proof leaves. The other 16 leaves have no confirmed result in that run. These counts describe the archived run only.

## Check the archive offline

Use Python 3.9 or later. The script needs only the standard library.

```sh
python -B verify.py
python -B verify.py --pending
```

The first command checks the pinned index, all 82 original byte counts and SHA-256 hashes, the 81 parent links, the ancestor chains, and the text of the imports and target signatures. The second also lists the 16 leaves. Keep the original line endings. The script performs static checks only and never runs Lean or accesses the network.

## Read the tree

The six previously public files are the statement, reduction `R1` and the four reductions `R1.Hi.R1` for `i = 1,…,4`. The continuation adds 16 reductions and 60 leaves. Paths in [index.json](index.json) are relative to `files/`. Its `group` and `local_snapshot` fields track publication and local checking separately.

The [statement](files/statements/maximum-four-point-circles-in-the-plane.lean) contains the required `sorry` placeholder. The [first reduction](files/reductions/maximum-four-point-circles-in-the-plane.R1.lean) takes the statement's **type** using `type_of%`. Each reduction's `main` consumes its numbered hypotheses. Each child addresses one hypothesis.

For a Lean replay, use the matching Mathlib environment and expose the statement and reductions under their `OMAStatements` and `OMAReductions` import names. Check parents before children, then check each leaf separately because all leaves declare `OMA.solution`. A full replay also needs to assemble the child results and audit the resulting theorem's axioms. The environment and upstream checking tools are external to this archive.
