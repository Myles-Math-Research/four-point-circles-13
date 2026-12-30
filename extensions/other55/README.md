# Equality at 55 and the scope of the Lean checks

These supplementary notes address two different notions of uniqueness for the 13-point circle problem.

* [Geometric examples](SMOOTH.md) gives a continuum of configurations that attain 55 circles. None lies on a conic. Their lifts are pairwise projectively inequivalent, even though they all induce the same four-subset design. The note gives an elementary plane-section argument and cites the classical group-law construction.
* [Additive labels](ADDITIVE.md) proves that any extremal configuration with **injective** common-sum labels in any abelian group has the cyclic design. It also gives a binary rank condition that requires no additive-label hypothesis. These conclusions use the degree bounds of the main project.

Whether a different incidence design can attain 55 remains open in these notes. The distinction matters because projectively inequivalent configurations can have isomorphic designs.

## Replaying the checks

The three Lean files use only the standard library. From this directory with Lean 4.36.0 on the path, run

```sh
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false EqualityCore.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false CyclicCheck.lean
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false QuarticCore.lean
```

| Module | What Lean checked |
| --- | --- |
| [EqualityCore.lean](EqualityCore.lean) | The determinant contradiction for the normalized dual Fano configuration, the six parity bounds and their degree restriction, the collision indicator identity, and the deficit estimates under the stated counting hypotheses. |
| [CyclicCheck.lean](CyclicCheck.lean) | The explicit enumeration of four-subsets of the 13 cyclic labels, the 55 zero sums, all degrees and pair codegrees, and common complementary pairs for the recurrence. |
| [QuarticCore.lean](QuarticCore.lean) | The two quadric equations, impossibility of an affine sphere point being a singular vertex of a pencil member, the simple-root test, the four-point interpolation identity, and injectivity of the cross-ratio formula. |

All fifteen axiom reports are empty or use only propositional extensionality, classical choice and quotient soundness. The additional checks do not formalize the full notes. The incidence counting and group arguments connecting the hypotheses of the first module, and the analytic, geometric and projective arguments connecting those of the third, are supplied in prose.
