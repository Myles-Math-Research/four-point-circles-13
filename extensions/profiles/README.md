# Necessary point degrees for an extremal configuration

For 55 exact four-point circles on 13 distinct points, let the degree of a
point count how many of these circles contain it. The same conclusion holds
for 55 exact four-point planes on 13 projective points with no collinear triple.

| Number of labels of degree 14 | 15 | 16 | 17 | 18 | 19 |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 12 | 0 | 0 |
| 0 | 1 | 0 | 11 | 1 | 0 |
| 0 | 0 | 2 | 10 | 1 | 0 |
| 1 | 0 | 0 | 11 | 0 | 1 |
| 0 | 1 | 1 | 10 | 0 | 1 |
| 0 | 0 | 3 | 9 | 0 | 1 |

The Lean argument gives these six necessary alternatives. The [ellipse](../ellipse55/README.md) realizes the first. The [additional planar argument](../equality19/README.md) excludes the last three for circles. In every case at least
nine labels have degree 17 and every degree is at least 14.

The degree sum is 220. The individual bound is 19. Two points of degree
at least 18 would force at most 53 planes. Relative to degree 17 the total
deficit is one. If a high point contributes a surplus of one or two,
the deficits at all remaining labels sum to two or three. The partitions
of these small integers give the table.

## Replay

`ProfilesCore.lean` uses only the combinatorial assumptions. It embeds the
counting definitions and elementary lemmas from `CirclesModel.lean` and
`CirclesCount.lean`. It can be checked separately with Lean 4.33.1.

~~~sh
lean -j1 ProfilesCore.lean
~~~

`DegreeProfiles.lean` imports `CirclesProof` from the kernel proof.
The theorem `Circles.Profiles.spatial` uses the bound
`Circles.Proof.pair53`, together with `Circles.Space.counting` and
`Circles.Space.valence_le`. The theorem `Circles.Profiles.planar`
uses the paraboloid lift. If a four-point support were missing, an extension
and saturation would give at least 56 planes. Hence the given circle
degrees agree with the spatial degrees.

Use Lean 4.36.0. From the unpacked source release, create a fresh kernel
directory if needed. The commands below start at the repository root.

~~~sh
python3 -B build.py kernel --out ../kernel-artifacts
cd extensions/profiles
LEAN_PATH=../../../kernel-artifacts lean -j1 DegreeProfiles.lean
~~~

The two files supply overlapping declarations and are meant to run separately.
