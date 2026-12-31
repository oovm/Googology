# Graham's cube problem: symmetry thresholds

[研究归档](README.md)

For the unrestricted two-colour upper bound and its separate, memory-intensive
Lean replay, see [the asymmetric six-cube proof](Eight.md).
The [weighted 109-bit estimate](Conditional109.md) still assumes five-cube
profile bounds.

Run from [the Lean proofs package](../../projects/googology.lean/proofs/):

```sh
lake build GoogologyProofs.GrahamCube
lake env lean Examples/GrahamCubeAudit.lean
```

The build uses the pinned Lean and mathlib versions. The certificate is in the
repository: no SAT solver, Python or network access is needed for replay.
The audit checks transitive axioms and fails on anything beyond `propext`,
`Classical.choice` and `Quot.sound`.

All names below are in `GoogologyProofs.GrahamCube`. A colouring is on **all**
unordered pairs of distinct binary vertices, not just distance-one edges.
Loops never occur in the conclusion and can be assigned one fixed colour.
`HasPlane` requires distinctness, a nontrivial real affine dependence and all
six edges of a single colour. `hasPlane_iff_boxes` establishes the equivalence
to disjoint flips in both directions, for every dimension.

| Hypothesis on the colouring | First forced dimension | Lean theorem |
| --- | ---: | --- |
| Each of three disjoint coordinate swaps preserves it | 10 | [threshold](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube.lean) |
| Every coordinate permutation preserves it | 10 | [perm_threshold](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube.lean) |
| Toggling each of three specified bits at both endpoints preserves it | 7 | [translation_threshold](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Translations.lean) |

The specified coordinates are arbitrary injections of six or three positions.
In the first row the swaps act **separately**. The last row describes a
translation of the cube, not a permutation of coordinate positions. None of
these thresholds is for unrestricted colourings. [direction_gap](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Direction.lean)
shows that colouring by signed direction alone does not imply translations:
colour comparable vertices red, all other pairs blue. The all-zero/all-one
pair becomes incomparable when a single coordinate is toggled. This example
separates hypotheses; it is not a planar-clique-avoiding colouring.

[Lower.lean](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Lower.lean) uses the explicit construction of
[Yair Nik Atala Ríos, version 2](https://doi.org/10.5281/zenodo.25684299).
At even distance use weight parity, inverted at distances 4 and 6; we take
constant colour on odd distances. Adjoining complements of the three selected
bits lifts translations to swaps, giving the lower example in dimension six.

[Schur.lean](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Schur.lean) gives an independent proof for full permutation
symmetry, with no import of the certificate. For the local sufficient
condition `Schur.nine_vertices` use these five ordered rectangles:

| Masks x,y,z,w | Colour classes of xy/zw, xz/yw, xw/yz |
| --- | --- |
| 0, 1, 2, 3 | a, a, b |
| 0, 3, 20, 23 | b, b, d |
| 0, 1, 28, 29 | a, c, d |
| 1, 3, 28, 30 | a, d, e |
| 1, 2, 29, 30 | b, c, e |

Only 23 unordered edges on nine labels appear. The five variables stand for
two possible colours. In the ten-cube instantiate each mask by its five bits
followed by their complements. A permutation matching the four counts of
ordered bit pairs transports each edge to a representative. The five Schur
relations force one of the rows to be monochromatic. The local lemma assumes
these colour matches, not the existence of such an embedding in every colouring.

## Resolution data and provenance

[Slice.res](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Slice.res) is adapted from Adam Henriksson's *Coordinate Symmetries
and Monochromatic Planar Cliques*, [Zenodo 25009523](https://doi.org/10.5281/zenodo.25009523),
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The conversion
reorders rectangle vertices, renumbers edge orbits and replaces RUP hints by
binary resolution steps. To compare against the pinned archive run
`python GoogologyProofs/GrahamCube/rebuild.py` (or supply a local zip path).
Use `--write` only to regenerate. Only the two data entries are read.

ID 1, implicit, fixes the colour of orbit 1 by interchanging colours. Each
subsequent ID is one plus its physical line number. The first 3,764 lines
are signed rectangle clauses `sign x y z w`, with sign 1 for positive and 0
for negative. The remaining 5,835 lines have form `2 start [premise pivot]...`.
The orbit number is `8*(16*a+b)+s` where a,b are the ordered high four bits
of the two endpoints and s is their low three-bit XOR. The pivot is twice
that number plus one if the premise supplies the negative literal.

[Replay.lean](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Replay.lean) constructs ordinary Lean proof terms. The kernel
checks the rectangle predicate and recomputes both literal masks from the
[resolution lemma](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Resolution.lean) at each of 84,728 applications. ID 9600
must have two empty masks. The converter and its original target clauses
are outside the trust boundary. [Upper.lean](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Upper.lean) then removes colour
normalization. [Slice.lean](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Slice.lean) proves the orbit identification using
only translations on the selected 128 vertices.
