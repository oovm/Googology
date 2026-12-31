# Graham's cube: unrestricted two-colour upper bound

[研究归档](README.md)

This proof is separate from the [symmetry thresholds](symmetry.md). The main
statement [Grid.bound191](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Eight.lean) concerns **all** undirected two-colourings
of the complete graph on the binary cube. [Geometry.lean](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Geometry.lean)
defines coplanarity by real affine dependence, requires four distinct vertices
and tests the six unordered pairs, including both diagonals. The least forcing
dimension satisfies $N_*\le B(191)<T_8$, where T(0) = 1 and T(h+1) = 2^T(h).
Starting with b = L, replace b by b + 1 + (3^k · 4^b − 2^b)/2 in order for
k = 3, 2, 1, 0. The result is B(L). Here 191 counts the remaining coordinates
after the four extractions; it is not an upper bound on N* itself. The 111-bit
projection estimate and the external lower bound are not used or certified here.

## Replaying the proof

Run from [the Lean proofs package](../../projects/googology.lean/proofs/) with mathlib installed:

```sh
lake build GoogologyProofs.GrahamCube.GridPartial
lake build GoogologyProofs.GrahamCube.GridCase4
lake build GoogologyProofs.GrahamCube.Eight
lake env lean Examples/GrahamEightAudit.lean
```

The first two targets are dependencies of the third. Building them in this
order reduces peak memory. To check the exact counting and geometry
conditional on the six-cube lemma only, run
`lake build GoogologyProofs.GrahamCube.SharpMinimum`. The large proof is an explicit
opt-in target. Use a clean build for independent review. The binary files
are inputs to elaboration read by IO; when changing a binary or a witness,
remove the corresponding local case/seed build artifacts before rebuilding.
Do not infer that a cached Lake run reread those inputs.

For planning a clean replay, the largest branch alone takes about 8 GB in
compiled proof files. It is split across eight successive imports (GridCase4A
through GridCase4G, then GridCase4) to avoid a Windows file size limit. Each
part reads the positive and negative masks from the preceding theorem types,
not from an assumed checkpoint. On the Windows test host each part takes
several minutes, with no need to run them concurrently. The Lean sources and
binary inputs are the portable artifacts; the compiled modules are local.

## Mathematical dependencies

- [Blocks](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Blocks.lean) defines an injective map preserving rectangles and
  equality on signed differences given the exterior endpoints. [Directions](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Directions.lean)
  counts the 3^k · 4^b signed labels. Reversal fixes exactly 2^b loops. Each
  other orbit has size two. [SharpBlocks](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/SharpBlocks.lean) thus needs just
  (3^k · 4^b − 2^b)/2 bits to choose two identical slices, plus one bit for
  the strict pigeonhole inequality. Only the input to these steps has its
  loops reset. [SharpMinimum](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/SharpMinimum.lean) proves this changes none of
  the six edges among distinct vertices.
- [Count191](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Count191.lean) uses 42 row bits and 149 column bits. A table
  occurring a times contributes a(a−1)(a−2) ≥ 18a−48 **ordered** triples
  of distinct rows. Summing over 2^40 tables gives at least 6·2^42 per
  column. Each record stores three row names, one table and three nine-bit
  comparisons, hence at most 2^(3·42+40+3·9) = 2^193 records. There are
  at least 6·2^191 occurrences, so two different columns repeat a record.
- [Tail191](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Tail191.lean) realizes the 40 internal directions and nine
  displacements (zero and the eight signed unit vectors). Two of the three
  rows agree on the zero displacement between columns. This gives exactly
  the [nine-plus-one hypothesis](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Cells.lean), with no matching condition
  on the diagonals. The resulting monochromatic six edges include both
  diagonals. The embedding carries their rectangle into the original cube.
- [Tower](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Tower.lean) bounds the recurrence by a simpler one counting every
  ordered pair. If 4b < T(h) and b ≥ 10, then four times the next budget is
  below T(h+1). Start at T(4) = 65536. The elementary [Grid](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Grid.lean) and
  [Minimum](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Minimum.lean) also give an alternative conditional reduction
  using 2058 tail bits. The final theorem uses the 191-bit reduction.

## Why the finite proof applies

[Normalize](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Normalize.lean) takes the lexicographically greatest 16-bit prefix
among counterexamples. It proves that permuting and complementing the four
inner coordinates and exchanging colours preserve both the hypotheses and
avoidance. [GridCheck](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/GridCheck.lean) checks all representative identifications
and all prefix improvements against the geometry. It does not assume the
solver's normalization or even that the edge lookup is one-to-one.

[GridWitness](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/GridWitness.lean) and [GridSeeds](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/GridSeeds.lean) generate checked
proofs of 4622 signed rectangle clauses and 322 symmetry clauses. The first
line of `Grid.wit` packs a pair of six-bit endpoints in each 12-bit slot,
indexed from one. Later lines give a sign, four vertices and six edge indices,
or tag 2 with a permutation, complement mask, colour swap and 16 new labels.
`Grid.cnf` contains the corresponding positive and negative literal masks in
decimal, one pair per line. [GridMerge](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/GridMerge.lean) proves four of these
clauses already force the axis patterns 1100, 1110 or 1111. The four unit
clauses added in each branch apply only within that case.

| Branch | Derived clauses | Binary resolutions |
| --- | ---: | ---: |
| 1100 | 10,634 | 229,217 |
| 1110 | 69,135 | 1,432,155 |
| 1111 | 644,550 | 19,743,506 |

[GridReplay](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/GridReplay.lean) generates ordinary kernel-checked declarations
using [Slice.resolve](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Resolution.lean). Each file is an unsigned LEB128 stream
of records: start index, count, then that many (premise index, pivot) pairs.
The pivot is twice the variable index, plus one for a negative premise pivot.
Initial clauses have indices 1 through 4948; every new clause references only
earlier indices. The final clause must reduce to two zero masks. The generated
refutations assume only the displayed conjunctions. [GridPartial](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/GridPartial.lean)
and [Eight](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Eight.lean) discharge them using the checked witnesses and the
axis split. The final audit checks the transitive axioms of the result.

## Optional data regeneration

The Lean build needs neither a SAT solver nor a Rust compiler. To regenerate
in a **new** output directory using Python 3.12, python-sat 1.9.dev28 and
rustc, run `python rebuild_grid.py PATH_TO_NEW_DIRECTORY` from the `GoogologyProofs/GrahamCube` source directory.
[rebuild_grid.py](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/rebuild_grid.py) enumerates the rectangles, emits the
prefix witnesses and obtains Glucose 3 proof logs. [extract_grid.rs](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/extract_grid.rs)
traces conflicts backwards with unit propagation. The script packs the actual
resolvents, which can be stronger than the proposed clauses. Compare the five
Grid data files; the raw logs, operations and extractor executable are temporary.
Solver ordering can differ across releases; only a successful kernel replay
establishes a proof. No native evaluator or solver assertion is an axiom.
