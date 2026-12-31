# A conditional 109-bit tail from weighted triples

[研究归档](README.md)

[Eight.lean](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Eight.lean) proves $N_*\le B(191)<T_8$ unconditionally. The separate
[Conditional109.lean](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Conditional109.lean) proves $\mathrm{ProfileBounds}\Rightarrow N_*\le B(109)$.
The hypothesis is explicit. [check_profiles.py](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/check_profiles.py) checks
numerical evidence for it; no solver result enters the Lean environment.
Both budgets use the same four-step B from [the unrestricted proof](Eight.md).

## Why retain the distribution?

Consider a plane-free slice with M = 2^25 rows and C = 2^84 columns. For each
internal four-cube table p and column j, let m(p,j) count its rows there.
If p occurs at two cells, their four-cubes give a five-cube direction colouring:
the two internal tables agree and all cross edges depend only on the signed
inner difference. A monochromatic rectangle would map back to a forbidden plane.
Thus any table with no plane-free extension occurs at most once in the *whole*
array. There are only 2^40 internal tables, including those never seen.

For each extendible p take a common set of allowed oriented nine-bit records
of size r(p), allowing the other 24 internal bits to vary once the four axes
and twelve two-coordinate directions are fixed. Each occurrence of an ordered
triple of distinct rows with that table yields three such records. A repeated
triple with the same records in two columns forces a match by the two-colour
pigeonhole principle and hence the certified six-cube obstruction. Therefore

    sum_j m(p,j)(m(p,j)-1)(m(p,j)-2) ≤ M^3 r(p)^3.

This holds separately for each table. Pooling the right sides before using
the row counts lets the largest class pay for other tables. Instead choose
(w,a) separately for each class so that for every nonnegative integer m,

    1980 m ≤ a + w m(m-1)(m-2).

The five choices are the lines through consecutive values q and q+1 of the
ordered triple polynomial for q = 2,3,4,6,12. [Weighted109.lean](../../projects/googology.lean/proofs/GoogologyProofs/GrahamCube/Weighted109.lean)
proves them, the triple injection and the sum contradiction. The data below
are external. The last class alone contributes 600,077,808,000 of the old
unweighted 745,939,194,912.

| r | Labelled tables | w | a |
| ---: | ---: | ---: | ---: |
| 2 | 2,880 | 330 | 3,960 |
| 4 | 150,048 | 330 | 3,960 |
| 6 | 395,520 | 330 | 3,960 |
| 8 | 5,952 | 330 | 3,960 |
| 12 | 1,070,592 | 330 | 3,960 |
| 18 | 450,480 | 110 | 5,280 |
| 22 | 311,040 | 110 | 5,280 |
| 24 | 1,413,984 | 55 | 6,600 |
| 41 | 1,718,304 | 22 | 9,240 |
| 90 | 823,152 | 5 | 17,160 |

Give all nonextendible tables w = a = 0 and charge a separate allowance of
1980 per possible table. With A = sum a(p) and W = sum w(p) r(p)^3, this gives

    1980 M C ≤ 1980 · 2^40 + C A + M^3 W.

At A = 49,790,505,600 and W = 7,977,044,589,888 the left side exceeds the
right by 20,640,803,794,111,489,968,607,693,211,959,296. Smaller sums also
suffice. No claim about a seven-level tower follows.

## Reproduction and the outstanding proof

From [the Lean proofs package](../../projects/googology.lean/proofs/) after the unrestricted build:

    lake build GoogologyProofs.GrahamCube.Conditional109
    lake env lean Examples/GrahamConditionalAudit.lean
    python GoogologyProofs/GrahamCube/check_profiles.py

The last command uses python-sat 1.9.dev28. CaDiCaL 1.9.5 and Glucose 4
agree on the 67 normalized prefixes and their respective two projection
counts. The 121 directions give 330 different rectangle constraints. Each
projection blocks exactly the selected bits, not the entire satisfying model.

To discharge ProfileBounds, certify that the five-cube constraints follow
from avoidance, prove normalization and restoration of labelled tables,
and prove coverage of both projections for each prefix. In particular,
blocking every listed projection must close with a checked refutation. Then
bound the two sums and construct the common allowed sets in Weights.Estimates.
A matching total number of models or agreement of two solvers is insufficient.
