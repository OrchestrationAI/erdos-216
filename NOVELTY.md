# Comparison with earlier proofs

Review date: 26 December 2026

## Assessment

The theorem, recursive construction, four-point argument, and use of an
interior point of a triangle all have precedents. The manuscript offers a
compact exposition and a separate Lean implementation. It makes no claim of
a new theorem, a first Lean proof, or a shortest known proof.

## Mathematical precedents

1. [J. D. Horton, 1983](https://doi.org/10.4153/CMB-1983-077-8), pp. 482–484.
   The proof starts with binary coordinates, establishes separation, and
   compares rightmost differing bits to bound the number of selected
   vertices in each half by three. The comparison in the abstract concerns
   this argument. The third printed page mainly contains references.
2. [P. Valtr, 1992](https://doi.org/10.1007/BF02187831), Theorems 3.3 and 3.8.
   Valtr already proves that Horton sets are 4-closed and have no 7-hole.
   This is a direct precedent for the geometric simplification.
3. [J. Matoušek, 2003](https://kam.mff.cuni.cz/~matousek/kvg1-tb.pdf),
   §3.2, Lemmas 3.2.3–3.2.4 and Proposition 3.2.5. Alternation provides a
   point above a four-cup. The majority argument then excludes seven holes.

The four-mark formulation permits the extra point to be marked. If the
four marks fail to form a cup, a middle mark above its chord already works.
Otherwise the usual closure lemma supplies a point above a segment. Thus
this formulation combines two cases of the classical argument.

## Five earlier Lean developments

The new Lean theorem uses one set of n points simultaneously for all k ≥ 7.
In each earlier development we count through a theorem that covers all
k ≥ 7. The unit is a nonblank, noncomment line of Lean, not a measure of
mathematical difficulty. Repository links pin the exact revisions reviewed.

| Source | End of range | Lines of code |
| --- | --- | ---: |
| Erdos216.lean (this package) | paper_theorem, L513 | 416 |
| [star7js](https://github.com/star7js/erdos-lean/blob/a8bbb56ba91c0835ab4b6d5b779dd7f77161b175/Erdos/Erdos216.lean#L681) | exists_no_hole_of_seven_le, L698 | 565 |
| [IamMikeHelsel](https://github.com/IamMikeHelsel/lean-erdos-proofs/blob/7915ff41a0ad67445fd3dba137bee70e59bea92b/Solution.lean#L759) | horton, L762 | 587 |
| [WSGMReallyAi](https://github.com/WSGMReallyAi/lean-small-problems/blob/e35462d19525956eb2c7e9c885c13033c038042d/LeanSmallProblems/Erdos216.lean#L745) | horton, L795 | 635 |
| [Jingze Liu](https://github.com/Theodore-Liu/erdos-216-lean/blob/28cf8dda1b36166b00634daaf04e7c96008782f9/Erdos216Lean/Horton.lean#L1054) | erdos_216_variants_horton_proof, L1065 plus Defs | 933 |

| [tester-lean](https://github.com/tester-lean/jsp-000198-horton-lean/blob/313363e3613d0bc1ce1ad2ba7a8e7d26b1645fd0/Prize/Horton.lean#L83) | horton_no_empty_k_gon, L88 plus imports | 905 |

Count each entry file from L1 through the last proof line indicated.
Strip line comments and nested block comments, preserving line breaks.
Count lines containing any remaining non-whitespace character. Include
declarations and imports. Count project-local Lean dependencies in full
once each. Exclude external libraries, challenge or audit wrappers, build
configuration and downstream theorems. For example, the heptagon-only
specialization and axiom checks after L513 are excluded here.

* Liu contributes 899 lines in Horton.lean plus 34 in Erdos216Lean/Defs.lean.
* tester-lean contributes 70 lines in Prize/Horton.lean through L88. Under
  Prize/ the dependencies are Geometry/EmptyPolygon.lean (133) and the six
  modules in Horton/ named Basic (59), Construction (124), GeneralPosition
  (103), Indices (51), NoEmptySeven (133) and Visibility (232).
* The other four files (including the present proof) import only Mathlib.
  In particular, the star7js comparison uses the closed-hull theorem.
  Its separate interior extension is excluded.

All six proofs cover the negative range. Some produce explicit integer
coordinates or use topological interior. In general position, a point of
the ambient set distinct from the vertices cannot lie on a polygon edge.
The two emptiness conventions therefore agree. Additional formal work
for coordinates, topology, different definitions and library versions
affects length, as does formatting. The figures describe these source
files and do not establish a shortest possible proof.

## What is simpler

Four earlier proofs use four-point lemmas about cups and caps. See star7js
not_open, IamMikeHelsel cup_cap, WSGMReallyAi cup and cap, and Liu
no_open_four_cup and no_open_four_cap. The tester-lean proof uses visibility
lemmas not_upper_four and not_lower_four in Horton/Visibility.lean. Here Horton.four takes arbitrary
marks and returns a point above a chord and another below a chord, possibly
for different pairs. In particular, when a mark already lies above the
chord, it can serve as the point. This removes the convex-chain hypothesis
from that step. It is an expository simplification of a known argument.

The triangle statement has especially close precedents. WSGMReallyAi main
(L521) explicitly extracts a triangle on three marks containing a point
of the ambient level. Helsel good_card uses a related obstruction, and
Liu chord_point_interior uses the same orientation geometry. The present
paper makes no claim of priority for those ideas. The comparison is based on
inspection of five earlier developments. Only the present proof was recompiled.
