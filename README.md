# Erdős Problem 216: A Short, Lean-Verified Proof by Triangle Containment

[C. M. Hong](https://github.com/cm-hong) · [OrchestrationAI.com](https://orchestrationai.com) · [Paper and original Lean files](https://doi.org/10.5281/zenodo.25656756)

## Result and scope

For every natural number `n`, the development constructs exactly `n` points in the real Euclidean plane, with no three collinear, and proves that no subset of at least seven points is in convex position with no other point of the set in its convex hull. Thus the same point set avoids empty convex `k`-gons for every `k ≥ 7`. It makes no claim about the exact six-vertex threshold.

The complete mathematical development is in `Erdos216.lean`. `Challenge.lean` states the target theorem in the comparator interface; `Solution.lean` imports the completed proof. `comparator.json` specifies the theorem and permitted standard Lean axioms.

## Reproduction

The Lake project pins Lean 4.37.1 and Mathlib v4.37.1. With Elan, Git, and dependencies available, run:

```sh
lake exe cache get
lake build
lake env lean Check.lean
lake comparator
```

`verification.txt` records the original source checks and hashes before conversion to Lean modules. See [GitHub Actions](https://github.com/OrchestrationAI/erdos-216/actions) for the Palomar checks on the updated files. The `Check.lean` file is a separate theorem check. No Python computation is imported by Lean.

## Proof map

* `InGeneralPosition`, `InConvexPosition`, and `HasEmptyPolygon` use the orientation determinant and Mathlib convex hull. Since collinear triples are excluded, no other ambient point can lie on an edge.
* `construct` builds exactly `n` points from subsets of sizes `ceil(n/2)` and `floor(n/2)`. `Grid.combine` and `Grid.alternate` handle both parities.
* `Horton.gp` proves general position. `Horton.four` finds points on opposite sides of a joining line.
* `Horton.seven` proves a trapping configuration for every subset with at least seven marks. The fourth point may itself be marked.
* Barycentric coordinates establish containment; `Trapped.not_clear` then rules out an empty convex polygon with at least seven vertices.
* `Erdos216.paper_theorem` is the full arbitrary-size result.

The line counts in `NOVELTY.md` refer to the original source. See `NOVELTY.md` for the relation to Horton’s proof and earlier Lean developments.
