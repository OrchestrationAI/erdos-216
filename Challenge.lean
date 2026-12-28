module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Erdos216

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- No three distinct points of `P` are collinear. -/
def InGeneralPosition (P : Finset Plane) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
    (q 0 - p 0) * (r 1 - p 1) ≠ (q 1 - p 1) * (r 0 - p 0)

/-- Every point of `Q` is a vertex of its convex hull. -/
def InConvexPosition (Q : Finset Plane) : Prop :=
  ∀ q ∈ Q, q ∉ convexHull ℝ ((Q : Set Plane) \ {q})

/-- An empty convex `k`-gon has no other point of `P` in its convex hull. -/
def HasEmptyPolygon (k : ℕ) (P : Finset Plane) : Prop :=
  ∃ Q ⊆ P, Q.card = k ∧ InConvexPosition Q ∧
    ∀ p ∈ P, p ∈ convexHull ℝ (Q : Set Plane) → p ∈ Q

/-- For every size, there is a point set in general position with no empty
convex polygon having at least seven vertices. -/
theorem paper_theorem (n : ℕ) :
    ∃ P : Finset Plane,
      P.card = n ∧ InGeneralPosition P ∧ ∀ k ≥ 7, ¬ HasEmptyPolygon k P := by
  sorry

end Erdos216
