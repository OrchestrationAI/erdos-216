import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem 216: A Short, Lean-Verified Proof by Triangle Containment

C. M. Hong, Orchestration AI, Inc.

J. D. Horton, Sets with no empty convex 7-gons (1983).
P. Valtr, Convex independent sets and 7-holes in restricted planar point sets (1992).
J. Matoušek, Introduction to Discrete Geometry, §3.2 (2003).

The main theorem is Erdos216.paper_theorem. Erdos216.Horton.seven
extracts the triangle certificate without assuming convex position.
-/
set_option autoImplicit false

namespace Erdos216

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def area (a b t : Plane) : ℝ :=
  (b 0 - a 0) * (t 1 - a 1) - (b 1 - a 1) * (t 0 - a 0)

theorem area_sum (a b t w : Plane) :
    area a b t = area w b t + area a w t + area a b w := by
  unfold area
  ring

theorem barycentric (a b t w : Plane) :
    area a b t • w = area w b t • a + area a w t • b + area a b w • t := by
  ext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;>
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, area] <;> ring

theorem positive_area (a b t w : Plane) (h₁ : 0 < area a b w)
    (h₂ : 0 < area w b t) (h₃ : 0 < area a w t) : 0 < area a b t := by
  rw [area_sum a b t w]
  exact add_pos (add_pos h₂ h₃) h₁

/-- The containment step can be used for any convex set containing the marks. -/
theorem triangle_mem {S : Set Plane} (hS : Convex ℝ S) {a b t w : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (ht : t ∈ S)
    (h₁ : 0 < area a b w) (h₂ : 0 < area w b t) (h₃ : 0 < area a w t) :
    w ∈ S := by
  have hD := positive_area a b t w h₁ h₂ h₃
  have hE := add_pos h₂ h₃
  have hsum := area_sum a b t w
  have hab := hS ha hb (div_pos h₂ hE).le (div_pos h₃ hE).le
    (by rw [← add_div, div_self hE.ne'])
  have h := hS hab ht (div_pos hE hD).le (div_pos h₁ hD).le
    (by rw [← add_div, ← hsum, div_self hD.ne'])
  rw [smul_add, smul_smul, smul_smul,
      show (area w b t + area a w t) / area a b t *
        (area w b t / (area w b t + area a w t)) = area w b t / area a b t by field_simp,
      show (area w b t + area a w t) / area a b t *
        (area a w t / (area w b t + area a w t)) = area a w t / area a b t by field_simp] at h
  have hw := congrArg (fun v : Plane => (area a b t)⁻¹ • v) (barycentric a b t w)
  rw [inv_smul_smul₀ hD.ne', smul_add, smul_add, smul_smul, smul_smul, smul_smul] at hw
  rw [hw]
  simpa only [div_eq_inv_mul] using h

/-- No three distinct points of the finite set are collinear, expressed by
the nonvanishing of the two-dimensional orientation determinant. -/
def InGeneralPosition (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
    (q 0 - p 0) * (r 1 - p 1) ≠ (q 1 - p 1) * (r 0 - p 0)

/-- Every point of the finite set is a vertex of its convex hull. -/
def InConvexPosition (Q : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ q ∈ Q, q ∉ convexHull ℝ ((Q : Set (EuclideanSpace ℝ (Fin 2))) \ {q})

/-- An empty convex k-gon in a set in general position has k vertices
in convex position and no other point of the set in its convex hull.
General position makes hull-emptiness equivalent to interior-emptiness. -/
def HasEmptyPolygon (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ Q ⊆ P, Q.card = k ∧ InConvexPosition Q ∧
    ∀ p ∈ P, p ∈ convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))) → p ∈ Q

open Finset
open scoped Classical
noncomputable section

def Sep (s : ℝ) (A B : Finset Plane) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a 0 < b 0 → ∀ t ∈ B, 0 < s * area a b t

def Alt (A B : Finset Plane) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a 0 < b 0 → ∃ t ∈ B, a 0 < t 0 ∧ t 0 < b 0

structure Split (s : ℝ) (A B : Finset Plane) : Prop where
  up : Sep s A B
  down : Sep (-s) B A
  between : Alt A B
  between' : Alt B A
  cross : ∀ a ∈ A, ∀ b ∈ B, a 0 ≠ b 0

variable {s : ℝ} {A B P Q : Finset Plane}
theorem Split.flip (h : Split s A B) : Split (-s) B A :=
  ⟨h.down, by simpa using h.up, h.between', h.between,
    fun b hb a ha => (h.cross a ha b hb).symm⟩

inductive Horton : Finset Plane → Prop where
  | small {P : Finset Plane} (h : P.card ≤ 1) : Horton P
  | join {A B : Finset Plane} (split : Split 1 A B) (left : Horton A) (right : Horton B) :
      Horton (A ∪ B)

theorem cyc (a b c : Plane) : area a b c = area b c a := by unfold area; ring
theorem rev (a b c : Plane) : area a b c = - area b a c := by unfold area; ring
theorem last_rev (a b c : Plane) : area a b c = - area a c b := by unfold area; ring

/-! ## Distinct abscissae, noncollinearity and witnesses -/

theorem Horton.uniqueX (hp : Horton P) :
    ∀ a ∈ P, ∀ b ∈ P, a 0 = b 0 → a = b := by
  induction hp with
  | small h => exact fun a ha b hb _ => card_le_one.mp h a ha b hb
  | join h _ _ ia ib =>
    intro a ha b hb he
    rcases mem_union.mp ha with l|l <;> rcases mem_union.mp hb with r|r
    · exact ia a l b r he
    · exact (h.cross a l b r he).elim
    · exact (h.cross b r a l he.symm).elim
    · exact ib a l b r he

theorem mixed_ne (h : Split s A B) (g : Horton A) {a b c : Plane}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ B) (ne : a ≠ b) : area a b c ≠ 0 := by
  intro e
  rcases lt_or_gt_of_ne (fun eq => ne (g.uniqueX a ha b hb eq)) with l|r
  · have t := h.up a ha b hb l c hc
    rw [e, mul_zero] at t
    exact lt_irrefl _ t
  · have t := h.up b hb a ha r c hc
    rw [rev, e, neg_zero, mul_zero] at t
    exact lt_irrefl _ t

theorem Horton.general (hp : Horton P) :
    ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → area a b c ≠ 0 := by
  induction hp with
  | small h => exact fun a ha b hb _ _ ab => (ab (card_le_one.mp h a ha b hb)).elim
  | join h ga gb ia ib =>
    intro a ha b hb c hc ab ac bc
    rcases mem_union.mp ha with x|x <;> rcases mem_union.mp hb with y|y <;>
      rcases mem_union.mp hc with z|z
    · exact ia a x b y c z ab ac bc
    · exact mixed_ne h ga x y z ab
    · rw [cyc, cyc]; exact mixed_ne h ga z x y ac.symm
    · rw [cyc]; exact mixed_ne h.flip gb y z x bc
    · rw [cyc]; exact mixed_ne h ga y z x bc
    · rw [cyc, cyc]; exact mixed_ne h.flip gb z x y ac.symm
    · exact mixed_ne h.flip gb x y z ab
    · exact ib a x b y c z ab ac bc

theorem Horton.gp (hp : Horton P) : InGeneralPosition P := by
  intro a ha b hb c hc ab ac bc
  exact sub_ne_zero.mp (hp.general a ha b hb c hc ab ac bc)

theorem ordered_pair (g : Horton P) (sub : Q ⊆ P) (size : 1 < Q.card) :
    ∃ a ∈ Q, ∃ b ∈ Q, a 0 < b 0 := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp size
  rcases lt_or_gt_of_ne (fun eq => ab (g.uniqueX a (sub ha) b (sub hb) eq)) with l|r
  · exact ⟨a,ha,b,hb,l⟩
  · exact ⟨b,hb,a,ha,r⟩

theorem card_split (sub : Q ⊆ A ∪ B) :
    Q.card ≤ (Q ∩ A).card + (Q ∩ B).card := by
  have h := card_union_le (Q ∩ A) (Q ∩ B)
  rwa [← inter_union_distrib_left, inter_eq_left.mpr sub] at h

def Witness (s : ℝ) (P Q : Finset Plane) : Prop :=
  ∃ a ∈ Q, ∃ b ∈ Q, ∃ w ∈ P, a 0 < w 0 ∧ w 0 < b 0 ∧ 0 < s * area a b w

theorem Witness.extend (h : Witness s A Q) (sub : A ⊆ P) : Witness s P Q := by
  obtain ⟨a,ha,b,hb,w,hw,e⟩ := h
  exact ⟨a,ha,b,hb,w,sub hw,e⟩

/-! ## Four marked points -/

theorem occupied (sub : Q ⊆ A ∪ B) (ne : ¬ Q ⊆ B) :
    ∃ x ∈ Q, x ∈ A := by
  by_contra h
  apply ne
  intro x hx
  exact (mem_union.mp (sub hx)).resolve_left (fun ha => h ⟨x,hx,ha⟩)

/-- At the first split meeting both sides, two marks in the lower copy
suffice. Otherwise two upper marks lie on one side of a lower mark. -/
theorem mixed_four (h : Split s A B) (ga : Horton A) (gb : Horton B)
    (sub : Q ⊆ A ∪ B) (size : 4 ≤ Q.card) (ne : ¬ Q ⊆ B) :
    Witness s (A ∪ B) Q := by
  by_cases two : 1 < (Q ∩ A).card
  · obtain ⟨a,ha,b,hb,ab⟩ := ordered_pair ga (inter_subset_right) two
    obtain ⟨aq,al⟩ := mem_inter.mp ha
    obtain ⟨bq,bl⟩ := mem_inter.mp hb
    obtain ⟨w,wu,aw,wb⟩ := h.between a al b bl ab
    exact ⟨a,aq,b,bq,w,mem_union_right _ wu,aw,wb,h.up a al b bl ab w wu⟩
  obtain ⟨l,lq,la⟩ := occupied sub ne
  have count := card_split sub
  have partition := card_filter_add_card_filter_not (s := Q ∩ B) (fun x => x 0 < l 0)
  have big : 1 < ((Q ∩ B).filter (fun x => x 0 < l 0)).card ∨
      1 < ((Q ∩ B).filter (fun x => ¬x 0 < l 0)).card := by omega
  rcases big with left | right
  · obtain ⟨a,ha,w,hw,aw⟩ := ordered_pair gb
      (fun _ hx => (mem_inter.mp (mem_filter.mp hx).1).2) left
    obtain ⟨aq,ab⟩ := mem_inter.mp (mem_filter.mp ha).1
    obtain ⟨wb,wl⟩ := mem_filter.mp hw
    have wu := (mem_inter.mp wb).2
    refine ⟨a,aq,l,lq,w,mem_union_right _ wu,aw,wl,?_⟩
    rw [last_rev, mul_neg, ← neg_mul]
    exact h.down a ab w wu aw l la
  · obtain ⟨w,hw,b,hb,wb⟩ := ordered_pair gb
      (fun _ hx => (mem_inter.mp (mem_filter.mp hx).1).2) right
    obtain ⟨bq,bu⟩ := mem_inter.mp (mem_filter.mp hb).1
    obtain ⟨wu,nwl⟩ := mem_filter.mp hw
    have ub := (mem_inter.mp wu).2
    have lw := lt_of_le_of_ne (le_of_not_gt nwl) (h.cross l la w ub)
    refine ⟨l,lq,b,bq,w,mem_union_right _ ub,lw,wb,?_⟩
    rw [cyc, rev, mul_neg, ← neg_mul]
    exact h.down w ub b bu wb l la

theorem Horton.four (g : Horton P) (size : 4 ≤ Q.card) (sub : Q ⊆ P) :
    Witness 1 P Q ∧ Witness (-1) P Q := by
  induction g with
  | small h => have := card_le_card sub; omega
  | @join A B h ga gb ia ib =>
    by_cases l : Q ⊆ A
    · exact ⟨(ia l).1.extend subset_union_left, (ia l).2.extend subset_union_left⟩
    by_cases r : Q ⊆ B
    · exact ⟨(ib r).1.extend subset_union_right, (ib r).2.extend subset_union_right⟩
    refine ⟨mixed_four h ga gb sub size r, ?_⟩
    rw [union_comm]
    exact mixed_four h.flip gb ga (by rwa [union_comm]) size l

/-! ## Seven marked points and triangle containment -/

/-- A single condition for marked vertices and unmarked ambient points. -/
def Clear (P Q : Finset Plane) : Prop :=
  ∀ w ∈ P, w ∉ convexHull ℝ ((Q : Set Plane) \ {w})

/-- The triangle certificate. The order of a,b,t is chosen counterclockwise.
The fourth point w may itself belong to Q. -/
def Trapped (P Q : Finset Plane) : Prop :=
  ∃ a ∈ Q, ∃ b ∈ Q, ∃ t ∈ Q, ∃ w ∈ P,
    0 < area a b w ∧ 0 < area w b t ∧ 0 < area a w t

theorem Trapped.extend (h : Trapped A Q) (sub : A ⊆ P) : Trapped P Q := by
  obtain ⟨a,ha,b,hb,t,ht,w,hw,pos⟩ := h
  exact ⟨a,ha,b,hb,t,ht,w,sub hw,pos⟩

theorem Trapped.not_clear (h : Trapped P Q) (clear : Clear P Q) : False := by
  obtain ⟨a,aq,b,bq,t,tq,w,hw,u,v,z⟩ := h
  have an : a ≠ w := by intro e; subst w; simp [area] at u
  have bn : b ≠ w := by intro e; subst w; simp [area] at v
  have tn : t ≠ w := by intro e; subst w; simp [area] at v
  let S := (Q : Set Plane) \ {w}
  have ma : a ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨aq,an⟩
  have mb : b ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨bq,bn⟩
  have mt : t ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨tq,tn⟩
  exact clear w hw (triangle_mem (convex_convexHull ℝ S) ma mb mt u v z)

theorem mixed_seven (h : Split s A B) (sub : Q ⊆ A ∪ B)
    (ne : ¬ Q ⊆ A)
    (wit : Witness s A (Q ∩ A)) : Trapped (A ∪ B) Q := by
  obtain ⟨a,ha,b,hb,w,hw,aw,wb,pos⟩ := wit
  obtain ⟨aq,al⟩ := mem_inter.mp ha
  obtain ⟨bq,bl⟩ := mem_inter.mp hb
  obtain ⟨t,tq,tu⟩ := occupied (A := B) (B := A) (by rwa [union_comm]) ne
  have u := h.up w hw b bl wb t tu
  have v := h.up a al w hw aw t tu
  rcases (mul_pos_iff.mp pos) with ⟨sp,p⟩|⟨sn,p⟩
  · exact ⟨a,aq,b,bq,t,tq,w,mem_union_left _ hw,p,
      pos_of_mul_pos_right u sp.le, pos_of_mul_pos_right v sp.le⟩
  · have n1 := neg_of_mul_pos_right u sn.le
    have n2 := neg_of_mul_pos_right v sn.le
    refine ⟨b,bq,a,aq,t,tq,w,mem_union_left _ hw,?_,?_,?_⟩
    · rw [rev]; exact neg_pos.mpr p
    · rw [rev]; exact neg_pos.mpr n2
    · rw [rev]; exact neg_pos.mpr n1

theorem Horton.seven (g : Horton P) (size : 7 ≤ Q.card) (sub : Q ⊆ P)
    : Trapped P Q := by
  induction g with
  | small h => have := card_le_card sub; omega
  | @join A B h ga gb ia ib =>
    by_cases l : Q ⊆ A
    · exact (ia l).extend subset_union_left
    by_cases r : Q ⊆ B
    · exact (ib r).extend subset_union_right
    have c := card_split sub
    by_cases m : 4 ≤ (Q ∩ A).card
    · exact mixed_seven h sub l (ga.four m inter_subset_right).1
    have n : 4 ≤ (Q ∩ B).card := by omega
    rw [union_comm] at sub ⊢
    exact mixed_seven h.flip sub r (gb.four n inter_subset_right).2

theorem Horton.noHole (g : Horton P) (k : ℕ) (hk : 7 ≤ k) : ¬ HasEmptyPolygon k P := by
  rintro ⟨Q,sub,size,conv,empty⟩
  apply (g.seven (hk.trans size.ge) sub).not_clear
  intro w hw inside
  have all : w ∈ convexHull ℝ (Q : Set Plane) :=
    convexHull_mono Set.sdiff_subset inside
  exact conv w (empty w hw all) inside

/-! ## Affine copies of Horton sets -/

def copyPt (d y : ℝ) (p : Plane) : Plane :=
  WithLp.toLp 2 ![2 * p 0 + d, p 1 + y]

@[simp] theorem copy_x (d y : ℝ) (p : Plane) : copyPt d y p 0 = 2 * p 0 + d := rfl
@[simp] theorem copy_y (d y : ℝ) (p : Plane) : copyPt d y p 1 = p 1 + y := rfl

theorem copy_inj (d y : ℝ) : Function.Injective (copyPt d y) := by
  intro p q h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  simp only [copy_x, copy_y] at h0 h1
  ext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl|rfl <;> linarith

theorem copy_lt {d y : ℝ} {p q : Plane} :
    copyPt d y p 0 < copyPt d y q 0 ↔ p 0 < q 0 := by
  simp only [copy_x]; constructor <;> intro h <;> linarith

theorem copy_area (d y : ℝ) (a b c : Plane) :
    area (copyPt d y a) (copyPt d y b) (copyPt d y c) = 2 * area a b c := by
  simp only [area, copy_x, copy_y]; ring

theorem Sep.copy (h : Sep s A B) (d y : ℝ) :
    Sep s (A.image (copyPt d y)) (B.image (copyPt d y)) := by
  intro a ha b hb ab t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
  rw [copy_area, mul_left_comm]
  exact mul_pos (by norm_num) (h p hp q hq (copy_lt.mp ab) r hr)

theorem Alt.copy (h : Alt A B) (d y : ℝ) :
    Alt (A.image (copyPt d y)) (B.image (copyPt d y)) := by
  intro a ha b hb ab
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  obtain ⟨w,hw,pw,wq⟩ := h p hp q hq (copy_lt.mp ab)
  exact ⟨_, mem_image_of_mem _ hw, copy_lt.mpr pw, copy_lt.mpr wq⟩

theorem Horton.copy (g : Horton P) (d y : ℝ) : Horton (P.image (copyPt d y)) := by
  induction g with
  | small h => exact .small (card_image_le.trans h)
  | join h _ _ ia ib =>
    rw [image_union]
    refine .join ⟨h.up.copy d y,h.down.copy d y,h.between.copy d y,h.between'.copy d y,?_⟩ ia ib
    intro a ha b hb e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    apply h.cross p hp q hq
    simp only [copy_x] at e
    linarith

/-- Bound both required translation heights simultaneously over the finite
set of triples. Only triples with distinct first two abscissae will be used. -/
theorem bound3 (P : Finset Plane) (f : Plane → Plane → Plane → ℝ) :
    ∃ M : ℝ, ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, f a b c < M := by
  let T := P ×ˢ P ×ˢ P
  let F := T.image (fun t => f t.1 t.2.1 t.2.2)
  obtain ⟨u,hu⟩ := F.finite_toSet.bddAbove
  refine ⟨u+1, fun a ha b hb c hc => lt_of_le_of_lt ?_ (lt_add_one u)⟩
  apply hu
  exact mem_image.mpr ⟨(a,b,c),mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,rfl⟩

/-! ## One height for all separating lines -/

theorem lift (A B : Finset Plane) :
    ∃ M : ℝ, Sep 1 (A.image (copyPt 0 0)) (B.image (copyPt 1 M)) ∧
      Sep (-1) (B.image (copyPt 1 M)) (A.image (copyPt 0 0)) := by
  obtain ⟨M,h⟩ := bound3 (A ∪ B) (fun a b c =>
    max ((b 1 - a 1 - 2 * area a b c) / (2 * (b 0 - a 0)))
        ((b 1 - a 1 + 2 * area a b c) / (2 * (b 0 - a 0))))
  refine ⟨M,?_,?_⟩
  · intro a ha b hb ab t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    have e := (max_lt_iff.mp (h p (mem_union_left _ hp) q (mem_union_left _ hq)
      r (mem_union_right _ hr))).1
    have bet := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2)
      (sub_pos.mpr (copy_lt.mp ab)))).mp e
    simp only [area,copy_x,copy_y] at bet ⊢
    linarith only [bet]
  · intro a ha b hb ab t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    have e := (max_lt_iff.mp (h p (mem_union_right _ hp) q (mem_union_right _ hq)
      r (mem_union_left _ hr))).2
    have bet := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2)
      (sub_pos.mpr (copy_lt.mp ab)))).mp e
    simp only [area,copy_x,copy_y] at bet ⊢
    linarith only [bet]

/-! ## Alternation of the two copies -/

/-- Consecutive abscissae give a convenient invariant even for odd sizes. -/
structure Grid (P : Finset Plane) (n : ℕ) : Prop where
  index : ∀ p ∈ P, ∃ i : ℕ, i < n ∧ p 0 = (i : ℝ)
  point : ∀ i : ℕ, i < n → ∃ p ∈ P, p 0 = (i : ℝ)

variable {n : ℕ}

theorem Grid.even (g : Grid A ((n+1)/2)) {p : Plane}
    (hp : p ∈ A.image (copyPt 0 0)) :
    ∃ i : ℕ, i < (n+1)/2 ∧ p 0 = ((2*i : ℕ) : ℝ) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨i,hi,e⟩ := g.index a ha
  exact ⟨i,hi,by simp [e]⟩

theorem Grid.odd (g : Grid B (n/2)) {M : ℝ} {p : Plane}
    (hp : p ∈ B.image (copyPt 1 M)) :
    ∃ i : ℕ, i < n/2 ∧ p 0 = ((2*i+1 : ℕ) : ℝ) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨i,hi,e⟩ := g.index a ha
  exact ⟨i,hi,by simp [e]⟩

theorem Grid.combine (ga : Grid A ((n+1)/2)) (gb : Grid B (n/2)) (M : ℝ) :
    Grid (A.image (copyPt 0 0) ∪ B.image (copyPt 1 M)) n := by
  constructor
  · intro p hp
    rcases mem_union.mp hp with l|r
    · obtain ⟨i,hi,e⟩ := ga.even l
      exact ⟨2*i,by omega,e⟩
    · obtain ⟨i,hi,e⟩ := gb.odd r
      exact ⟨2*i+1,by omega,e⟩
  · intro i hi
    by_cases v : i % 2 = 0
    · obtain ⟨a,ha,e⟩ := ga.point (i/2) (by omega)
      refine ⟨copyPt 0 0 a,mem_union_left _ (mem_image_of_mem _ ha),?_⟩
      rw [copy_x,e,add_zero]
      exact_mod_cast (show 2*(i/2) = i by omega)
    · obtain ⟨b,hb,e⟩ := gb.point (i/2) (by omega)
      refine ⟨copyPt 1 M b,mem_union_right _ (mem_image_of_mem _ hb),?_⟩
      rw [copy_x,e]
      exact_mod_cast (show 2*(i/2)+1 = i by omega)

theorem Grid.alternate (ga : Grid A ((n+1)/2)) (gb : Grid B (n/2)) (M : ℝ) :
    Alt (A.image (copyPt 0 0)) (B.image (copyPt 1 M)) ∧
    Alt (B.image (copyPt 1 M)) (A.image (copyPt 0 0)) := by
  constructor
  · intro a ha b hb ab
    obtain ⟨i,hi,e⟩ := ga.even ha
    obtain ⟨j,hj,f⟩ := ga.even hb
    rw [e,f] at ab
    have ij : 2*i < 2*j := by exact_mod_cast ab
    obtain ⟨w,hw,wf⟩ := gb.point i (by omega)
    refine ⟨copyPt 1 M w,mem_image_of_mem _ hw,?_⟩
    rw [e,f,copy_x,wf]
    exact_mod_cast (show 2*i < 2*i+1 ∧ 2*i+1 < 2*j by omega)
  · intro a ha b hb ab
    obtain ⟨i,hi,e⟩ := gb.odd ha
    obtain ⟨j,hj,f⟩ := gb.odd hb
    rw [e,f] at ab
    have ij : 2*i+1 < 2*j+1 := by exact_mod_cast ab
    obtain ⟨w,hw,wf⟩ := ga.point (i+1) (by omega)
    refine ⟨copyPt 0 0 w,mem_image_of_mem _ hw,?_⟩
    rw [e,f,copy_x,wf,add_zero]
    exact_mod_cast (show 2*i+1 < 2*(i+1) ∧ 2*(i+1) < 2*j+1 by omega)

theorem Grid.cross (ga : Grid A ((n+1)/2)) (gb : Grid B (n/2)) (M : ℝ) :
    ∀ a ∈ A.image (copyPt 0 0), ∀ b ∈ B.image (copyPt 1 M), a 0 ≠ b 0 := by
  intro a ha b hb
  obtain ⟨i,_,e⟩ := ga.even ha
  obtain ⟨j,_,f⟩ := gb.odd hb
  rw [e,f]
  exact_mod_cast (show 2*i ≠ 2*j+1 by omega)

/-! ## Construction and the main theorem -/

theorem construct (n : ℕ) :
    ∃ P : Finset Plane, P.card = n ∧ Grid P n ∧ Horton P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n
      exact ⟨∅,rfl,⟨by simp, by simp⟩,.small (by simp)⟩
    by_cases one : n = 1
    · subst n
      refine ⟨{0},by simp,⟨?_,?_⟩,.small (by simp)⟩
      · intro p hp
        obtain rfl := mem_singleton.mp hp
        exact ⟨0,by decide,by simp⟩
      · intro i hi
        have : i = 0 := by omega
        exact ⟨0,by simp,by simp [this]⟩
    obtain ⟨L,lc,lg,lh⟩ := ih ((n+1)/2) (by omega)
    obtain ⟨U,uc,ug,uh⟩ := ih (n/2) (by omega)
    obtain ⟨M,up,down⟩ := lift L U
    obtain ⟨ab,ba⟩ := lg.alternate ug M
    have h := lg.cross ug M
    have disj : Disjoint (L.image (copyPt 0 0)) (U.image (copyPt 1 M)) :=
      disjoint_left.mpr fun {p} hp hq => h p hp p hq rfl
    refine ⟨_,?_,lg.combine ug M,
      .join ⟨up,down,ab,ba,h⟩ (lh.copy 0 0) (uh.copy 1 M)⟩
    rw [card_union_of_disjoint disj, card_image_of_injective _ (copy_inj _ _),
      card_image_of_injective _ (copy_inj _ _),lc,uc]
    omega

/-- Horton's theorem for every finite size, including zero. -/
theorem paper_theorem (n : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ InGeneralPosition P ∧ ∀ k ≥ 7, ¬ HasEmptyPolygon k P := by
  obtain ⟨P,hc,_,g⟩ := construct n
  exact ⟨P,hc,g.gp,g.noHole⟩

/-- The power-of-two specialization. -/
theorem horton_empty_heptagon (k : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = 2 ^ k ∧ InGeneralPosition P ∧ ¬ HasEmptyPolygon 7 P := by
  obtain ⟨P,hc,g,h⟩ := paper_theorem (2 ^ k)
  exact ⟨P,hc,g,h 7 le_rfl⟩

end
end Erdos216

#print axioms Erdos216.Horton.seven
#print axioms Erdos216.paper_theorem
#print axioms Erdos216.horton_empty_heptagon
