import Lax512824Proofs.GeoRoles.RankDefs

/-! A strict ordering of both endpoints under an integer linear form.
Taking the negative form exchanges the two segments. A point is represented
by two identical endpoints. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

def score (u v : Int) (p : Point) : Int := u * p.1 + v * p.2

def Apart (r : Order) (x y z t : Role) : Prop :=
  ∃ u v : Int,
    score u v (x.point r) < score u v (z.point r) ∧
    score u v (x.point r) < score u v (t.point r) ∧
    score u v (y.point r) < score u v (z.point r) ∧
    score u v (y.point r) < score u v (t.point r)

def Separate (x y z t : Role) : Prop := x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t

theorem Separate.swap {x y z t : Role} (h : Separate x y z t) : Separate z t x y :=
  ⟨Ne.symm h.1, Ne.symm h.2.2.1, Ne.symm h.2.1, Ne.symm h.2.2.2⟩

theorem Apart.swap {r : Order} {x y z t : Role} (h : Apart r x y z t) : Apart r z t x y := by
  obtain ⟨u,v,h⟩ := h
  refine ⟨-u,-v,?_⟩
  simp only [score, Int.neg_mul] at h ⊢
  omega

def BaseSide (f : Matrix) (a b : Base) : Prop :=
  (a,b) ∈ f.baseEdges ∨ (a = b ∧ a ∈ f.order)

abbrev br (b : Base) : Role := .site (.base b)
abbrev xr (c : Box) (part : Part) : Role := .site (.box c part)

def Half (f : Matrix) (o : Occ) (l : Leg) (x y : Role) : Prop :=
  o ∈ f.occurrences ∧ ∃ g ∈ legGaps f o l, (x,y) ∈ gapEdges g

end Lax512824Proofs.GeoRoles.DrawingReview
