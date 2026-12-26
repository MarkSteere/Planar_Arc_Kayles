import Lax512824Proofs.GeoRoles.Drawing
import Lax512824Proofs.GeoRoles.Degree
import Lax512824Proofs.GeoRoles.Numbering
import Lax512824Proofs.GeoRoles.Colors

/-! Rank, leg and chord notation for the drawing statements. -/
namespace Lax512824Proofs.GeoRoles.DrawingReview

/- The order on one leg. In either direction the pick comes first
on the return. For a decreasing return the vertical leg comes first. -/
inductive Leg where
  | horizontal
  | vertical

def firstLeg (r : Order) (o : Occ) : Leg → Bool
  | .horizontal => increasing r o
  | .vertical => !(increasing r o)

def firstSite (r : Order) (o : Occ) (l : Leg) : Site :=
  if firstLeg r o l then .base (.pick o) else .bend o

def lastSite (r : Order) (o : Occ) (l : Leg) : Site :=
  if firstLeg r o l then .bend o else .base (.marker o)

def ports (f : Matrix) (o : Occ) : Leg → List Passage
  | .horizontal =>
    orderedLeg f.order (increasing f.order o)
      (f.diagram.boxes.filter fun c => c.horiz == o)
      (fun c => rightRank f.order c.vert) .a .g
  | .vertical =>
    orderedLeg f.order (increasing f.order o)
      (f.diagram.boxes.filter fun c => c.vert == o)
      (fun c => leftRank f.order c.horiz) .b .h

def legGaps (f : Matrix) (o : Occ) (l : Leg) : List (Site × Site) :=
  let a := firstSite f.order o l
  let b := lastSite f.order o l
  (steps ([(a,a)] ++ ports f o l ++ [(b,b)])).map fun p => (p.1.2, p.2.1)

/-- Insert one midpoint in every gap and retain both ports of each box.
The list records positions along the leg. The port pair stands for a
passage through a box and is never treated as a direct arc. -/
def through (b a : Site) : List Passage → List Role
  | [] => [.site a, .mid a b, .site b]
  | (u,v) :: rest => .site a :: .mid a u :: .site u :: through b v rest

def track (f : Matrix) (o : Occ) (l : Leg) : List Role :=
  through (lastSite f.order o l) (firstSite f.order o l) (ports f o l)

def travel (r : Order) (o : Occ) (l : Leg) (x : Role) : Int :=
  let p := x.point r
  let k := match l with
    | .horizontal => p.1
    | .vertical => p.2
  if increasing r o then k else -k

def onLeg (r : Order) (o : Occ) (l : Leg) (p : Point) : Prop :=
  let a := parabola (leftRank r o)
  let b := parabola (rightRank r o)
  match l with
  | .horizontal => p.2 = a.2 ∧ a.1 ≤ p.1 ∧ p.1 ≤ b.1
  | .vertical => p.1 = b.1 ∧ a.2 ≤ p.2 ∧ p.2 ≤ b.2

def grid (p : Point) : Prop := p.1 % 4 = 0 ∧ p.2 % 4 = 0

/- Chords. Normalize the two ranks so that arc direction does not
affect interval comparisons. The reversed false branch makes its first
vertex the one with the larger rank. -/
def low (r : Order) (e : Base × Base) : Nat := min (r.idxOf e.1) (r.idxOf e.2)
def high (r : Order) (e : Base × Base) : Nat := max (r.idxOf e.1) (r.idxOf e.2)

def longForm (f : Matrix) (e : Base × Base) : Prop :=
  (∃ v ∈ f.variables, ∃ a xs, f.branch v false = a :: xs ∧ e = (.fork v, a)) ∨
  (∃ v ∈ f.variables, ∃ xs a, f.branch v false = xs ++ [a] ∧ e = (a, .merge v)) ∨
  (∃ j : Nat, j + 1 < f.count ∧ e = (.clause j, .skipClause j))

end Lax512824Proofs.GeoRoles.DrawingReview
