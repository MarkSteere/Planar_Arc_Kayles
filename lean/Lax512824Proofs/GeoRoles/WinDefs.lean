import Lax512824Proofs.GeoRoles.Plane

/-! The role game, with clause and variable definitions contributed by Claude. -/

namespace Lax512824Proofs.GeoRoles.WinnerReview
open Lax512824Proofs.GeoRoles.DrawingReview

/-- Legal play on the original list of directed arcs. -/
def legal (g : Diagram) (x : Role) (s : List Role) (y : Role) : Prop :=
  (x,y) ∈ g.arcs ∧ y ∉ s

def winAfter (g : Diagram) : Nat → Role → List Role → Prop
  | 0, _, _ => False
  | n+1, x, s => ∃ y, legal g x s y ∧ ¬ winAfter g n y (y :: s)

def wins (g : Diagram) (x : Role) (s : List Role) : Prop :=
  winAfter g g.roles.length x s

/-- All listed steps are forced. The final position has no legal move. -/
def forced (g : Diagram) (x : Role) (s : List Role) : List Role → Prop
  | [] => ∀ y, ¬ legal g x s y
  | y :: ys => (∀ z, legal g x s z ↔ z = y) ∧ forced g y (y :: s) ys

def truth (a : Nat → Bool) (o : Occ) : Prop :=
  a (o.col / 2) = (o.col % 2 == 1)

def assigned (f : Matrix) (a : Nat → Bool) : List Base :=
  f.variables.flatMap fun v =>
    [.fork v] ++ f.branch v (a v) ++ [.merge v] ++ bridgeList v

/-- The clauses skipped before o and the choices through its own pick. -/
def selected (f : Matrix) (o : Occ) : List Base :=
  (List.range o.row).flatMap (fun j => [.clause j, .skipClause j]) ++
  (.clause o.row :: (f.choices o.row).take ((f.choices o.row).idxOf (.pick o) + 1))

def seenAtPick (f : Matrix) (a : Nat → Bool) (o : Occ) : List Role :=
  (assigned f a ++ selected f o).map br

def later (f : Matrix) (o : Occ) : List Occ :=
  let column := f.occurrences.filter fun t => t.col == o.col
  column.drop (column.idxOf o + 1)

def suffix (f : Matrix) (o : Occ) : List Role :=
  (later f o).flatMap fun t => [br (.between t), br (.marker t)]

def entry : Leg → Part | .horizontal => .a | .vertical => .b
def exitPort : Leg → Part | .horizontal => .g | .vertical => .h
def spur : Leg → Part | .horizontal => .p | .vertical => .q
def other : Leg → Leg | .horizontal => .vertical | .vertical => .horizontal

def atFork (c : Box) (l : Leg) (s : List Role) : List Role :=
  [xr c .d, xr c .z, xr c .m, xr c (entry l)] ++ s

def finalReply (g : Diagram) (x y : Role) (s : List Role) : Prop :=
  legal g x s y ∧ forced g y (y :: s) []

/-- The base roles marked when the token stands on the clause selector j. -/
def seenAtClause (f : Matrix) (a : Nat → Bool) (j : Nat) : List Role :=
  (assigned f a ++ (List.range j).flatMap (fun i => [Base.clause i, .skipClause i]) ++
    [Base.clause j]).map br

/-- Some row has no true literal. -/
def falsified (f : Matrix) (a : Nat → Bool) : Prop :=
  ∃ i, i < f.count ∧ ∀ o ∈ f.row i, ¬ truth a o

/-- The value for the player of the even variables, with k variables still to choose
from variable v on. -/
def refutes (f : Matrix) : Nat → Nat → (Nat → Bool) → Prop
  | 0, _, a => falsified f a
  | k+1, v, a =>
    if v % 2 = 0 then ∃ b : Bool, refutes f k (v+1) (fun u => if u = v then b else a u)
    else ∀ b : Bool, refutes f k (v+1) (fun u => if u = v then b else a u)

/-- The variable rings passed before variable v. -/
def chosen (f : Matrix) (a : Nat → Bool) (v : Nat) : List Base :=
  (List.range v).flatMap fun u =>
    [Base.fork u] ++ f.branch u (a u) ++ [.merge u] ++ bridgeList u

def station (f : Matrix) (v : Nat) : Base :=
  if v < 2 * f.rounds then .fork v else .clause 0

end Lax512824Proofs.GeoRoles.WinnerReview
