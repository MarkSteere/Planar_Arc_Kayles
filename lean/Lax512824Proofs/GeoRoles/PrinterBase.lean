import Lax512824Proofs.GeoRoles.Graph

/-!
List specification of the base graph. Enumerate base vertices with counter loops.
The tests below are intended for listed roles. In particular a listed
skip, bridge, empty clause or delay already certifies its own existence.
-/

namespace Lax512824Proofs.GeoRoles.Printer

/-- Ascending or descending counter scan, with the same bounds. -/
def scan {α : Type} (n : Nat) (back : Bool) (visit : Nat → List α) : List α :=
  (List.range n).flatMap fun i => visit (if back then n - (i + 1) else i)

def hit (f : Matrix) (j c : Nat) : Bool :=
  f.bits[j * (4 * f.rounds) + c]?.getD false

def rows (f : Matrix) (back : Bool) (c : Nat) : List Occ :=
  scan f.count back fun j => if hit f j c then [⟨j,c⟩] else []

def cols (f : Matrix) (back : Bool) (j : Nat) : List Occ :=
  scan (4 * f.rounds) back fun c => if hit f j c then [⟨j,c⟩] else []

def occurrences (f : Matrix) (back : Bool) : List Occ :=
  scan f.count back (cols f back)

def byColumn (f : Matrix) (back : Bool) : List Occ :=
  scan (4 * f.rounds) back (rows f back)

def earlierRow (f : Matrix) (o : Occ) : Bool :=
  (List.range f.count).any fun j => decide (j < o.row) && hit f j o.col

def earlierCol (f : Matrix) (o : Occ) : Bool :=
  (List.range (4 * f.rounds)).any fun c => decide (c < o.col) && hit f o.row c

def column (v : Nat) (positive : Bool) : Nat :=
  2 * v + (if positive then 1 else 0)

/-- Reversing a branch also reverses each delay-marker pair. -/
def side (f : Matrix) (v : Nat) (positive back : Bool) : List Base :=
  let c := column v positive
  let lead := if v % 2 == 1 then [Base.lead v positive] else []
  let body := if (List.range f.count).any (fun j => hit f j c) then
      (rows f back c).flatMap fun o =>
        let d := if earlierRow f o then [Base.between o] else []
        if back then [Base.marker o] ++ d else d ++ [Base.marker o]
    else [Base.spare v positive]
  if back then body ++ lead else lead ++ body

def choices (f : Matrix) (j : Nat) : List Base :=
  if (List.range (4 * f.rounds)).any (hit f j) then
    (cols f false j).flatMap fun o =>
      (if earlierCol f o then [Base.skipLiteral o] else []) ++ [Base.pick o]
  else [Base.empty j]

def base (f : Matrix) : List Base :=
  let front := scan (2 * f.rounds) false fun v =>
    [Base.fork v] ++ side f v true false ++ [Base.merge v] ++
      (if v % 2 == 1 then [Base.bridge v] else [])
  let selectors := if f.count == 0 then [Base.clause 0] else
    scan f.count false fun j =>
      [Base.clause j] ++ choices f j ++
        (if j+1 < f.count then [Base.skipClause j] else [])
  let tail := scan (2 * f.rounds) true fun v => side f v false true
  front ++ selectors ++ tail

def noRowBetween (f : Matrix) (o t : Occ) : Bool :=
  !(List.range f.count).any fun j =>
    decide (o.row < j ∧ j < t.row) && hit f j o.col

def noColBetween (f : Matrix) (o t : Occ) : Bool :=
  !(List.range (4 * f.rounds)).any fun c =>
    decide (o.col < c ∧ c < t.col) && hit f o.row c

/-- First square on a given branch. -/
def firstSquare (f : Matrix) (v : Nat) (p : Bool) : Base → Bool
  | .spare u q => v == u && p == q
  | .marker o => column v p == o.col && !earlierRow f o
  | _ => false

def afterMerge (f : Matrix) (v : Nat) : Base :=
  if v+1 < 2 * f.rounds then .fork (v+1) else .clause 0

/-- Test adjacency in the base graph without generating an arc list.
Both arguments must have been emitted by base. -/
def baseEdge (f : Matrix) : Base → Base → Bool
  | .fork v, .lead u _ => v == u
  | .fork v, b => v % 2 == 0 && (firstSquare f v true b || firstSquare f v false b)
  | .lead v p, b => firstSquare f v p b
  | .spare v _, .merge u => v == u
  | .marker o, .between t =>
      o.col == t.col && decide (o.row < t.row) && noRowBetween f o t
  | .between t, .marker o => t == o
  | .marker o, .merge v =>
      (o.col == 2 * v || o.col == 2 * v + 1) &&
      !((List.range f.count).any fun j => decide (o.row < j) && hit f j o.col)
  | .merge v, b =>
      if v % 2 == 1 then b == .bridge v else b == afterMerge f v
  | .bridge v, b => b == afterMerge f v
  | .clause j, .empty k => j == k
  | .clause j, .pick o => j == o.row && !earlierCol f o
  | .clause j, .skipClause k => j == k
  | .skipClause j, .clause k => j+1 == k
  | .pick o, .skipLiteral t =>
      o.row == t.row && decide (o.col < t.col) && noColBetween f o t
  | .skipLiteral t, .pick o => t == o
  | _, _ => false

end Lax512824Proofs.GeoRoles.Printer
