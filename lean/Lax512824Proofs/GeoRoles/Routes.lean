import Lax512824Proofs.GeoRoles.Core

/-!
An occurrence labels both ends of one return. A crossing is named by its
vertical and horizontal occurrences. The order of events is obtained by
a bounded scan of the base ranks. No geometric intersection test or
evaluation of the formula is used to decide any move.
-/

namespace Lax512824Proofs.GeoRoles

structure Box where
  vert : Occ
  horiz : Occ
  deriving DecidableEq, Repr

/-- The nine vertices of a box, before reflections. -/
inductive Part where
  | a | b | m | z | d | g | h | p | q
  deriving DecidableEq, Repr

def Part.all : List Part := [.a, .b, .m, .z, .d, .g, .h, .p, .q]

def Part.edges : List (Part × Part) :=
  [(.a,.m), (.b,.m), (.m,.z), (.z,.d), (.d,.g), (.d,.h),
   (.g,.p), (.p,.b), (.h,.q), (.q,.a)]

def Part.square : Part → Bool
  | .a | .b | .z | .g | .h => true
  | _ => false

/-- Order of base vertices, including the two endpoints of each return. -/
abbrev Order := List Base

def leftRank (r : Order) (o : Occ) : Nat :=
  min (r.idxOf (.pick o)) (r.idxOf (.marker o))

def rightRank (r : Order) (o : Occ) : Nat :=
  max (r.idxOf (.pick o)) (r.idxOf (.marker o))

def increasing (r : Order) (o : Occ) : Bool :=
  r.idxOf (.pick o) < r.idxOf (.marker o)

def crosses (r : Order) (v h : Occ) : Bool :=
  decide (leftRank r v < leftRank r h ∧ leftRank r h < rightRank r v ∧
    rightRank r v < rightRank r h)

def crossings (r : Order) (os : List Occ) : List Box :=
  os.flatMap fun v =>
    (os.filter (crosses r v)).map fun h => ⟨v,h⟩

/-- A site is a vertex other than the midpoint of an external gap. -/
inductive Site where
  | base (v : Base)
  | box (c : Box) (part : Part)
  | bend (o : Occ)
  deriving DecidableEq, Repr

def Site.square : Site → Bool
  | .base v => v.square
  | .box _ part => part.square
  | .bend _ => true

/-- Each ordered pair of consecutive gap ends gets exactly one circle.
Its two incident arcs are generated together from this one label. -/
inductive Role where
  | site (v : Site)
  | mid (src dst : Site)
  deriving DecidableEq, Repr

def Role.square : Role → Bool
  | .site v => v.square
  | .mid .. => false

/-- A passage records only the entrance and exit. It contributes no shortcut
arc. The internal moves at a crossing come solely from Part.edges. -/
abbrev Passage := Site × Site

def orderedLeg (r : Order) (forward : Bool) (cs : List Box) (key : Box → Nat)
    (enter leave : Part) : List Passage :=
  let scan := List.range r.length
  let ranks := if forward then scan else scan.reverse
  ranks.flatMap fun k =>
    (cs.filter (fun c => key c == k)).map fun c => (.box c enter, .box c leave)

def passages (r : Order) (cs : List Box) (o : Occ) : List Passage :=
  let fwd := increasing r o
  let hs := orderedLeg r fwd (cs.filter (fun c => c.horiz == o))
    (fun c => rightRank r c.vert) .a .g
  let vs := orderedLeg r fwd (cs.filter (fun c => c.vert == o))
    (fun c => leftRank r c.horiz) .b .h
  let x := Site.base (.pick o)
  let y := Site.base (.marker o)
  let d := Site.bend o
  [(x,x)] ++ (if fwd then hs else vs) ++ [(d,d)] ++
    (if fwd then vs else hs) ++ [(y,y)]

def gaps (r : Order) (cs : List Box) (o : Occ) : List (Site × Site) :=
  (steps (passages r cs o)).map fun (before,after) => (before.2, after.1)

def gapEdges (gap : Site × Site) : List (Role × Role) :=
  let m := Role.mid gap.1 gap.2
  [(.site gap.1, m), (m, .site gap.2)]

def boxRoles (c : Box) : List Role :=
  Part.all.map fun part => .site (.box c part)

def boxEdges (c : Box) : List (Role × Role) :=
  Part.edges.map fun (src,dst) => (.site (.box c src), .site (.box c dst))

end Lax512824Proofs.GeoRoles
