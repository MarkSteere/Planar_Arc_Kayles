import Lax512824Proofs.GeoRoles.Routes

/-!
Assemble the finished diagram. Vertex names, not locations, determine all
arcs. Number the vertices by position in the role list, starting at zero.
-/

namespace Lax512824Proofs.GeoRoles

structure Diagram where
  order : Order
  occurrences : List Occ
  baseEdges : List (Base × Base)
  boxes : List Box
  links : List (Site × Site)

def Matrix.diagram (f : Matrix) : Diagram :=
  let r := f.order
  let os := f.occurrences
  let cs := crossings r os
  ⟨r, os, f.baseEdges, cs, os.flatMap (gaps r cs)⟩

/-- The mover at the marked start wins on a malformed input. -/
def invalid : Diagram :=
  ⟨[.badStart, .badEnd], [], [(.badStart, .badEnd)], [], []⟩

def build (w : List Bool) : Diagram :=
  match parse w with
  | none => invalid
  | some f => f.diagram

def Diagram.roles (g : Diagram) : List Role :=
  g.order.map (fun v => .site (.base v)) ++
  g.boxes.flatMap boxRoles ++
  g.occurrences.map (fun o => .site (.bend o)) ++
  g.links.map (fun (a,b) => .mid a b)

def Diagram.arcs (g : Diagram) : List (Role × Role) :=
  g.baseEdges.map (fun (a,b) => (.site (.base a), .site (.base b))) ++
  g.boxes.flatMap boxEdges ++
  g.links.flatMap gapEdges

/-- Each arc becomes a pair of indices in the role list. A missing endpoint would
receive index `vs.length`. The theorem `numbered_in_range` rules this out for `build w`. -/
def Diagram.numbered (g : Diagram) : List (Nat × Nat) :=
  let vs := g.roles
  g.arcs.map fun (a,b) => (vs.idxOf a, vs.idxOf b)

/-- Executable encoding. The first role is marked. Rows and columns both
follow the vertex list. Neither a strategy nor a drawing is an input. -/
def Diagram.word (g : Diagram) : List Bool :=
  let n := g.roles.length
  let es := g.numbered
  let ids := List.range n
  let bits := ids.flatMap fun a =>
    let targets := (es.filter (fun e => e.1 == a)).map Prod.snd
    ids.map fun b => targets.contains b
  List.replicate n true ++ [false] ++ ids.map (fun i => i == 0) ++ bits

end Lax512824Proofs.GeoRoles
