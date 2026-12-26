import Lax512824Proofs.GeoRoles.PrinterList

/-! `rankPorts` and `byRole` are the reference lists. `variableBase` identifies variable vertices. -/
namespace Lax512824Proofs.GeoRoles.PrinterProof

def rankPorts (f : Matrix) (o : Occ) (horizontal : Bool) : List Passage :=
  if horizontal then
    orderedLeg f.order (increasing f.order o)
      (f.diagram.boxes.filter fun c => c.horiz == o)
      (fun c => rightRank f.order c.vert) .a .g
  else
    orderedLeg f.order (increasing f.order o)
      (f.diagram.boxes.filter fun c => c.vert == o)
      (fun c => leftRank f.order c.horiz) .b .h

def byRole (g : Diagram) : List Bool :=
  g.roles.map (fun _ => true) ++ [false] ++
  g.roles.map (fun x => g.roles.head? == some x) ++
  g.roles.flatMap fun x => g.roles.map fun y => g.arcs.contains (x,y)

def variableBase : Base → Bool
  | .fork .. | .lead .. | .spare .. | .marker .. | .between .. | .merge .. | .bridge .. => true
  | _ => false

end Lax512824Proofs.GeoRoles.PrinterProof
