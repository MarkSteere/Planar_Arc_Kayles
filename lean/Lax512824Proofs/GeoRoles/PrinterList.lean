import Lax512824Proofs.GeoRoles.PrinterRoutes

/-! List specification for the directed Geography printer, before its proof. -/
namespace Lax512824Proofs.GeoRoles.Printer

def roles (f : Matrix) : List Role :=
  (base f).flatMap (fun b => [Role.site (.base b)]) ++
  (boxes f).flatMap (fun c => Part.all.flatMap fun part => [Role.site (.box c part)]) ++
  (occurrences f false).flatMap (fun o => [Role.site (.bend o)]) ++
  (links f).flatMap (fun g => [Role.mid g.1 g.2])

def start (f : Matrix) : Role :=
  .site (.base (if f.rounds == 0 then .clause 0 else .fork 0))

/-- Both arguments must come from roles. Each midpoint carries
its two sites. Between box parts use only the ten internal arcs. -/
def edge (f : Matrix) : Role → Role → Bool
  | .site a, .mid s _ => a == s
  | .mid _ t, .site b => t == b
  | .site (.base a), .site (.base b) => baseEdge f a b
  | .site (.box c left), .site (.box d right) => c == d && Part.edges.contains (left,right)
  | _, _ => false

def emit (f : Matrix) : List Bool :=
  let vs := roles f
  vs.flatMap (fun _ => [true]) ++ [false] ++
  vs.flatMap (fun x => [x == start f]) ++
  vs.flatMap (fun x => vs.flatMap fun y => [edge f x y])

/-- The rejected header gives two vertices with the first marked
and just the arc from vertex zero to vertex one. -/
def word (w : List Bool) : List Bool :=
  match parse w with
  | none => [true,true,false, true,false, false,true,false,false]
  | some f => emit f

end Lax512824Proofs.GeoRoles.Printer
