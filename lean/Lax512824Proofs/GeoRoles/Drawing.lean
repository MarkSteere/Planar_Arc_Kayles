import Lax512824Proofs.GeoRoles.Graph

/-!
Exact integer coordinates for the one-bend drawing. Each fixed crossing
is reflected using two signs, with no hypothesis about possible orientations.
-/
namespace Lax512824Proofs.GeoRoles

abbrev Point := Int × Int

def parabola (k : Nat) : Point :=
  (Int.ofNat (16*k), Int.ofNat (16*k*k))

def Part.offset : Part → Point
  | .a => (-4,0)
  | .b => (0,4)
  | .m => (-1,1)
  | .z => (0,0)
  | .d => (1,-1)
  | .g => (4,0)
  | .h => (0,-4)
  | .p => (3,3)
  | .q => (-3,-3)

def centre (r : Order) (c : Box) : Point :=
  ((parabola (rightRank r c.vert)).1, (parabola (leftRank r c.horiz)).2)

def Site.point (r : Order) : Site → Point
  | .base .badEnd => (16,0)
  | .base v => parabola (r.idxOf v)
  | .bend o =>
    ((parabola (rightRank r o)).1, (parabola (leftRank r o)).2)
  | .box c part =>
    let (x,y) := centre r c
    let (dx,dy) := part.offset
    (x + (if increasing r c.horiz then dx else -dx),
     y + (if increasing r c.vert then -dy else dy))

def midpoint (a b : Point) : Point :=
  ((a.1+b.1)/2, (a.2+b.2)/2)

def Role.point (r : Order) : Role → Point
  | .site v => v.point r
  | .mid a b => midpoint (a.point r) (b.point r)

end Lax512824Proofs.GeoRoles
