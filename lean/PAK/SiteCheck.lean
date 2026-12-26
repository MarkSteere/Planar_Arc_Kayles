import PAK.SiteRanks

/-! Small integer certificates for each local copy, with both posts.
The row supplies the actual tree edges and marks. -/
namespace PAK.Geometry.Site
open Data
abbrev ZP := ℕ × ℕ
abbrev ZE := ZP × ZP

def a : ZP := (0,0)
def b : ZP := (200000,0)
def xy (k : Fin 38) (t : ℕ) : ZP := (100000+t, 100000*(k.val+1)+t*t+1)
def pt (h : ℕ) (k : Fin 38) (v : ℕ) :=
  xy k ((ranks h (index h k))[v]?.getD 0)

def coords (h : ℕ) (k : Fin 38) :=
  (List.range (copy h k).n).map (pt h k)

/-- Including extra spokes is harmless only if nonincident segments
remain disjoint. The lists below use precisely the required spokes. -/
def lines (h : ℕ) (k : Fin 38) : List ZE :=
  let r := copy h k
  let f := pt h k
  let p := r.parent.zipIdx.map fun z => (f z.1, f (z.2+1))
  let ea := if k.val < 32 then [(a,f r.x)] else []
  let eb := if 32 ≤ k.val then [(b,f r.x)] else
    if 24 ≤ k.val then (r.ys.filterMap id).map fun y => (b,f y) else []
  ea ++ eb ++ p

def plus (p q r : ZP) := p.1*q.2 + q.1*r.2 + r.1*p.2
def left (p q r : ZP) := decide (plus p q r > plus q p r)
def side (p q r s : ZP) := (left p q r && left p q s) || (left q p r && left q p s)

def clearPoint (e : ZE) (p : ZP) : Bool :=
  e.1 == p || e.2 == p || left e.1 e.2 p || left e.2 e.1 p

def clearPair (e f : ZE) : Bool :=
  e.1 == f.1 || e.1 == f.2 || e.2 == f.1 || e.2 == f.2 ||
  side e.1 e.2 f.1 f.2 || side f.1 f.2 e.1 e.2

def within (k : Fin 38) (p : ZP) : Bool :=
  decide (0 < p.1 ∧ p.1 < 200000 ∧ 0 < p.2 ∧ p.2 < 50*p.1 ∧
    p.2 + 50*p.1 < 10000000 ∧
    (2*k.val+1)*p.1 < 2*p.2 ∧ 2*p.2 < (2*k.val+3)*p.1 ∧
    (2*k.val+1)*(200000-p.1) < 2*p.2 ∧ 2*p.2 < (2*k.val+3)*(200000-p.1))

def valid (h : ℕ) (k : Fin 38) : Bool :=
  let vs := coords h k
  let es := lines h k
  vs.all (within k) && decide vs.Nodup &&
    es.all fun e => (a::b::vs).all (clearPoint e) && es.all (clearPair e)

end PAK.Geometry.Site
