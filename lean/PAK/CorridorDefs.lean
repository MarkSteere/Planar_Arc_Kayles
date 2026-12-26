import Lax68.Planar
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum

/-! The two directed ends of an undirected edge index distinct new vertices.
In mode true they form a length-three parallel path. In mode false each
new vertex joins both original endpoints. The old edge is kept. -/
namespace PAK.Geometry

variable {V : Type*}

abbrev Hub (G : SimpleGraph V) := V ⊕ {e : V × V // G.Adj e.1 e.2}

def tip {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : Hub G := .inr ⟨(u,v),h⟩

inductive CorridorWire (G : SimpleGraph V) (mode : V → V → Bool) : Hub G → Hub G → Prop
  | base {u v} (h : G.Adj u v) : CorridorWire G mode (.inl u) (.inl v)
  | own {u v} (h : G.Adj u v) : CorridorWire G mode (.inl u) (tip h)
  | other {u v} (h : G.Adj u v) (m : mode u v = false) : CorridorWire G mode (.inl v) (tip h)
  | across {u v} (h : G.Adj u v) (m : mode u v = true) : CorridorWire G mode (tip h) (tip h.symm)

def enlarged (G : SimpleGraph V) (mode : V → V → Bool) : SimpleGraph (Hub G) :=
  SimpleGraph.fromRel (CorridorWire G mode)

theorem tip_eq {G : SimpleGraph V} {a b c d : V} {h : G.Adj a b} {e : G.Adj c d} :
    tip h = tip e ↔ a = c ∧ b = d := by simp [tip,Subtype.ext_iff]

end PAK.Geometry
