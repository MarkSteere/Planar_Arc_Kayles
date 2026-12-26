import Lax68.StraightLineDrawings

/-! Normalized triangles for insertion along a straight edge. -/
namespace PAK.Geometry
open Lax68.StraightLineDrawings

noncomputable def embed (p q d z : Point) : Point :=
  p + z.1 • (q - p) + z.2 • d

def InTriangle (z : Point) : Prop :=
  0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 + z.2 ≤ 1

/-- The triangle is closed. Its only old vertices are on the two anchors,
and old edges can enter it only on the base. -/
structure FreeTriangle {V : Type*} {G : SimpleGraph V} (f : StraightLineDrawing G)
    (a b : V) (d : Point) : Prop where
  inj : Function.Injective (embed (f.point a) (f.point b) d)
  vertex : ∀ {v z}, InTriangle z → f.point v = embed (f.point a) (f.point b) d z → v = a ∨ v = b
  edge : ∀ {u v z}, InTriangle z → G.Adj u v →
    embed (f.point a) (f.point b) d z ∈ segment ℝ (f.point u) (f.point v) → z.2 = 0

end PAK.Geometry
