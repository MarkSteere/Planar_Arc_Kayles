import PAK.FreeTriangle
import PAK.InsertFree

/-!
# Replacing a base by a drawing inside its triangle

A local drawing has its two anchors at (0,0) and (1,0) and all other
vertices in the normalized triangle above its base. The resulting drawing
leaves all previous vertices fixed. The base edge may be kept or omitted.
-/
namespace PAK.Geometry
open Lax68.StraightLineDrawings

variable {V W X : Type*} [Finite V] {G : SimpleGraph V} {S : SimpleGraph W} {H : SimpleGraph X}

theorem insert_drawing (D : StraightLineDrawing G) (E : StraightLineDrawing S)
    {a b : V} {l r : W} (base : G.Adj a b) (left : E.point l = (0,0)) (right : E.point r = (1,0))
    (bounds : ∀ v, v ≠ l → v ≠ r →
      0 < (E.point v).2 ∧ (E.point v).2 ≤ (E.point v).1 ∧ (E.point v).1 + (E.point v).2 ≤ 1)
    (f : V → X) (g : W → X) (fi : Function.Injective f) (gi : Function.Injective g)
    (fa : f a = g l) (fb : f b = g r) (cap : ∀ i j, f i = g j → j = l ∨ j = r)
    (cover : ∀ x, (∃ i, f i = x) ∨ (∃ j, g j = x))
    (edges : ∀ x y, H.Adj x y → (∃ i j, G.Adj i j ∧ f i = x ∧ f j = y) ∨
      (∃ i j, S.Adj i j ∧ g i = x ∧ g j = y)) :
    ∃ R : StraightLineDrawing H, ∀ i, R.point (f i) = D.point i := by
  obtain ⟨d,F⟩ := freeTriangle D base
  exact insert_free F E base left right bounds f g fi gi fa fb cap cover edges

end PAK.Geometry
